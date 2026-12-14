"""Rebuild only the SAT reduction and the indicated subproofs, in a new directory."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import time
import sys
import json
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = ["MathProof/W53" + suffix for suffix in
        ("", "Packing", "Bonus", "Pricing", "Mask", "Census", "Edges", "Compact")]
BASE.append("VanDerWaerden/Definitions")
LOCAL = ("BridgeBase BridgeSets BridgeCNF BridgeWeight Bridge BridgeReverseSets "
         "BridgeReverseGate BridgeDecode BridgeExact Split Domain Eliminate Box ZoneBase Far Optimum Partners LocalSAT").split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# The replay never imports a prebuilt project module.
sys.path.insert(0, str(HERE))
from dimacs_check import SIZES, check as compare_dimacs


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def modules():
    for m in BASE:
        yield ROOT, m
    for m in LOCAL:
        yield HERE, m
    cursor = 0
    for f in sorted(HERE.glob("Z[0-9][0-9][0-9]_[0-9][0-9][0-9].lean")):
        lo, hi = map(int, f.stem[1:].split("_"))
        check(cursor == lo < hi <= 728, "missing or overlapping group")
        cursor = hi
        yield HERE, f.stem
    check(cursor == 728, "catalog groups incomplete")
    yield HERE, "AllZones"
    yield HERE, "Reduction"


def digest(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def verify_sources(record):
    pinned = record["lean_sources_sha256"]
    files = {m + ".lean" for folder, m in modules() if folder == HERE}
    files.add("Export.lean")
    check(files == set(pinned) == {p.name for p in HERE.glob("*.lean")}, "source inventory")
    for name in files:
        check(digest(HERE / name) == pinned[name], name)
    check(set(record["shared_sha256"]) == {m + ".lean" for m in BASE}, "shared inventory")
    for name, pin in record["shared_sha256"].items():
        check(digest(ROOT / name) == pin, name)


def run_child(command, work, env, seconds):
    """One single-thread Lean job. Limit time and monitor the child on Windows."""
    start = time.monotonic()
    peak = 0
    if os.name == "nt":
        import ctypes as ct
        win = ct.windll.kernel32
        stats = (ct.c_uint64 * 8)()
        stats[0] = ct.sizeof(stats)
        counters = (ct.c_size_t * 11)()
        counters[0] = ct.sizeof(counters)
        check(ct.sizeof(ct.c_void_p) == 8, "use a 64-bit Python on Windows")
        check(win.GlobalMemoryStatusEx(ct.byref(stats)) and stats[2] > 4608*2**20
              and stats[4] > 3072*2**20, "insufficient memory before launch")
    check(shutil.disk_usage(work).free > 1024*2**20, "insufficient space")
    with tempfile.TemporaryFile() as output:
        proc = subprocess.Popen(command, cwd=work, env=env, stdin=subprocess.DEVNULL,
                                stdout=output, stderr=subprocess.STDOUT)
        try:
            if os.name == "nt":
                handle = ct.c_void_p(int(proc._handle))
                mask, system = ct.c_size_t(), ct.c_size_t()
                if win.GetProcessAffinityMask(handle, ct.byref(mask), ct.byref(system)) and mask.value:
                    win.SetProcessAffinityMask(handle, ct.c_size_t(1 << (mask.value.bit_length()-1)))
            while proc.poll() is None:
                check(time.monotonic()-start < seconds, "time limit")
                if os.name == "nt":
                    ok = ct.windll.psapi.GetProcessMemoryInfo(handle, ct.byref(counters),
                                                             ct.sizeof(counters))
                    if ok:
                        peak = max(peak, counters[1], counters[8], counters[9])
                    check(ok or proc.poll() is not None, "could not inspect child")
                    check(peak < 2048*2**20, "child memory limit")
                    check(win.GlobalMemoryStatusEx(ct.byref(stats)) and stats[2] > 4608*2**20
                          and stats[4] > 3072*2**20, "free memory limit")
                time.sleep(0.1)
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
        output.seek(0)
        log = output.read().decode("utf-8")
    if log:
        print(log.rstrip(), flush=True)
    timing = f"{time.monotonic()-start:.1f} s"
    if peak:
        timing += f", peak sample {peak // (2**20)} MiB"
    print(timing, flush=True)
    check(proc.returncode == 0 and not any(word in log for word in
          ("error:", "warning:", "sorryAx", "_native.")), f"failed at {command[1:]}")
    for names in re.findall(r"depends on axioms: \[([^\]]*)\]", log):
        check({s.strip() for s in names.split(",") if s.strip()} <= ALLOWED, names)
    return log


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", help="path to the pinned Lean 4.36.0 executable")
    parser.add_argument("--fresh", action="store_true", help="also run leanchecker --fresh")
    parser.add_argument("--emit", type=Path, help="save the three DIMACS files in a new directory")
    args = parser.parse_args()
    lean = Path(args.lean).resolve(strict=True)
    version = subprocess.check_output([lean, "--version"], timeout=30).decode()
    check("version 4.36.0," in version, version)
    print(version.strip(), flush=True)
    record = json.loads((HERE / "progress.json").read_bytes())
    verify_sources(record)
    checker = lean.with_name("leanchecker.exe" if os.name == "nt" else "leanchecker")
    check(not args.fresh or checker.is_file(), "leanchecker missing")
    if args.emit:
        args.emit.mkdir(exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="w53replay-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_SRC_PATH="", LEAN_NUM_THREADS="1",
                   LEAN_SYSROOT=str(lean.parent.parent))
        env["PATH"] = str(lean.parent) + os.pathsep + os.environ.get("PATH", "")

        def run(*argv):
            return run_child([lean, "-j1", "-M1564", "-s32768", *argv], work, env, 600)

        for folder, mod in modules():
            name = mod + ".lean"
            target = work / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(folder / name, target)
            print(mod, flush=True)
            log = run("-o", mod + ".olean", name)
            for thm in re.findall(r"^#print axioms (\S+)", target.read_text("utf-8"), re.M):
                check("'" + thm + "'" in log, "missing audit for " + thm)
        shutil.copyfile(HERE / "Export.lean", work / "Export.lean")
        for kind in SIZES:
            name = kind + ".cnf"
            run("--run", "Export.lean", kind, name)
            sha = compare_dimacs(ROOT, kind, work / name)
            check(sha == record["formulas"][kind]["sha256"], "DIMACS hash mismatch")
            print(kind, sha, flush=True)
            if args.emit:
                with (args.emit / name).open("xb") as f:
                    f.write((work / name).read_bytes().replace(b"\r\n", b"\n"))
        if args.fresh:
            print("Starting fresh replay of Reduction", flush=True)
            log = run_child([checker, "--fresh", "--verbose", "Reduction"], work, env, 14400)
            check(log.strip() == "replaying Reduction with --fresh", "unexpected fresh output")
        verify_sources(record)
        print("Rebuilt the reductions and partial exclusions. Global UNSAT remains open.")


if __name__ == "__main__":
    main()
