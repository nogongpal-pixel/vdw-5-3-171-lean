# A SAT formulation of the 729th-mask question

**Partial result. No global UNSAT certificate is supplied.** The proofs
in this directory are separate from the 512 native batch decisions at the
repository root. Only the nine shared source files listed in
[progress.json](progress.json) are needed from the rest of this repository.

A qualifying set consists of sites from 1 to 171, contains no three-term
arithmetic progression of positive common difference and has integer weight
at least 5,981. Bit 0 denotes site 1. The catalog contains 728 distinct
qualifying masks. We ask whether there is a qualifying set outside that list.

## What Lean proves

[BridgeExact.lean](BridgeExact.lean) proves the equivalence between the
existence of a 729th qualifying set and satisfiability of the base formula.
The site at zero-based index `i` has DIMACS variable `40*i+1`. The first
7,225 clauses forbid progressions and the next 728 exclude the listed masks.
The remaining clauses implement a 16-bit suffix sum with offset 26,787.
The top bit tests whether the weight reaches 5,981.

[Eliminate.lean](Eliminate.lean) fixes 15 sites. After excluding sites that
would complete a progression with two of them, the remaining sites have total
weight 5,514. This proves the branch impossible. The complementary branch
remains an explicit premise of `first_remainder`.

[Box.lean](Box.lean) proves a recursive include-or-exclude test sound.
The 61 files named `Zxxx_yyy.lean` cover the half-open list intervals
`[xxx, yyy)`. [AllZones.lean](AllZones.lean) checks their concatenation
against the entire list in order, then combines the tests. The result
`K53.distant` says that any missing qualifying set must omit **at least
two sites from every listed mask**, even when it contains arbitrarily many
additional sites. This is a one-sided difference. The tested regions can
overlap. All 728 list entries are covered by this test, but arbitrary
sets far from the list still remain. There is no inferred percentage
of the full SAT search.

[Far.lean](Far.lean) adds 24,419 clauses, one for the 15-site branch and
one for each deletion of a site from a listed mask. The 100 duplicate
clauses are retained in list order. `K53.sameModels` proves that every
assignment has the same truth value before and after these additions.

[Optimum.lean](Optimum.lean) allows a further restriction. If there is any
missing set, choose a heaviest one. If some of its sites could be removed
and one new site added to increase the weight while avoiding progressions,
the new set would either contradict maximal weight or belong to the list.
The latter would contradict `distant`, since at most one site of the new
set is absent from the old one.

[Partners.lean](Partners.lean) and [LocalSAT.lean](LocalSAT.lean) use the
one-site exchange case. For each absent site and each lighter site that
could be dropped, a pair of retained sites must block the addition.
Index 171 represents dropping no site. The exchange formula uses even
zero-based variables for the previous formula and odd ones for witness
pairs. Two implications per pair ensure both endpoints are present.
The formula preserves satisfiability. A particular solution need not survive.

[Reduction.lean](Reduction.lean) gives the remaining goal explicitly.

```lean
K53.reduced_unsat :
  (¬ Census.atLeast Small.values 5980 729) ↔ K53.optimized.Unsat
```

The theorem `K53.final_if` still takes `K53.optimized.Unsat` as a premise.
[Split.lean](Split.lean) and `K53.from_tree` show how an exhaustive tree
of accepted LRAT leaves would close the goal. A solver exit code and an
external proof checker are insufficient to instantiate this premise.

## Reproduction

Use Python 3.11 or later and the real executable from Lean 4.36.0. From
the repository root run the following command. The output directory must
be new. Omit `--emit w53-cnf` to discard the DIMACS files after checking.

```sh
python -I -B -X utf8 supplement/sat-split/replay.py /path/to/lean --fresh --emit w53-cnf
```

The script checks the source hashes and rebuilds from source in an empty
temporary directory. It uses one Lean job at a time, one Lean worker,
a 1,564 MiB Lean memory setting and a time limit per job. On 64-bit Windows
it also monitors the child process, with a 2 GiB cutoff and free memory
checks. The flag `--fresh` additionally runs the same toolchain's
`leanchecker --fresh --verbose Reduction` on the rebuilt proof graph.
This replays declarations using the Lean kernel. It is not a second kernel
implementation.

| DIMACS file | Largest variable | Clauses |
| --- | ---: | ---: |
| `base.cnf` | 6,857 | 51,917 |
| `cuts.cnf` | 6,857 | 76,336 |
| `exchange.cnf` | 58,140 | 119,937 |

[dimacs_check.py](dimacs_check.py) independently generates all clauses
from the shared catalog and weights. During replay it compares the signed
literals, their order, the header and the end of each file against the
Lean export. The hashes are for LF endings. The computed timings and memory
samples in [progress.json](progress.json) describe the individual kernel
checks. Lean uses none of those records as evidence.
