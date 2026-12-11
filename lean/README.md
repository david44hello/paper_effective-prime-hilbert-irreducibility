# Effective integral Hilbert specialization in prescribed residue classes for the affine quadratic family over Q

Let a and b be integers with a ≠ 0. For every positive integer M and every residue
class u modulo M, there is an integer t in that class with

**2|t| ≤ M (64⁴ + 8 ceil(ln(|a| M)) + 40).**

The polynomial X² − (at + b) is irreducible over Q. Its Galois group has order
two and is isomorphic to that of X² − (aT + b) over Q(T). The bound is independent
of b and u.

The comparison covers only `HilbertPrime.quadratic_hilbert`. This is the affine
quadratic case over Q of the integral problem in Theorem B and Theorem 5.1(1).
The prescribed class and explicit bound are refinements for this family.
Remark 5.2 credits [Pierre Dèbes](https://doi.org/10.4064/aa8176-12-2015) for
the good-prime and Chinese remainder method over Q. The prime is auxiliary.
The witness t need not be positive or prime. This gives neither an effective
prime bound nor the general number-field theorem. The other 26 unconditional
results and the three isolated conditional deductions remain outside the comparison.

See [the proof guide](WHAT_TO_READ.md) for the construction and [the claim map](CLAIM_MAP.tsv)
for the scope of the other results.

## How to verify

Install [Lean with elan](https://lean-lang.org/install/) and run the following commands
from `lean/` with the pinned Lean and Mathlib 4.35.0 dependencies.

```sh
bash scripts/check.sh
lake comparator --config=comparator.json
```

The first command checks the statement hashes, builds the library and companion,
and audits the 30 mapped declarations. It ends with
`PASS Build, source scan and mapped declaration audit.` The second compares
the single theorem against `RegistryChallenge.lean`, which contains one deliberate
proof placeholder. On success it prints `Your solution is okay!`

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
