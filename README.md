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

## What is in this repository

The [Lean project](lean/) includes the proof, the [comparison statement](lean/RegistryChallenge.lean),
the [proof guide](lean/WHAT_TO_READ.md) and [verification instructions](lean/README.md#how-to-verify).
The [preflight workflow](.github/workflows/palomar-preflight.yml) specifies the build environment.

Dave Goel, [*Hilbert's irreducibility theorem holds at small primes with prescribed local
behavior*, version 1.08](https://doi.org/10.5281/zenodo.25066462).
[All versions](https://doi.org/10.5281/zenodo.25066461) · [Hexagon](https://hexagonmath.org/2612.01115)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
See [LICENSE](LICENSE) and [NOTICE](NOTICE).
