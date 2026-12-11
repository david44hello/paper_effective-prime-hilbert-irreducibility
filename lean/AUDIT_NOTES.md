# Audit Notes (Paper v1.08)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.08`
LaTeX source and 24-page PDF of *Hilbert's irreducibility theorem holds at small primes with
prescribed local behavior* (Dave Goel, December 10, 2026, 24 pp., Zenodo Concept DOI
`10.5281/zenodo.25066461`, v1.08 DOI `10.5281/zenodo.25066462`, Hexagon `2612.01115`):

| File | MD5 |
| --- | --- |
| `paperB_v1.08.tex` | `7f12f1ac2da57cefd4dcb855801e350c` |
| `B_v1.08_c9022c32.pdf` | `c9022c327bf667494d4fde1d3d9ea7b5` |

## Compared statement

The comparison covers only `HilbertPrime.quadratic_hilbert`. This is the affine
quadratic case over Q of the integral problem in Theorem B and Theorem 5.1(1).
The prescribed class and explicit bound are refinements for this family.
Remark 5.2 credits [Pierre Dèbes](https://doi.org/10.4064/aa8176-12-2015) for
the good-prime and Chinese remainder method over Q. The prime is auxiliary.
The witness t need not be positive or prime. This gives neither an effective
prime bound nor the general number-field theorem. The other 26 unconditional
results and the three isolated conditional deductions remain outside the comparison.

## Library scope

The library proves selected group bounds from Proposition 3.2. Parts (1)–(2)
include the rank-zero and rank-one characterizations, the class-count bound
and a bound for solvable groups by the number of prime factors of the group
order counted with multiplicity. The general logarithmic estimate and full
chief-series chain are outside these proofs. For part (3), Lean gives a bound
of three for symmetric groups of degree at least three, a bound of two in
prime degree and equality in odd prime degree. The complete classification
in (3) and the alternating and simple group results in (4)–(5) are outside
the proofs.

The three conditional deductions in [Companion](Companion/) are
`factor_zero_line`, `select_frobenius` and `effective_prime_forcing`.
They take explicit hypotheses involving `ExtendedRH`, `ChebotarevAvoidance`
or `PrimeProgressionBound`. These inputs are unrefereed. They are propositions,
and neither the statement nor the solution imports the companion.

The general residue-fiber construction, the twisted Weil and reduction bounds
in Lemma 4.1, the successive-minima discriminant constant in Lemma 4.2, the full
quantitative Theorem A and the effective Grunwald–Wang result of Theorem C lie
outside the formalization.

## Logical dependencies

All 17 Lean files use module mode. Only the challenge contains a deliberate
`sorry`, for its single statement. The proof files use no custom axioms.
The command `python3 scripts/audit.py --markdown` generates [AUDIT.md](AUDIT.md)
from Lean's reports. Conditional theorems can use just the three standard
axioms while still requiring their stated hypotheses.
