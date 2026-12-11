# Specializing a quadratic in a prescribed class

## 1. The compared theorem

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

## 2. Why the construction works

In [Quadratic.lean](HilbertPrime/Quadratic.lean), `affine_generic_group` uses the
odd degree of aT + b to rule out a square in Q(T). For the specialization,
[small_good_primes](HilbertPrime/Sieve.lean) gives an odd prime p that does
not divide |a| M and is at most 64⁴ + 8 ceil(ln(|a| M)) + 40. Choose a nonsquare
y modulo p. Since a is invertible modulo p, solve at + b = y modulo p. Combine
that congruence with t = u modulo M and take a representative of least absolute
value. This gives 2|t| ≤ Mp. A rational square that is an integer is an integer
square, so the nonsquare residue rules out a rational root. Mathlib supplies
the finite-field nonsquare, Chinese remainder map and polynomial Galois theory.
Both groups have order two and are therefore isomorphic.

The class u may be a nonunit and M may equal one. The separate
[`quadratic_prime_hilbert`](HilbertPrime/PrimeFibers.lean) instead requires
a unit class. It gives arbitrarily large prime witnesses without an upper bound.

## 3. Other library results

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

See [the audit notes](AUDIT_NOTES.md) for the other scope limits and
[the proof steps](PROOF_STEPS.tsv) for the module dependencies.

## 4. Verification

The [two commands](README.md#how-to-verify) check the library and compare the
selected theorem. The proof modules contain no placeholders or custom axioms.
The independent audit of the unchanged proofs found only `propext`,
`Classical.choice` and `Quot.sound` among the dependencies of the 27 unconditional
results and the three conditional deductions.

The library replay covered ten HilbertPrime modules and a declaration-free
parent. All 32 safe names were present in the 73,479-record export with SHA-256
`ec75e10a39ff1f2be79fa7b0053d5e8ca06005213b21124afd2d136c03a97e20`.

All seven checker runs passed on that export. Lean 4.35.0 ran in default and
paranoid modes (`leanchecker --from-export` and `leanchecker-paranoid --from-export`).
`lean4lean --import` counted 73,476 declarations. `con-leche --verified` and
`con-ron --verified` each counted 73,479. Bundled NanoDa and standalone NanoDa
0.4.32 each checked 76,043 declarations. These are two runs of one implementation.
The standalone run reported a diagnostic when printing axioms and no typechecking
errors. The counts follow each tool's convention. This replay concerns the
unchanged library. The comparator checks the selected statement separately.
