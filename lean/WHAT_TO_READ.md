# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.08`
manuscript (*Hilbert's irreducibility theorem holds at small primes with prescribed local
behavior*, Dave Goel, December 10, 2026, 24 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `27` declarations in `comparator.json` belong to namespace `HilbertPrime`, are **100%
unconditional**, are checked with exact definition matching (`"definition_names": []`), and depend
strictly on Mathlib and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definition 3.1 & Proposition 3.2(1–2) (`def:rinv`, `prop:rinv`, TeX lines `347–366`) —
   `forces_iff`, `derangement_count`, `missing_class`, `class_rank_bound`, `rank_attained`,
   `rank_zero_iff`, `rank_one_iff`, `chief_lift`, `solvable_rank`** (`HilbertPrime/Invariable.lean`,
   `HilbertPrime/Rank.lean`):
   - Conjugacy-class forcing is equivalent to invariable generation for every choice of class
     representatives.
   - Burnside counting yields at least `d - 1` fixed-point-free elements in any finite transitive
     action of degree `d`, giving a nonidentity class missed by every proper subgroup and the
     universal bound `invRank G ≤ |ConjClasses G| - 1`.
   - `invRank G` is attained, `invRank G = 0 ↔ Subsingleton G`, `invRank G = 1 ↔ Nontrivial G ∧
     IsCyclic G`, lifting across a minimal abelian normal subgroup adds at most `1`, and every
     finite solvable group satisfies `invRank G ≤ Ω(|G|)`.
2. **Proposition 3.2(3) & Appendix A (`prop:rinv`, `app:rinv`, TeX lines `353–366`, `957–1045`) —
   `symmetric_forcing`, `symmetric_rank_three`, `prime_symmetric_rank`,
   `prime_symmetric_rank_exact`** (`HilbertPrime/Symmetric.lean`):
   - A full cycle, an `(n - 1)`-cycle, and a transposition force `S_n` for `n ≥ 3`, giving
     `invRank (Perm (Fin (n + 3))) ≤ 3`.
   - For every prime `p`, `invRank (Perm (Fin p)) ≤ 2`, with exact equality `= 2` for every odd
     prime `p`.
3. **Lemma 4.2 (`lem:minkowski`, TeX lines `488–493`) — `centered_crt`, `round_basis`,
   `ideal_coset_cover`** (`HilbertPrime/Specialization.lean`, `HilbertPrime/Minkowski.lean`):
   - Simultaneous centered Chinese Remainder Theorem representative `2 * |t| ≤ ∏ p_i` over `ℤ`.
   - Coordinate rounding gives covering radius `≤ (1/2) ∑ ‖b_i‖` for any real basis, yielding a
     bounded representative in every coset of any nonzero fractional ideal of any number field `K`
     under `mixedEmbedding`.
4. **Theorem 5.1 / Remark 5.2 / Theorem B (`thm:B`, `thm:hit-int`, `rem:uncond-Q`, TeX lines
   `191–204`, `597–617`, `653–655`) — `small_good_primes`, `constant_specialization`,
   `small_nonroot`, `small_constant_specialization`, `constant_cover_galois`, `rational_forcing`,
   `affine_generic_group`, `quadratic_hilbert`** (`HilbertPrime/Sieve.lean`,
   `HilbertPrime/ConstantField.lean`, `HilbertPrime/GaloisFiber.lean`,
   `HilbertPrime/Specialization.lean`, `HilbertPrime/Quadratic.lean`):
   - Chebyshev prime-weight counting finds `r` distinct primes `B < p ≤ X` not dividing `D > 0`
     whenever `64^4 ≤ X`, `(16r)^2 ≤ X`, and `16B + 8 log D + 8 ≤ X`.
   - Galois-stable polynomial root families (and monic constant covers) admit bounded integer
     specializations preserving the full splitting field and polynomial Galois group.
   - Abstract rational forcing combines `small_good_primes`, `centered_crt`, and a forcing tuple to
     construct an integer `t` with `2|t| ≤ X^r` and `H t = ⊤`.
   - For the regular quadratic family `X^2 - (aT + b)` (`a ≠ 0`), proves both the generic Galois
     group of order `2` over `ℚ(T)` and an explicit bounded integral specialization `t ≡ u (mod M)`
     with `2|t| ≤ M · (64^4 + 8⌈log(|a|M)⌉ + 40)` preserving irreducibility and the Galois group.
5. **Theorem 5.3 / Theorem A (`thm:A`, `thm:hit-prime`, TeX lines `170–185`, `661–685`) —
   `forcing_progression`, `primes_forcing`, `quadratic_prime_hilbert`**
   (`HilbertPrime/PrimeFibers.lean`):
   - Compatible unit-class Frobenius forcing produces a single reduced arithmetic progression,
     yielding arbitrarily large prime specializations via Dirichlet's theorem, including prime
     Galois preservation for `X^2 - (aT + b)` in every reduced residue class modulo `M`.

## 2. Library Structure & Isolated `UNREFEREED` Companion

All `15` zero-sorry proof modules (`11` `HilbertPrime` modules + `RegistrySolution.lean` + `3`
isolated `Companion` modules, across `17` `.lean` files total including `RegistryChallenge.lean`
and `PrintAxioms.lean`) compile with `0` errors on `[propext, Classical.choice, Quot.sound]`:

- **Unconditional library (`HilbertPrime.lean` + `10` submodules in `HilbertPrime/`):** proves all
  `27` compared targets unconditionally.
- **Isolated `UNREFEREED` companion (`Companion.lean`, `Companion/ERH.lean`,
  `Companion/Chebotarev.lean`; NEVER imported by `HilbertPrime.lean`, `RegistryChallenge.lean`, or
  `RegistrySolution.lean`):**
  - Defines explicit named `Prop` interfaces (`ExtendedRH`, `PrimeProgressionBound`,
    `ChebotarevAvoidance`, zero Lean axioms) restating the **UNREFEREED** December 7, 2026 ERH
    assertion and analytic Chebotarev/ray-class estimates, and proves `factor_zero_line`
    (Proposition 2.2 analytic zero transfer via analytic uniqueness), `select_frobenius` (distinct
    Frobenius prime selection charging at most `r log X`), and `effective_prime_forcing`
    (conditional effective rational prime forcing).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- Geometric residue-fiber class realization for general regular covers in **Theorem B /
  Theorem 5.1**;
- Explicit twisted Weil and bad-reduction bounds (**Lemma 4.1**);
- Successive-minima discriminant constant derivation in **Lemma 4.2**;
- The CFSG all-simple-group two-class theorem and alternating-group bounds in **Proposition 3.2(3)**;
- Quantitative number-field effective prime bounds (**Theorem A / Theorem 5.3**) and effective
  Grunwald–Wang specialization (**Theorem C / Theorem 6.1**).

## 4. Verification

Independently verified from a cold clone of the frozen bundle on Lean 4.35.0 (`zero` errors across
all `15` zero-sorry proof modules; `27` deliberate statement-side `sorry` placeholders confined to
`RegistryChallenge.lean`):

- **Cold `scripts/check.sh`:** `Build completed successfully` (`4,192` jobs, zero errors),
  `FROZEN_STATEMENTS_SHA256SUMS` `2/2 OK`, `Audited 30 distinct declarations across 6 mapped rows
  (2 unmapped)`, `AUDIT.md` exact match, clean git working tree.
- **Axiom Audit (`PrintAxioms.lean` + all-theorem probe):** All `30/30` public theorems (`27`
  primary `HilbertPrime/*` + `3` isolated `Companion/*`) depend strictly on `[propext,
  Classical.choice, Quot.sound]` (zero custom axioms, zero `native_decide`).
- **Whole-Library Kernel Replay (`7/7` kernels):** `leanchecker` `.olean` replay (`10` leaf modules
  + `1` declaration-free parent `HilbertPrime` = `11` inventoried, `160 s`, peak RSS `3.4 GB`) +
  `leanexport` (`32/32` safe names, `missing=0`, `0` unsafe/partial, `73,479` declaration records,
  `554,083,976` B, SHA-256 `ec75e10a...`, axioms strictly `propext, Quot.sound, Classical.choice`)
  accepted by all `7/7` export checkers (`leanchecker --from-export`, `leanchecker-paranoid
  --from-export`, `lean4lean --import` `73,476` decls, bundled `nanoda` `76,043` decls, `con-leche
  --verified` `73,479` decls, `con-ron --verified` `73,479` decls, plus standalone `nanoda 0.4.32`
  `76,043` decls with zero typechecker errors).
- **Sandboxed `bwrap` `lake comparator` (`4/4` PASS, all `27/27` targets, `"definition_names": []`):**
  1. Standard (`4,037` jobs): `Your solution is okay!`;
  2. External standalone `nanoda 0.4.32`: `Your solution is okay!`;
  3. `--paranoid` (all `6/6` bundled kernels: `Lean paranoid`, `lean4lean` `73,479` decls, bundled
     `nanoda`, `con-leche --verified` `73,482` decls, `con-ron --verified` `73,482` decls, `Lean
     default`): `Your solution is okay!`;
  4. Negative-control mutation (`invRank G=0 -> 1` in `HilbertPrime.rank_zero_iff`): rejected
     (`exit 1`).
