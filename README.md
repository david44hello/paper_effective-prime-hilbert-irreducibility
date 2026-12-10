# Effective Prime Hilbert Irreducibility — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.08 (December 10, 2026)  
**Paper:** *Hilbert's irreducibility theorem holds at small primes with prescribed local behavior* (24 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25066461 (v1.08: https://doi.org/10.5281/zenodo.25066462)  
**Hexagon:** https://hexagonmath.org/2612.01115

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of twenty-seven unconditional
group-theoretic, number-theoretic, lattice-covering, polynomial Galois-specialization, and
effective Hilbert irreducibility theorems (**Definition 3.1**, **Proposition 3.2(1–3)**,
**Appendix A**, **Lemma 4.2**, **Theorem 5.1 / Remark 5.2 / Theorem B**, and qualitative
**Theorem 5.3 / Theorem A**) plus an isolated `UNREFEREED` ERH/Chebotarev companion from
*Hilbert's irreducibility theorem holds at small primes with prescribed local behavior* (`v1.08`),
built across `11` unconditional modules (`lean/HilbertPrime.lean` + `10` modules under
`lean/HilbertPrime/`), `lean/RegistrySolution.lean`, and `3` isolated companion modules
(`lean/Companion.lean` + `2` modules under `lean/Companion/`) — **`15` zero-sorry proof modules
total across `17` `.lean` files**:

- **Twenty-seven standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`,
  247 lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 27 deliberate
  statement-side `sorry` placeholders):**
  1. **Definition 3.1 & Proposition 3.2(1–2) (invariable generation rank):** `forces_iff`,
     `derangement_count`, `missing_class`, `class_rank_bound`, `rank_attained`, `rank_zero_iff`,
     `rank_one_iff`, `chief_lift`, `solvable_rank` — forcing equivalence, Burnside derangement
     bound `d - 1`, missing nonidentity class, universal bound `invRank G ≤ |ConjClasses G| - 1`,
     rank attainment, trivial/cyclic characterizations, minimal abelian normal subgroup lift (`+1`),
     and solvable group bound `invRank G ≤ Ω(|G|)`.
  2. **Proposition 3.2(3) & Appendix A (symmetric groups):** `symmetric_forcing`,
     `symmetric_rank_three`, `prime_symmetric_rank`, `prime_symmetric_rank_exact` — full cycle +
     `(n-1)`-cycle + swap force `S_n` (`invRank S_n ≤ 3` for `n ≥ 3`), `invRank S_p ≤ 2` for every
     prime `p`, and exact `invRank S_p = 2` for every odd prime `p`.
  3. **Lemma 4.2 (centered CRT & ideal coset covering):** `centered_crt`, `round_basis`,
     `ideal_coset_cover` — centered CRT `2|t| ≤ ∏ p_i` over `ℤ`, basis coordinate rounding
     covering radius `≤ (1/2) ∑ ‖b_i‖`, and fractional ideal coset covering in the mixed embedding
     of any number field `K`.
  4. **Theorem 5.1 / Remark 5.2 / Theorem B (rational prime selection, constant-field specialization,
     forcing, and regular quadratic family):** `small_good_primes`, `constant_specialization`,
     `small_nonroot`, `small_constant_specialization`, `constant_cover_galois`, `rational_forcing`,
     `affine_generic_group`, `quadratic_hilbert` — explicit Chebyshev small good primes avoiding
     bad `D`, bounded integer constant-field and monic constant-cover Galois specializations,
     abstract rational forcing (`2|t| ≤ X^r`), and complete effective integral Hilbert
     irreducibility for `X^2 - (aT + b)` over `ℚ` in any residue class modulo `M > 0` with explicit
     bound `2|t| ≤ M · (64^4 + 8⌈log(|a|M)⌉ + 40)`.
  5. **Theorem 5.3 / Theorem A (qualitative rational prime specialization):** `forcing_progression`,
     `primes_forcing`, `quadratic_prime_hilbert` — compatible unit-class progression forcing,
     arbitrarily large prime specializations via Dirichlet's theorem, and prime Galois preservation
     for `X^2 - (aT + b)` in every reduced residue class modulo `M`.

- **Isolated `UNREFEREED` companion (`lean/Companion.lean`, `lean/Companion/ERH.lean`,
  `lean/Companion/Chebotarev.lean`; NEVER imported by `HilbertPrime.lean`, `RegistryChallenge.lean`,
  or `RegistrySolution.lean`):**
  - Defines explicit named `Prop` interfaces (`ExtendedRH`, `PrimeProgressionBound`,
    `ChebotarevAvoidance`, zero Lean axioms) restating the `UNREFEREED` December 7, 2026 ERH input
    and analytic Chebotarev/ray-class estimates, and proves Proposition 2.2 analytic zero transfer
    (`factor_zero_line`), distinct Frobenius prime selection charging at most `r log X`
    (`select_frobenius`), and conditional effective rational prime forcing
    (`effective_prime_forcing`).

All `15` proof modules build with **zero errors, zero `sorry`, zero custom Lean axioms, and zero
`native_decide`**, depending strictly on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator
scaffolding containing strictly the `27` deliberate `sorry` placeholders.

**Not formalized in Lean:** Geometric residue-fiber class realization for general regular covers in
**Theorem B / Theorem 5.1**, explicit twisted Weil and bad-reduction bounds (**Lemma 4.1**),
successive-minima discriminant constant derivation in **Lemma 4.2**, the CFSG all-simple-group
two-class theorem in **Proposition 3.2(3)**, full number-field effective prime bounds
(**Theorem A / Theorem 5.3**), and effective Grunwald–Wang specialization (**Theorem C /
Theorem 6.1**).

## What is in this repository

- `lean/` — Lean 4.35.0 library (`HilbertPrime/`), isolated conditional companion (`Companion/`),
  standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`),
  `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`,
  `PROOF_STEPS.tsv`), audit files (`AUDIT.md`, `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`),
  and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
