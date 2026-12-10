# Lean 4 Formalization (`HilbertPrime`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"Hilbert's irreducibility theorem holds at small
primes with prescribed local behavior"* (Dave Goel, v1.08, 24 pp.; Zenodo Concept DOI
`10.5281/zenodo.25066461`, v1.08 DOI `10.5281/zenodo.25066462`, Hexagon `2612.01115`).

## Scope

- **Twenty-seven standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` /
  `RegistrySolution.lean` / `comparator.json`, 247-line pure Mathlib challenge, zero external
  hypotheses, `"definition_names": []`):
  - **Definition 3.1 & Proposition 3.2(1–2):** `forces_iff`, `derangement_count`, `missing_class`,
    `class_rank_bound`, `rank_attained`, `rank_zero_iff`, `rank_one_iff`, `chief_lift`,
    `solvable_rank`.
  - **Proposition 3.2(3) & Appendix A:** `symmetric_forcing`, `symmetric_rank_three`,
    `prime_symmetric_rank`, `prime_symmetric_rank_exact`.
  - **Lemma 4.2:** `centered_crt`, `round_basis`, `ideal_coset_cover`.
  - **Theorem 5.1 / Remark 5.2 / Theorem B:** `small_good_primes`, `constant_specialization`,
    `small_nonroot`, `small_constant_specialization`, `constant_cover_galois`, `rational_forcing`,
    `affine_generic_group`, `quadratic_hilbert`.
  - **Theorem 5.3 / Theorem A (qualitative rational prime specialization):** `forcing_progression`,
    `primes_forcing`, `quadratic_prime_hilbert`.
- **Library (`11` unconditional modules `HilbertPrime.lean` + `HilbertPrime/*.lean`,
  `RegistrySolution.lean`, and `3` isolated conditional companion modules `Companion.lean` +
  `Companion/*.lean` = `15` zero-sorry proof modules total across `17` `.lean` files, `0` errors on
  `[propext, Classical.choice, Quot.sound]`):**
  - Isolated `UNREFEREED` companion (`Companion/ERH.lean`, `Companion/Chebotarev.lean`, NEVER
    imported by `HilbertPrime.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`): explicit
    named `Prop` interfaces (`ExtendedRH`, `PrimeProgressionBound`, `ChebotarevAvoidance`, zero Lean
    axioms) proving `factor_zero_line`, `effective_prime_forcing`, and `select_frobenius`.
- **Not formalized in Lean:** Geometric residue-fiber class realization for general regular covers,
  **Lemma 4.1** (twisted Weil and bad-reduction bounds), successive-minima discriminant constant
  derivation in **Lemma 4.2**, the CFSG all-simple-group two-class theorem, full quantitative
  number-field **Theorem A / Theorem 5.3**, and **Theorem C / Theorem 6.1** (effective
  Grunwald–Wang).

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds HilbertPrime + Companion + solution, runs hygiene & audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for all 27 targets + companion
bash scripts/kernel_replay.sh  # replays all HilbertPrime olean modules & 6 export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
