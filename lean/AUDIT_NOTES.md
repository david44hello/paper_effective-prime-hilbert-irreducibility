# Audit Notes (Paper v1.08)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.08`
LaTeX source and 24-page PDF of *Hilbert's irreducibility theorem holds at small primes with
prescribed local behavior* (Dave Goel, December 10, 2026, 24 pp.; Zenodo Concept DOI
`10.5281/zenodo.25066461`, v1.08 DOI `10.5281/zenodo.25066462`, Hexagon `2612.01115`):

| File | MD5 |
| --- | --- |
| `paperB_v1.08.tex` | `7f12f1ac2da57cefd4dcb855801e350c` |
| `B_v1.08_c9022c32.pdf` | `c9022c327bf667494d4fde1d3d9ea7b5` |

## External Inputs & Scope Caveats

1. **100% Unconditional Palomar Comparator Suite (27 targets, ZERO custom Lean axioms, ZERO external hypotheses in Comparator):**
   All `27` standalone Palomar Comparator targets in `lean/RegistryChallenge.lean` (`247` lines,
   pure Mathlib, `"definition_names": []`) and all `11` unconditional modules
   (`lean/HilbertPrime.lean` + `10` submodules under `lean/HilbertPrime/`) plus
   `lean/RegistrySolution.lean` (`12` unconditional zero-sorry proof modules) are **100%
   unconditional**, depending strictly on Mathlib and Lean's three standard axioms (`propext`,
   `Classical.choice`, `Quot.sound`).
2. **Isolated `UNREFEREED` Companion (`Companion.lean`, `Companion/ERH.lean`, `Companion/Chebotarev.lean`):**
   - **NEVER imported** by `HilbertPrime.lean`, `RegistryChallenge.lean`, or
     `RegistrySolution.lean` (strictly disconnected from the Comparator import graph).
   - Declares ZERO Lean axioms; instead defines explicit named `Prop` interfaces (`ExtendedRH`,
     `PrimeProgressionBound`, `ChebotarevAvoidance`) restating the **UNREFEREED** December 7, 2026
     ERH input and analytic bad-set estimates, and proves `factor_zero_line` (Proposition 2.2),
     `select_frobenius` (Lemma 2.3 selection step), and `effective_prime_forcing` taking explicit
     proof arguments of those propositions.
3. **Honest Partial Scope Boundary:**
   Geometric residue-fiber class realization for general regular covers in **Theorem B /
   Theorem 5.1**, explicit twisted Weil and bad-reduction bounds (**Lemma 4.1**), successive-minima
   discriminant constant derivation in **Lemma 4.2**, the CFSG all-simple-group two-class theorem
   in **Proposition 3.2(3)**, full quantitative number-field **Theorem A / Theorem 5.3**, and
   effective Grunwald–Wang (**Theorem C / Theorem 6.1**) are NOT formalized in Lean and are
   recorded honestly in `CLAIM_MAP.tsv`.
4. **Kernel & Comparator Hygiene:**
   - All `17` `.lean` files use Lean 4.35 `module` mode (`module` + `public import` + `@[expose] public section`).
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `HilbertPrime/`, `Companion/`, or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the `27` deliberate statement-side `sorry`
     placeholders (`247` lines).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
