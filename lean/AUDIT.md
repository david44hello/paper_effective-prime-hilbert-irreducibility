# Kernel axiom audit

Lean reported dependencies for 30 distinct declarations in 6 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HilbertPrime.affine_generic_group` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.centered_crt` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.chief_lift` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.class_rank_bound` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.constant_cover_galois` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.constant_specialization` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.derangement_count` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.forces_iff` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.forcing_progression` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.ideal_coset_cover` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.missing_class` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.prime_symmetric_rank` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.prime_symmetric_rank_exact` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.primes_forcing` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.quadratic_hilbert` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.quadratic_prime_hilbert` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.rank_attained` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.rank_one_iff` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.rank_zero_iff` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.rational_forcing` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.round_basis` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.small_constant_specialization` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.small_good_primes` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.small_nonroot` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.solvable_rank` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.symmetric_forcing` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrime.symmetric_rank_three` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrimeCompanion.effective_prime_forcing` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrimeCompanion.factor_zero_line` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HilbertPrimeCompanion.select_frobenius` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
