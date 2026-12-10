/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace HilbertPrime
open Finset MulAction
universe u v
variable {G : Type u} [Group G]

def Forces {ι : Type v} (C : ι → ConjClasses G) : Prop :=
  ∀ H : Subgroup G, (∀ i, ∃ x ∈ H, ConjClasses.mk x = C i) → H = ⊤

def invRank (G : Type u) [Group G] : ℕ :=
  sInf {r : ℕ | ∃ C : Fin r → ConjClasses G, Forces C}

theorem forces_iff {ι : Type v} (C : ι → ConjClasses G) :
    Forces C ↔ ∀ f : ι → G, (∀ i, ConjClasses.mk (f i) = C i) →
      Subgroup.closure (Set.range f) = ⊤ := by
  sorry

theorem derangement_count (G : Type u) [Group G] [Fintype G] (X : Type v) [Fintype X]
    [Nonempty X] [MulAction G X] [IsPretransitive G X] :
    Fintype.card X - 1 ≤ Nat.card {g : G // ∀ x : X, g • x ≠ x} := by
  sorry

theorem missing_class [Finite G] (H : Subgroup G) (proper : H ≠ ⊤) :
    ∃ C : ConjClasses G, C ≠ ConjClasses.mk 1 ∧ ∀ x ∈ H, ConjClasses.mk x ≠ C := by
  sorry

theorem class_rank_bound [Finite G] :
    invRank G ≤ Nat.card (ConjClasses G) - 1 := by
  sorry
end HilbertPrime

namespace HilbertPrime
open Nat Finset Real

theorem small_good_primes (D B r X : ℕ) (hD : D ≠ 0) (hlarge : 64^4 ≤ X)
    (hr : (16*r)^2 ≤ X) (hbudget : (16:ℝ)*B+8*Real.log D+8 ≤ X) :
    ∃ p : Fin r ↪ ℕ, ∀ i, (p i).Prime ∧ B < p i ∧ p i ≤ X ∧ ¬ p i ∣ D := by
  sorry
end HilbertPrime

namespace HilbertPrime
open Polynomial IntermediateField Finset
universe u v w
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable {ι : Type w}

theorem constant_specialization [FiniteDimensional K L] [IsGalois K L]
    (f : ι → L[X]) (permutes : ∀ (σ : L ≃ₐ[K] L) i, ∃ j, (f i).map σ.toRingEquiv.toRingHom=f j)
    (generates : adjoin K (Set.range (fun z : ι × ℕ => (f z.1).coeff z.2)) = ⊤)
    (t d : K) (hd : d ≠ 0)
    (good : Function.Injective (fun i => (f i).eval (algebraMap K L t))) :
    adjoin K (Set.range (fun i => (f i).eval (algebraMap K L t) / algebraMap K L d)) = ⊤ := by
  sorry

theorem small_nonroot {F : Type v} [Field F] [CharZero F] (D : F[X]) (hn : D≠0) :
    ∃ n ≤ D.natDegree, D.eval (n : F) ≠ 0 := by
  sorry

theorem small_constant_specialization [FiniteDimensional K L] [IsGalois K L] [CharZero K]
    [Fintype ι] [LinearOrder ι] (f : ι → L[X]) (inj : Function.Injective f)
    (permutes : ∀ (σ : L ≃ₐ[K] L) i, ∃ j, (f i).map σ.toRingEquiv.toRingHom=f j)
    (generates : adjoin K (Set.range (fun z : ι × ℕ => (f z.1).coeff z.2)) = ⊤)
    (den : K[X]) (hden : den≠0) :
    let D := den.map (algebraMap K L) * ∏ i, ∏ j ∈ univ.filter (i < ·), (f i - f j)
    ∃ n ≤ D.natDegree, den.eval (n:K) ≠ 0 ∧
      adjoin K (Set.range (fun i => (f i).eval (n:L) / algebraMap K L (den.eval (n:K)))) = ⊤ := by
  sorry
end HilbertPrime

namespace HilbertPrime
open Finset
universe u v
variable {G : Type u} [Group G]

theorem centered_crt {ι : Type v} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, p i ≠ 0)
    (cop : Pairwise (fun i j => Nat.Coprime (p i) (p j))) (a : ∀ i, ZMod (p i)) :
    ∃ t : ℤ, 2*t.natAbs ≤ ∏ i, p i ∧ ∀ i, (t : ZMod (p i))=a i := by
  sorry

theorem rational_forcing (D B r X : ℕ) (hD : D≠0) (large : 64^4 ≤ X)
    (hr : (16*r)^2 ≤ X) (budget : (16:ℝ)*B + 8*Real.log D + 8 ≤ X)
    (C : Fin r → ConjClasses G) (force : Forces C) (H : ℤ → Subgroup G)
    (localData : ∀ i (p : ℕ), p.Prime → B<p → p≤X → ¬p∣D →
      ∃ a : ZMod p, ∀ t : ℤ, (t : ZMod p)=a → ∃ g ∈ H t, ConjClasses.mk g=C i) :
    ∃ (p : Fin r ↪ ℕ) (t : ℤ),
      (∀ i, (p i).Prime ∧ B<p i ∧ p i≤X ∧ ¬p i∣D) ∧
      2*t.natAbs ≤ ∏ i, p i ∧ (∏ i, p i) ≤ X^r ∧ H t=⊤ := by
  sorry
end HilbertPrime

namespace HilbertPrime
open Polynomial Finset

def quad {F : Type*} [Field F] (a : F) : F[X] := X^2-C a

def affineGeneric (a b : ℤ) : (RatFunc ℚ)[X] :=
  quad (algebraMap ℚ[X] (RatFunc ℚ) (C (a:ℚ)*X+C (b:ℚ)))

theorem affine_generic_group (a b : ℤ) (ha : a ≠ 0) :
    Irreducible (affineGeneric a b) ∧ Nat.card (affineGeneric a b).Gal = 2 := by
  sorry

theorem quadratic_hilbert (a b : ℤ) (ha : a ≠ 0) (M : ℕ) [NeZero M] (u : ZMod M) :
    let X₀ := 64^4 + 8*⌈Real.log (a.natAbs*M : ℕ)⌉₊ + 40
    ∃ t : ℤ, (t : ZMod M)=u ∧ 2*t.natAbs ≤ M*X₀ ∧
      Irreducible (quad ((a*t+b:ℤ):ℚ)) ∧ Nat.card (quad ((a*t+b:ℤ):ℚ)).Gal=2 ∧
      Nonempty ((quad ((a*t+b:ℤ):ℚ)).Gal ≃* (affineGeneric a b).Gal) := by
  sorry
end HilbertPrime

namespace HilbertPrime
open Subgroup
universe u
variable {G : Type u} [Group G] [Finite G]

theorem rank_attained (G : Type u) [Group G] [Finite G] :
    ∃ C : Fin (invRank G) → ConjClasses G, Forces C := by
  sorry

theorem rank_zero_iff (G : Type u) [Group G] [Finite G] : invRank G=0 ↔ Subsingleton G := by
  sorry

theorem rank_one_iff (G : Type u) [Group G] [Finite G] : invRank G=1 ↔ Nontrivial G ∧ IsCyclic G := by
  sorry

theorem chief_lift (N : Subgroup G) [N.Normal] (nontriv : N ≠ ⊥)
    (minimal : ∀ K : Subgroup G, K.Normal → K ≤ N → K ≠ ⊥ → N ≤ K)
    (abelian : ∀ x ∈ N, ∀ y ∈ N, x*y=y*x) : invRank G ≤ invRank (G ⧸ N) + 1 := by
  sorry

theorem solvable_rank (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] :
    invRank G ≤ (Nat.card G).primeFactorsList.length := by
  sorry
end HilbertPrime

namespace HilbertPrime
open Equiv Equiv.Perm Finset MulAction
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

theorem symmetric_forcing (H : Subgroup (Perm α)) (a b c : Perm α)
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (ca : a.cycleType={Fintype.card α})
    (cb : b.cycleType={Fintype.card α-1}) (cc : c.IsSwap) (hn : 3 ≤ Fintype.card α) : H=⊤ := by
  sorry

theorem symmetric_rank_three (n : ℕ) : invRank (Perm (Fin (n+3))) ≤ 3 := by
  sorry

theorem prime_symmetric_rank (p : ℕ) (hp : p.Prime) : invRank (Perm (Fin p)) ≤ 2 := by
  sorry

theorem prime_symmetric_rank_exact (p : ℕ) (hp : p.Prime) (odd : 2<p) :
    invRank (Perm (Fin p)) = 2 := by
  sorry
end HilbertPrime

namespace HilbertPrime
open Finset Module NumberField
open scoped nonZeroDivisors Classical
universe u v
variable {ι : Type u} [Fintype ι]

theorem round_basis {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis ι ℝ E) (x : E) :
    ∃ c : ι → ℤ, ‖x - ∑ i, c i • b i‖ ≤ (∑ i, ‖b i‖) / 2 := by
  sorry

theorem ideal_coset_cover (K : Type v) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : K) :
    ∃ t₀ : K, t-t₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ∧
      ‖mixedEmbedding K t₀‖ ≤ (∑ i, ‖mixedEmbedding.fractionalIdealLatticeBasis K I i‖)/2 := by
  sorry
end HilbertPrime

namespace HilbertPrime
open Polynomial IntermediateField Finset
universe u v w
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable {ι : Type w} [Fintype ι]

theorem constant_cover_galois [FiniteDimensional K L] [IsGalois K L] [CharZero K]
    [LinearOrder ι] (P : Polynomial K[X]) (r : ι → L[X]) (inj : Function.Injective r)
    (fac : P.map (mapRingHom (algebraMap K L)) = ∏ i, (X - C (r i)))
    (spans : adjoin K (Set.range (fun z : ι × ℕ => (r z.1).coeff z.2)) = ⊤) :
    ∃ n ≤ (∏ i, ∏ j ∈ univ.filter (i < ·), (r i - r j)).natDegree,
      let Q := P.map (evalRingHom (n : K))
      Q.IsSplittingField K L ∧ Nonempty (Q.Gal ≃* (L ≃ₐ[K] L)) := by
  sorry
end HilbertPrime

namespace HilbertPrime
open Finset Polynomial
universe u
variable {G : Type u} [Group G]

theorem forcing_progression {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (a : ∀ i, (ZMod (m i))ˣ)
    (C : ι → ConjClasses G) (force : Forces C) (H : ℕ → Subgroup G)
    (realize : ∀ i (p : ℕ), p.Prime → (p : ZMod (m i))=a i →
      ∃ g ∈ H p, ConjClasses.mk g=C i) :
    ∃ x : (ZMod (∏ i, m i))ˣ, ∀ p : ℕ, p.Prime → (p : ZMod (∏ i, m i))=x →
      (∀ i, (p : ZMod (m i))=a i) ∧ H p=⊤ := by
  sorry

theorem primes_forcing {ι : Type*} [Fintype ι] (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (a : ∀ i, (ZMod (m i))ˣ)
    (C : ι → ConjClasses G) (force : Forces C) (H : ℕ → Subgroup G)
    (realize : ∀ i (p : ℕ), p.Prime → (p : ZMod (m i))=a i → ∃ g ∈ H p, ConjClasses.mk g=C i)
    (B : ℕ) : ∃ p > B, p.Prime ∧ (∀ i, (p : ZMod (m i))=a i) ∧ H p=⊤ := by
  sorry

theorem quadratic_prime_hilbert (a b : ℤ) (ha : a≠0) (M : ℕ) [NeZero M] (u : (ZMod M)ˣ) (B : ℕ) :
    ∃ p > B, p.Prime ∧ (p : ZMod M)=u ∧ Irreducible (quad ((a*p+b : ℤ):ℚ)) ∧
      Nonempty ((quad ((a*p+b : ℤ):ℚ)).Gal ≃* (affineGeneric a b).Gal) := by
  sorry
end HilbertPrime
