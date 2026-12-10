/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Companion.ERH
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Tactic
/-! # UNREFEREED effective Chebotarev selection of distinct primes

The Frobenius class at each unramified prime, the set of ramified primes,
and the analytic passage from extended RH to Lemma 2.3 are input data. -/
@[expose] public section
noncomputable section
namespace HilbertPrimeCompanion
open NumberField Finset
universe u v
variable {K : Type u} [Field K] [NumberField K]
variable {L : Type v} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

def placeNorm (v : FinitePlace K) : ℕ := Ideal.absNorm v.maximalIdeal.asIdeal

def logCost (s : Finset (FinitePlace K)) : ℝ := ∑ v ∈ s, Real.log (placeNorm v)

/-- The bad-set bound of Lemma 2.3, in the printed normalization. -/
def ChebotarevAvoidance (c : ℝ) (ram : Finset (FinitePlace K))
    (frob : FinitePlace K → ConjClasses (L ≃ₐ[K] L)) : Prop :=
  let e : ℝ := Nat.card (L ≃ₐ[K] L)
  let d : ℝ := Module.finrank ℚ K
  let m := Real.log (NumberField.discr K).natAbs + logCost ram + d*Real.log (2*e)
  ∀ S : Finset (FinitePlace K), ram ⊆ S → ∀ (B X : ℝ), 2 ≤ B →
    c*(e^2*m^2+e*(logCost S+d*B)) ≤ X → ∀ C,
    ∃ v ∉ S, B < placeNorm v ∧ (placeNorm v : ℝ) ≤ X ∧ frob v=C

/-- The successive exclusions in Theorem 5.1 cost at most r log X.
The finite Galois group and prime norms in the statement are genuine. -/
theorem select_frobenius (c B X : ℝ) (hc : 16 ≤ c) (hB : 2 ≤ B) (hX : 1 ≤ X)
    (ram S : Finset (FinitePlace K)) (rs : ram ⊆ S)
    (frob : FinitePlace K → ConjClasses (L ≃ₐ[K] L)) (erh : ExtendedRH L)
    (analytic : ExtendedRH L → ChebotarevAvoidance c ram frob)
    (r : ℕ) (C : Fin r → ConjClasses (L ≃ₐ[K] L))
    (bound :
      let e : ℝ := Nat.card (L ≃ₐ[K] L)
      let d : ℝ := Module.finrank ℚ K
      let m := Real.log (NumberField.discr K).natAbs + logCost ram + d*Real.log (2*e)
      c*(e^2*m^2+e*(logCost S+r*Real.log X+d*B)) ≤ X) :
    ∃ p : Fin r ↪ FinitePlace K, ∀ i, p i ∉ S ∧ B < placeNorm (p i) ∧
      (placeNorm (p i):ℝ) ≤ X ∧ frob (p i)=C i := by
  classical
  let ok (i : Fin r) (v : FinitePlace K) := v ∉ S ∧ B < placeNorm v ∧
    (placeNorm v:ℝ) ≤ X ∧ frob v=C i
  have step (A : Finset (Fin r)) : ∃ p : A ↪ FinitePlace K, ∀ i, ok i.val (p i) := by
    induction A using Finset.induction with
    | empty => exact ⟨Function.Embedding.ofIsEmpty,fun i => False.elim (notMem_empty _ i.property)⟩
    | insert a A ha ih =>
      obtain ⟨p,hp⟩ := ih
      let used := univ.map p
      have logNonneg (v : FinitePlace K) : 0 ≤ Real.log (placeNorm v) := by
        cases eq : placeNorm v with
        | zero => simp
        | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      have cost : logCost (S ∪ used) ≤ logCost S + (r:ℝ)*Real.log X := by
        have add := sum_union_inter (f := fun v : FinitePlace K => Real.log (placeNorm v)) (s₁ := S) (s₂ := used)
        have nn := sum_nonneg (s := S ∩ used) (fun v _ => logNonneg v)
        have small : logCost used ≤ (r:ℝ)*Real.log X := by
          rw [logCost,show used=univ.map p by rfl,sum_map]
          calc
            _ ≤ ∑ _i : A, Real.log X := sum_le_sum fun i _ =>
              Real.log_le_log (by have := (hp i).2.1; linarith) (hp i).2.2.1
            _ ≤ _ := by
              simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.card_le_univ.trans_eq (Fintype.card_fin r)) (Real.log_nonneg hX)
        unfold logCost at *
        linarith
      have estimate := analytic erh (S ∪ used) (rs.trans Finset.subset_union_left) B X hB
      obtain ⟨v,hv,lo,hi',cl⟩ := estimate (le_trans (by gcongr) bound) (C a)
      have fresh (j : A) : v ≠ p j := fun eq => hv (mem_union_right _ (Finset.mem_map.mpr ⟨j,mem_univ _,eq.symm⟩))
      let tail (i : ↥(insert a A)) (ne : i.val ≠ a) : A :=
        ⟨i.val, (mem_insert.mp i.property).resolve_left ne⟩
      let f (i : ↥(insert a A)) := if h : i.val=a then v else p (tail i h)
      have inj : Function.Injective f := by
        intro i j eq
        by_cases hi : i.val=a <;> by_cases hj : j.val=a
        · exact Subtype.ext (hi.trans hj.symm)
        · exact False.elim (fresh (tail j hj) (by simpa [f,hi,hj] using eq))
        · exact False.elim (fresh (tail i hi) (by simpa [f,hi,hj] using eq.symm))
        · exact Subtype.ext (congrArg (fun z : A => z.val) (p.injective (by simpa [f,hi,hj] using eq) : tail i hi=tail j hj))
      refine ⟨⟨f,inj⟩,fun i => ?_⟩
      change ok i.val (f i)
      by_cases hi : i.val=a
      · simpa [f,hi] using (show ok a v from ⟨fun h => hv (mem_union_left _ h),lo,hi',cl⟩)
      · simpa [f,hi,tail] using hp (tail i hi)
  obtain ⟨p,hp⟩ := step univ
  let e : Fin r ↪ (univ : Finset (Fin r)) := ⟨fun i => ⟨i,mem_univ _⟩,fun _ _ h => congrArg Subtype.val h⟩
  exact ⟨e.trans p,fun i => hp (e i)⟩

end HilbertPrimeCompanion
