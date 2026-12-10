/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic
/-! # Covering radius in ideal cosets, the rounding step of Lemma 4.2 -/
@[expose] public section
noncomputable section
namespace HilbertPrime
open Finset Module NumberField
open scoped nonZeroDivisors Classical
universe u v
variable {ι : Type u} [Fintype ι]

/-- Rounding the real coordinates in any independent spanning lattice frame
bounds the covering radius by half the sum of the basis-vector norms. -/
theorem round_basis {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis ι ℝ E) (x : E) :
    ∃ c : ι → ℤ, ‖x - ∑ i, c i • b i‖ ≤ (∑ i, ‖b i‖) / 2 := by
  classical
  let c (i : ι) := round (b.repr x i)
  refine ⟨c,?_⟩
  have eq : x - ∑ i, c i • b i = ∑ i, (b.repr x i - (c i:ℝ)) • b i := by
    simp only [sub_smul,sum_sub_distrib,Int.cast_smul_eq_zsmul,b.sum_repr]
  rw [eq]
  calc
    _ ≤ ∑ i, ‖(b.repr x i - (c i:ℝ)) • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (1/2 : ℝ)*‖b i‖ := by
      apply sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_sub_round _) (norm_nonneg _)
    _ = _ := by rw [←mul_sum]; ring

/-- Every coset of a nonzero fractional ideal has a representative of house
at most half the total norm of its canonical mixed-embedding lattice basis. -/
theorem ideal_coset_cover (K : Type v) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : K) :
    ∃ t₀ : K, t-t₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ∧
      ‖mixedEmbedding K t₀‖ ≤ (∑ i, ‖mixedEmbedding.fractionalIdealLatticeBasis K I i‖)/2 := by
  classical
  let b := mixedEmbedding.fractionalIdealLatticeBasis K I
  obtain ⟨c,h⟩ := round_basis b (mixedEmbedding K t)
  have inside : (∑ i, c i • b i) ∈ Submodule.span ℤ (Set.range b) :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  obtain ⟨a,ha,eq⟩ := (mixedEmbedding.mem_span_fractionalIdealLatticeBasis K I).mp inside
  exact ⟨t-a,by simpa using ha,by simpa only [map_sub,eq] using h⟩

end HilbertPrime
