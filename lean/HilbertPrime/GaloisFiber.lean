/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import HilbertPrime.ConstantField
public import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Tactic
/-! # Splitting fields of specialized monic constant covers -/
@[expose] public section
noncomputable section
namespace HilbertPrime
open Polynomial IntermediateField Finset
universe u v w
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable {ι : Type w} [Fintype ι]

private theorem permutes_roots (P : Polynomial K[X]) (r : ι → L[X])
    (fac : P.map (mapRingHom (algebraMap K L)) = ∏ i, (X - C (r i))) :
    ∀ (σ : L ≃ₐ[K] L) i, ∃ j, (r i).map σ.toRingEquiv.toRingHom = r j := by
  classical
  intro σ i
  let h := mapRingHom σ.toRingEquiv.toRingHom
  have inv : h.comp (mapRingHom (algebraMap K L))=mapRingHom (algebraMap K L) := by
    ext x <;> simp [h,σ.commutes]
  have act := congrArg (Polynomial.map h) fac
  rw [Polynomial.map_map,inv,fac] at act
  have atI := congrArg (Polynomial.eval (h (r i))) act
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_prod,eval_sub,eval_X,eval_C] at atI
  have zero : (∏ j, (h (r i)-r j))=0 := atI.trans (prod_eq_zero (mem_univ i) (sub_self _))
  obtain ⟨j,_,e⟩ := prod_eq_zero_iff.mp zero
  exact ⟨j,sub_eq_zero.mp e⟩

/-- A monic bivariate cover factored over a fixed finite Galois coefficient
field has a small integral specialization whose actual polynomial splitting
field is the whole extension. The bound is the degree of the collision
polynomial built from the polynomial root functions. -/
theorem constant_cover_galois [FiniteDimensional K L] [IsGalois K L] [CharZero K]
    [LinearOrder ι] (P : Polynomial K[X]) (r : ι → L[X]) (inj : Function.Injective r)
    (fac : P.map (mapRingHom (algebraMap K L)) = ∏ i, (X - C (r i)))
    (spans : adjoin K (Set.range (fun z : ι × ℕ => (r z.1).coeff z.2)) = ⊤) :
    ∃ n ≤ (∏ i, ∏ j ∈ univ.filter (i < ·), (r i - r j)).natDegree,
      let Q := P.map (evalRingHom (n : K))
      Q.IsSplittingField K L ∧ Nonempty (Q.Gal ≃* (L ≃ₐ[K] L)) := by
  classical
  obtain ⟨n,hn,_,gen⟩ := small_constant_specialization r inj (permutes_roots P r fac) spans 1 one_ne_zero
  refine ⟨n,by simpa using hn,?_⟩
  let Q := P.map (evalRingHom (n : K))
  let a (i : ι) := (r i).eval (n:L)
  have fg : Q.map (algebraMap K L)=∏ i, (X - C (a i)) := by
    have eq : (algebraMap K L).comp (evalRingHom (n:K)) = (evalRingHom (n:L)).comp (mapRingHom (algebraMap K L)) := by
      ext x <;> simp
    unfold Q
    rw [Polynomial.map_map,eq,←Polynomial.map_map,fac]
    simp [a,Polynomial.map_prod]
  haveI : Q.IsSplittingField K L := by
    rw [isSplittingField_iff_intermediateField]
    constructor
    · rw [fg]; exact Splits.prod fun i _ => Splits.X_sub_C _
    · have lower : Set.range a ⊆ Q.rootSet L := by
        rintro x ⟨i,rfl⟩
        apply mem_rootSet'.mpr
        constructor
        · rw [fg]; exact prod_ne_zero_iff.mpr fun j _ => X_sub_C_ne_zero _
        · rw [← eval_map_algebraMap,fg,eval_prod]
          exact prod_eq_zero (mem_univ i) (by simp)
      have ad := adjoin.mono K _ _ lower
      have top : adjoin K (Set.range a)=⊤ := by simpa [a] using gen
      exact top_unique (top ▸ ad)
  exact ⟨inferInstance,⟨(IsSplittingField.algEquiv L Q).symm.autCongr⟩⟩

end HilbertPrime
