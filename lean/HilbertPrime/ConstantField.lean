/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic
/-! # Rigidity of good specializations of constant splitting covers -/
@[expose] public section
noncomputable section
namespace HilbertPrime
open Polynomial IntermediateField Finset
universe u v w
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable {ι : Type w}

/-- Outside the collision locus, specializing a Galois-stable polynomial
root family preserves its entire coefficient field. A common denominator
from the base field is allowed. -/
theorem constant_specialization [FiniteDimensional K L] [IsGalois K L]
    (f : ι → L[X]) (permutes : ∀ (σ : L ≃ₐ[K] L) i, ∃ j, (f i).map σ.toRingEquiv.toRingHom=f j)
    (generates : adjoin K (Set.range (fun z : ι × ℕ => (f z.1).coeff z.2)) = ⊤)
    (t d : K) (hd : d ≠ 0)
    (good : Function.Injective (fun i => (f i).eval (algebraMap K L t))) :
    adjoin K (Set.range (fun i => (f i).eval (algebraMap K L t) / algebraMap K L d)) = ⊤ := by
  let root (i : ι) := (f i).eval (algebraMap K L t) / algebraMap K L d
  let E := adjoin K (Set.range root)
  change E = ⊤
  have fixed (σ : L ≃ₐ[K] L) (hσ : σ ∈ E.fixingSubgroup) (i : ι) :
      (f i).map σ.toRingEquiv.toRingHom = f i := by
    obtain ⟨j,hj⟩ := permutes σ i
    have hr := (mem_fixingSubgroup_iff E σ).mp hσ (root i) (subset_adjoin K _ ⟨i,rfl⟩)
    have he : σ ((f i).eval (algebraMap K L t)) = (f i).eval (algebraMap K L t) := by
      simpa [root, map_div₀, σ.commutes, hd] using hr
    have ev := congrArg (Polynomial.eval (algebraMap K L t)) hj
    have ht : σ.toRingEquiv.toRingHom (algebraMap K L t) = algebraMap K L t := σ.commutes t
    have eq : (f j).eval (algebraMap K L t) = (f i).eval (algebraMap K L t) := by
      rw [←ev,←ht,Polynomial.eval_map_apply,ht]; exact he
    exact hj.trans (congrArg f (good eq))
  have incl : adjoin K (Set.range (fun z : ι × ℕ => (f z.1).coeff z.2)) ≤ fixedField E.fixingSubgroup := by
    apply adjoin_le_iff.mpr
    rintro x ⟨⟨i,n⟩,rfl⟩
    apply (mem_fixedField_iff _ _).mpr
    intro σ hσ
    simpa using congrArg (fun P : L[X] => P.coeff n) (fixed σ hσ i)
  rw [generates,IsGalois.fixedField_fixingSubgroup] at incl
  exact top_unique incl

/-- A nonzero polynomial in characteristic zero avoids zero at one of the
integers from 0 through its degree, inclusive. -/
theorem small_nonroot {F : Type v} [Field F] [CharZero F] (D : F[X]) (hn : D≠0) :
    ∃ n ≤ D.natDegree, D.eval (n : F) ≠ 0 := by
  by_contra! h
  apply hn
  apply D.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := (fun i : Fin (D.natDegree+1) => (i.val : F)))
  · intro i j eq
    exact Fin.ext (Nat.cast_injective eq)
  · exact fun i => h i.val (by omega)
  · simp

/-- An explicit exceptional polynomial excludes both common poles and every
pairwise collision. This produces a small integer generating specialization. -/
theorem small_constant_specialization [FiniteDimensional K L] [IsGalois K L] [CharZero K]
    [Fintype ι] [LinearOrder ι] (f : ι → L[X]) (inj : Function.Injective f)
    (permutes : ∀ (σ : L ≃ₐ[K] L) i, ∃ j, (f i).map σ.toRingEquiv.toRingHom=f j)
    (generates : adjoin K (Set.range (fun z : ι × ℕ => (f z.1).coeff z.2)) = ⊤)
    (den : K[X]) (hden : den≠0) :
    let D := den.map (algebraMap K L) * ∏ i, ∏ j ∈ univ.filter (i < ·), (f i - f j)
    ∃ n ≤ D.natDegree, den.eval (n:K) ≠ 0 ∧
      adjoin K (Set.range (fun i => (f i).eval (n:L) / algebraMap K L (den.eval (n:K)))) = ⊤ := by
  classical
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  dsimp only
  let pairs (i : ι) := univ.filter (i < ·)
  let D := den.map (algebraMap K L) * ∏ i, ∏ j ∈ pairs i, (f i - f j)
  have hD : D ≠ 0 := mul_ne_zero ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hden)
    (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (inj.ne (mem_filter.mp hj).2.ne))
  obtain ⟨n,hn,hval⟩ := small_nonroot D hD
  have hval' := hval
  simp only [D,eval_mul,eval_prod,eval_sub,ne_eq,mul_eq_zero,not_or] at hval'
  have hd : den.eval (n:K) ≠ 0 := by
    intro hz
    apply hval'.1
    rw [← map_natCast (algebraMap K L) n,eval_map_apply,hz,map_zero]
  have distinct (i j : ι) (hij : i < j) : (f i).eval (n:L) ≠ (f j).eval (n:L) :=
    sub_ne_zero.mp (prod_ne_zero_iff.mp (prod_ne_zero_iff.mp hval'.2 i (mem_univ _)) j
      (mem_filter.mpr ⟨mem_univ _,hij⟩))
  have hi : Function.Injective (fun i => (f i).eval (algebraMap K L (n:K))) := by
    intro i j eq
    simp only [map_natCast] at eq
    exact le_antisymm (le_of_not_gt (fun h => distinct j i h eq.symm)) (le_of_not_gt (fun h => distinct i j h eq))
  exact ⟨n,hn,hd,by simpa only [map_natCast] using constant_specialization f permutes generates (n:K) _ hd hi⟩

end HilbertPrime
