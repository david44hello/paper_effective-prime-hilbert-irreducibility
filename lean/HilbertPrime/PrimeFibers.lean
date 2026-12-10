/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import HilbertPrime.Quadratic
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import all HilbertPrime.Quadratic
import Mathlib.Tactic
/-! # Prime specializations with prescribed local behavior -/
@[expose] public section
noncomputable section
namespace HilbertPrime
open Finset Polynomial
universe u
variable {G : Type u} [Group G]

/-- The CRT package can be chosen to be a unit. All primes in this single
progression then satisfy the local Frobenius constraints. -/
theorem forcing_progression {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (a : ∀ i, (ZMod (m i))ˣ)
    (C : ι → ConjClasses G) (force : Forces C) (H : ℕ → Subgroup G)
    (realize : ∀ i (p : ℕ), p.Prime → (p : ZMod (m i))=a i →
      ∃ g ∈ H p, ConjClasses.mk g=C i) :
    ∃ x : (ZMod (∏ i, m i))ˣ, ∀ p : ℕ, p.Prime → (p : ZMod (∏ i, m i))=x →
      (∀ i, (p : ZMod (m i))=a i) ∧ H p=⊤ := by
  let e := ZMod.prodEquivPi m cop
  let U : (∀ i, ZMod (m i))ˣ :=
    ⟨fun i => a i,fun i => ↑(a i)⁻¹,funext fun i => (a i).val_inv,funext fun i => (a i).inv_val⟩
  let x := Units.map e.symm.toMonoidHom U
  refine ⟨x,fun p hp eq => ?_⟩
  have h := congrArg e eq
  change e (p : ZMod (∏ i, m i)) = e (e.symm U.val) at h
  rw [map_natCast,e.apply_symm_apply] at h
  have res (i) : (p : ZMod (m i))=a i := congrFun h i
  exact ⟨res,force _ fun i => realize i p hp (res i)⟩

/-- A qualitative prime version for arbitrary forcing families, with
arbitrarily large primes by Mathlib's Dirichlet theorem. -/
theorem primes_forcing {ι : Type*} [Fintype ι] (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (a : ∀ i, (ZMod (m i))ˣ)
    (C : ι → ConjClasses G) (force : Forces C) (H : ℕ → Subgroup G)
    (realize : ∀ i (p : ℕ), p.Prime → (p : ZMod (m i))=a i → ∃ g ∈ H p, ConjClasses.mk g=C i)
    (B : ℕ) : ∃ p > B, p.Prime ∧ (∀ i, (p : ZMod (m i))=a i) ∧ H p=⊤ := by
  haveI : NeZero (∏ i, m i) := ⟨prod_ne_zero_iff.mpr fun i _ => hm i⟩
  obtain ⟨x,hx⟩ := forcing_progression m cop a C force H realize
  obtain ⟨p,gt,hp,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod x.isUnit B
  exact ⟨p,gt,hp,hx p hp eq⟩

private theorem nonsquare_away (p : ℕ) [Fact p.Prime] (hp : 3 < p) (b : ZMod p) :
    ∃ y : ZMod p, ¬IsSquare y ∧ y ≠ b := by
  obtain ⟨s,hs⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
  by_cases eq : s=b
  · subst b
    have nz (i : ℕ) (hi : 0 < i) (hlt : i<p) : (i : ZMod p) ≠ 0 :=
      fun h => (Nat.not_dvd_of_pos_of_lt hi hlt) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have h2 : (2 : ZMod p)≠0 := nz 2 (by decide) (by omega)
    have h3 : (3 : ZMod p)≠0 := nz 3 (by decide) hp
    refine ⟨4*s,?_,?_⟩
    · rintro ⟨w,hw⟩
      apply hs
      refine ⟨w/2,?_⟩
      field_simp; linear_combination hw
    · intro h
      have zero : (3:ZMod p)*s=0 := by linear_combination h
      exact hs ((mul_eq_zero.mp zero).resolve_left h3 ▸ IsSquare.zero)
  · exact ⟨s,hs,eq⟩

/-- The quadratic family also has arbitrarily large prime specializations
in every reduced residue class. The specialized and generic Galois groups
are actual Mathlib polynomial Galois groups. -/
theorem quadratic_prime_hilbert (a b : ℤ) (ha : a≠0) (M : ℕ) [NeZero M] (u : (ZMod M)ˣ) (B : ℕ) :
    ∃ p > B, p.Prime ∧ (p : ZMod M)=u ∧ Irreducible (quad ((a*p+b : ℤ):ℚ)) ∧
      Nonempty ((quad ((a*p+b : ℤ):ℚ)).Gal ≃* (affineGeneric a b).Gal) := by
  classical
  let D := a.natAbs*M
  obtain ⟨q,hq,prime⟩ := Nat.exists_infinite_primes (D+4)
  have hd : 0 < D := Nat.mul_pos (Int.natAbs_pos.mpr ha) (Nat.pos_of_ne_zero (NeZero.ne M))
  have bad : ¬ q ∣ D := Nat.not_dvd_of_pos_of_lt hd (by omega)
  letI : Fact q.Prime := ⟨prime⟩
  have cop : M.Coprime q := (prime.coprime_iff_not_dvd.mpr (fun h => bad (dvd_mul_of_dvd_right h _))).symm
  have hn : (a : ZMod q) ≠ 0 := fun eq => bad (dvd_mul_of_dvd_left (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq)) _)
  obtain ⟨y,hy,ne⟩ := nonsquare_away q (by omega) (b : ZMod q)
  let v := (y-b)/(a : ZMod q)
  have vn : v ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) hn
  let e := ZMod.chineseRemainder cop
  let w : (ZMod M × ZMod q)ˣ := ⟨(u,v),(↑u⁻¹,v⁻¹),by ext <;> simp [vn],by ext <;> simp [vn]⟩
  let x := Units.map e.symm.toMonoidHom w
  obtain ⟨p,gt,hp,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod x.isUnit B
  have congr := congrArg e eq
  change e (p : ZMod (M*q))=e (e.symm w.val) at congr
  rw [map_natCast,e.apply_symm_apply] at congr
  have hv : (p : ZMod q)=v := congrArg Prod.snd congr
  have residue : ((a*p+b : ℤ) : ZMod q)=y := by push_cast; rw [hv]; dsimp [v]; field_simp; ring
  have nqr : ¬IsSquare ((a*p+b:ℤ):ℚ) := by
    intro h; obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp h
    exact hy ⟨(w : ZMod q),by rw [←residue,hw,Int.cast_mul]⟩
  obtain ⟨irr,ord⟩ := quadratic_group _ nqr
  exact ⟨p,gt,hp,congrArg Prod.fst congr,irr,⟨mulEquivOfPrimeCardEq ord (affine_generic_group a b ha).2⟩⟩

end HilbertPrime
