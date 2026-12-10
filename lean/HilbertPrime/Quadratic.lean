/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import HilbertPrime.Specialization
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
/-! # An effective Hilbert specialization with its genuine generic Galois group -/
@[expose] public section
noncomputable section
namespace HilbertPrime
open Polynomial Finset

def quad {F : Type*} [Field F] (a : F) : F[X] := X^2-C a

def affineGeneric (a b : ℤ) : (RatFunc ℚ)[X] :=
  quad (algebraMap ℚ[X] (RatFunc ℚ) (C (a:ℚ)*X+C (b:ℚ)))

private theorem quadratic_group {F : Type*} [Field F] [CharZero F] (a : F) (ha : ¬IsSquare a) :
    Irreducible (quad a) ∧ Nat.card (quad a).Gal = 2 := by
  let P := quad a
  have irr : Irreducible P := X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun x eq =>
    ha ((isSquare_iff_exists_sq _).mpr ⟨x,eq.symm⟩))
  have deg : P.natDegree=2 := natDegree_X_pow_sub_C
  have dvd := Polynomial.Gal.prime_degree_dvd_card irr (deg ▸ Nat.prime_two)
  rw [deg] at dvd
  let L := P.SplittingField
  haveI : Fact ((P.map (algebraMap F L)).Splits) := ⟨SplittingField.splits P⟩
  have bound := Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective P L)
  have card : Nat.card (P.rootSet L)=2 := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree irr.separable (SplittingField.splits P),deg]
  rw [Nat.card_perm,card,Nat.factorial_two] at bound
  exact ⟨irr,le_antisymm bound (Nat.le_of_dvd Nat.card_pos dvd)⟩

theorem affine_generic_group (a b : ℤ) (ha : a ≠ 0) :
    Irreducible (affineGeneric a b) ∧ Nat.card (affineGeneric a b).Gal = 2 := by
  apply quadratic_group
  let f : ℚ[X] := C (a:ℚ)*X + C (b:ℚ)
  have deg : f.natDegree=1 := by unfold f; rw [natDegree_add_C,natDegree_C_mul_X _ (by exact_mod_cast ha : (a:ℚ)≠0)]
  have dg : (algebraMap ℚ[X] (RatFunc ℚ) f).intDegree=1 := by rw [RatFunc.intDegree_polynomial,deg]; rfl
  rintro ⟨q,eq⟩
  change algebraMap ℚ[X] (RatFunc ℚ) f=q*q at eq
  have hq : q ≠ 0 := by rintro rfl; simp [eq] at dg
  rw [eq,RatFunc.intDegree_mul hq hq] at dg
  omega

/-- For the whole regular family X²−(aT+b), in every prescribed progression
modulo M, an explicit logarithmic-size specialization has the generic Galois
group. The proof constructs a nonsquare residue at an auxiliary odd prime. -/
theorem quadratic_hilbert (a b : ℤ) (ha : a ≠ 0) (M : ℕ) [NeZero M] (u : ZMod M) :
    let X₀ := 64^4 + 8*⌈Real.log (a.natAbs*M : ℕ)⌉₊ + 40
    ∃ t : ℤ, (t : ZMod M)=u ∧ 2*t.natAbs ≤ M*X₀ ∧
      Irreducible (quad ((a*t+b:ℤ):ℚ)) ∧ Nat.card (quad ((a*t+b:ℤ):ℚ)).Gal=2 ∧
      Nonempty ((quad ((a*t+b:ℤ):ℚ)).Gal ≃* (affineGeneric a b).Gal) := by
  classical
  let D := a.natAbs*M
  let X₀ := 64^4 + 8*⌈Real.log D⌉₊ + 40
  have hd : D ≠ 0 := Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr ha) (NeZero.ne _)
  have budget : (16:ℝ)*2+8*Real.log D+8 ≤ X₀ := by
    dsimp [X₀]; push_cast; linarith [Nat.le_ceil (Real.log D)]
  obtain ⟨ps,hps⟩ := small_good_primes D 2 1 X₀ hd (by dsimp [X₀]; omega) (by dsimp [X₀]; omega) budget
  let p := ps 0
  obtain ⟨prime,odd,hpx,hgood⟩ := hps 0
  letI : Fact p.Prime := ⟨prime⟩
  have cop : M.Coprime p := (prime.coprime_iff_not_dvd.mpr (fun h => hgood (dvd_mul_of_dvd_right h _))).symm
  have hn : (a : ZMod p) ≠ 0 := fun eq => hgood (dvd_mul_of_dvd_left (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq)) _)
  obtain ⟨y,hy⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; change ps 0 ≠ 2; omega)
  let v := (y-b)/(a : ZMod p)
  let e := ZMod.chineseRemainder cop
  let x := e.symm (u,v)
  let t := x.valMinAbs
  have eq : e (t : ZMod (M*p))=(u,v) := by rw [show (t : ZMod (M*p))=x from x.coe_valMinAbs]; exact e.apply_symm_apply _
  rw [map_intCast] at eq
  have h0 := congrArg Prod.fst eq
  have h1 := congrArg Prod.snd eq
  change (t : ZMod p)=v at h1
  have residue : ((a*t+b : ℤ) : ZMod p)=y := by push_cast; rw [h1]; dsimp [v]; field_simp; ring
  have nqr : ¬IsSquare ((a*t+b:ℤ):ℚ) := by
    intro h
    obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp h
    exact hy ⟨(w : ZMod p),by rw [←residue,hw,Int.cast_mul]⟩
  obtain ⟨irr,ord⟩ := quadratic_group _ nqr
  have ord' := (affine_generic_group a b ha).2
  refine ⟨t,h0,?_,irr,ord,⟨mulEquivOfPrimeCardEq ord ord'⟩⟩
  have bnd := ZMod.natAbs_valMinAbs_le x
  have m : 2*t.natAbs ≤ M*p := by dsimp [t]; omega
  exact m.trans (Nat.mul_le_mul_left M hpx)

end HilbertPrime
