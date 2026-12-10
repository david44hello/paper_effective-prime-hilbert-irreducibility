/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import HilbertPrime.Invariable
public import HilbertPrime.Sieve
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic
/-! # Centered simultaneous specialization over the rationals -/
@[expose] public section
noncomputable section
namespace HilbertPrime
open Finset
universe u v
variable {G : Type u} [Group G]

/-- Simultaneous integer representative with the optimal half-modulus bound. -/
theorem centered_crt {ι : Type v} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, p i ≠ 0)
    (cop : Pairwise (fun i j => Nat.Coprime (p i) (p j))) (a : ∀ i, ZMod (p i)) :
    ∃ t : ℤ, 2*t.natAbs ≤ ∏ i, p i ∧ ∀ i, (t : ZMod (p i))=a i := by
  let N := ∏ i, p i
  letI : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => hp i⟩
  let e := ZMod.prodEquivPi p cop
  let x : ZMod N := e.symm a
  refine ⟨x.valMinAbs,by have := ZMod.natAbs_valMinAbs_le x; change 2*_ ≤ N; omega,?_⟩
  have eq := congrArg e x.coe_valMinAbs
  rw [show e x=a from e.apply_symm_apply a] at eq
  intro i
  have atI := congrFun eq i
  rw [map_intCast] at atI
  simpa [x,e] using atI

/-- The rational forcing step for Theorem B. The caller provides the
geometric class-realization law at good residue fibers. The primes, integer
specialization, size bound and full subgroup are then obtained unconditionally. -/
theorem rational_forcing (D B r X : ℕ) (hD : D≠0) (large : 64^4 ≤ X)
    (hr : (16*r)^2 ≤ X) (budget : (16:ℝ)*B + 8*Real.log D + 8 ≤ X)
    (C : Fin r → ConjClasses G) (force : Forces C) (H : ℤ → Subgroup G)
    (localData : ∀ i (p : ℕ), p.Prime → B<p → p≤X → ¬p∣D →
      ∃ a : ZMod p, ∀ t : ℤ, (t : ZMod p)=a → ∃ g ∈ H t, ConjClasses.mk g=C i) :
    ∃ (p : Fin r ↪ ℕ) (t : ℤ),
      (∀ i, (p i).Prime ∧ B<p i ∧ p i≤X ∧ ¬p i∣D) ∧
      2*t.natAbs ≤ ∏ i, p i ∧ (∏ i, p i) ≤ X^r ∧ H t=⊤ := by
  classical
  obtain ⟨p,hp⟩ := small_good_primes D B r X hD large hr budget
  choose a ha using fun i => localData i (p i) (hp i).1 (hp i).2.1 (hp i).2.2.1 (hp i).2.2.2
  have cop : Pairwise (fun i j => Nat.Coprime (p i) (p j)) :=
    fun i j ne => (Nat.coprime_primes (hp i).1 (hp j).1).mpr (p.injective.ne ne)
  obtain ⟨t,ht,red⟩ := centered_crt (p : Fin r → ℕ) (fun i => (hp i).1.ne_zero) cop a
  refine ⟨p,t,hp,ht,?_,force _ fun i => ha i t (red i)⟩
  simpa using Finset.prod_le_prod' (s := (univ : Finset (Fin r))) (g := fun _ => X) (fun i _ => (hp i).2.2.1)

end HilbertPrime
