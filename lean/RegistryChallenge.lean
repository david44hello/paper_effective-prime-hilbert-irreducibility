/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.NumberTheory.Chebyshev

/-!
# Effective integral Hilbert specialization for the affine quadratic family over ℚ

This comparison covers only the affine quadratic case of the integral problem
in Theorem B and Theorem 5.1(1). It adds a prescribed residue class and an
explicit size bound. Remark 5.2 credits Pierre Dèbes for the good-prime and
Chinese remainder method over ℚ. The auxiliary prime is used to construct
an integer witness. No effective prime bound or general number-field result
is claimed. The other 26 unconditional results and three separate conditional
deductions lie outside this comparison.
-/

@[expose] public section
noncomputable section

namespace HilbertPrime
open Polynomial Finset

def quad {F : Type*} [Field F] (a : F) : F[X] := X^2-C a

def affineGeneric (a b : ℤ) : (RatFunc ℚ)[X] :=
  quad (algebraMap ℚ[X] (RatFunc ℚ) (C (a:ℚ)*X+C (b:ℚ)))

/-- For integers a ≠ 0 and b, positive M and any residue u modulo M, there is
an integer t in that class with 2|t| ≤ M (64⁴ + 8 ceil(ln(|a| M)) + 40).
The polynomial X² − (at + b) is irreducible over ℚ and its Galois group has
order two and is isomorphic to that of X² − (aT + b) over ℚ(T). -/
theorem quadratic_hilbert (a b : ℤ) (ha : a ≠ 0) (M : ℕ) [NeZero M] (u : ZMod M) :
    let X₀ := 64^4 + 8*⌈Real.log (a.natAbs*M : ℕ)⌉₊ + 40
    ∃ t : ℤ, (t : ZMod M)=u ∧ 2*t.natAbs ≤ M*X₀ ∧
      Irreducible (quad ((a*t+b:ℤ):ℚ)) ∧ Nat.card (quad ((a*t+b:ℤ):ℚ)).Gal=2 ∧
      Nonempty ((quad ((a*t+b:ℤ):ℚ)).Gal ≃* (affineGeneric a b).Gal) := by
  sorry
end HilbertPrime
