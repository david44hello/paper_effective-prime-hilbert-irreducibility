/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import HilbertPrime.PrimeFibers
import Mathlib.Tactic
/-! # UNREFEREED analytic inputs for effective prime Hilbert irreducibility

The announced Dedekind-zeta assertion is given as an explicit proposition.
For a quantitative prime result the caller must also supply the analytic
least-prime estimate under that assertion. -/
@[expose] public section
noncomputable section
namespace HilbertPrimeCompanion
open Filter NumberField HilbertPrime Finset
open scoped Topology
universe u v

/-- Printed Theorem 2.1 over a specified number field with the regularization
at 1 and the zero condition throughout the positive half-plane. -/
def ExtendedRH (K : Type u) [Field K] [NumberField K] : Prop :=
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s=(s-1)*dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → Z s=0 → s.re=1/2

/-- The zero-transfer in Proposition 2.2. A holomorphic factorization on
the half-plane of absolute convergence is enough. Analytic uniqueness
extends it to the whole plane. -/
theorem factor_zero_line (K : Type u) [Field K] [NumberField K] (erh : ExtendedRH K)
    (L R : ℂ → ℂ) (hL : Differentiable ℂ L) (hR : Differentiable ℂ R)
    (factorization : ∀ s : ℂ, 1 < s.re → (s-1)*dedekindZeta K s=L s*R s) :
    ∀ s : ℂ, 0 < s.re → L s=0 → s.re=1/2 := by
  obtain ⟨Z,hZ,agree,zero⟩ := erh
  have localEq : Z =ᶠ[𝓝 (2:ℂ)] (fun s => L s*R s) := by
    have near : {s : ℂ | 1 < s.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact Filter.mem_of_superset near fun s hs => (agree s hs).trans (factorization s hs)
  have eq : Z = (fun s => L s * R s) :=
    AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hZ.analyticAt z) (fun z _ => (hL.mul hR).analyticAt z) localEq
  intro s pos hs
  exact zero s pos (by simp [eq,hs])

/-- The quantitative prime-in-progression interface used by the rational
ray-class step. U is an explicit upper bound in terms of the modulus. -/
def PrimeProgressionBound (U : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (x : (ZMod m)ˣ), ∃ p : ℕ, p.Prime ∧ (p : ZMod m)=x ∧ (p:ℝ) ≤ U m

/-- With the ERH-to-progression estimate supplied, simultaneous unit
residues and forcing conjugacy classes produce one prime of bounded size
with the full specialized subgroup. -/
theorem effective_prime_forcing {G : Type u} [Group G] {ι : Type v} [Fintype ι]
    (U : ℕ → ℝ) (erh : ExtendedRH ℚ) (rayBound : ExtendedRH ℚ → PrimeProgressionBound U)
    (m : ι → ℕ) (hm : ∀ i, m i ≠ 0) (cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (a : ∀ i, (ZMod (m i))ˣ) (C : ι → ConjClasses G) (force : Forces C) (H : ℕ → Subgroup G)
    (realize : ∀ i (p : ℕ), p.Prime → (p : ZMod (m i))=a i → ∃ g ∈ H p, ConjClasses.mk g=C i) :
    ∃ p : ℕ, p.Prime ∧ (∀ i, (p : ZMod (m i))=a i) ∧ H p=⊤ ∧ (p:ℝ) ≤ U (∏ i, m i) := by
  letI : NeZero (∏ i, m i) := ⟨prod_ne_zero_iff.mpr fun i _ => hm i⟩
  obtain ⟨x,hx⟩ := forcing_progression m cop a C force H realize
  obtain ⟨p,hp,eq,bd⟩ := rayBound erh _ x
  exact ⟨p,hp,(hx p hp eq).1,(hx p hp eq).2,bd⟩

end HilbertPrimeCompanion
