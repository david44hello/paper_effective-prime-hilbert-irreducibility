/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
/-! # Unconditional rational prime selection with a bad-prime budget -/
@[expose] public section
noncomputable section
namespace HilbertPrime
open Nat Finset Real

private theorem theta_lower (X : ℕ) (hX : 64^4 ≤ X) : (X : ℝ)/2 ≤ Chebyshev.theta X := by
  let y := √(√(X : ℝ))
  have x0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have big : (64:ℝ)^4 ≤ X := by exact_mod_cast hX
  have hy : 64 ≤ y := Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by nlinarith only [big]))
  have ys : y^2 = √(X : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have y4 : y^4 = X := by rw [show y^4=(y^2)^2 by ring,ys,Real.sq_sqrt x0]
  have yp : 0 < y := by linarith
  have logX : Real.log (X : ℝ) ≤ 4*y := by
    rw [←y4,Real.log_pow]
    norm_num1
    linarith [Real.log_le_sub_one_of_pos yp]
  have xp : (0:ℝ) < X := by linarith
  have logNext : Real.log ((X:ℝ)+1) ≤ 1 + 4*y := by
    calc
      _ ≤ Real.log (2*(X:ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ _ := by rw [Real.log_mul (by norm_num) xp.ne']; linarith [Real.log_two_lt_d9]
  have lower := Chebyshev.theta_ge X
  have log2 : (11:ℝ)/16 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have work := mul_le_mul_of_nonneg_left log2 x0
  have cost := mul_le_mul_of_nonneg_left logX (show 0 ≤ 2*√(X:ℝ) by positivity)
  rw [←ys] at cost lower
  have extra : 1 + 4*y ≤ y^3 := by nlinarith [sq_nonneg y, mul_nonneg (show 0≤y^2 by positivity) (show 0≤y-64 by linarith),sq_nonneg (y-1)]
  have room : 64*y^3 ≤ (X:ℝ) := by rw [←y4]; nlinarith [mul_nonneg (show 0 ≤ y^3 by positivity) (show 0 ≤ y-64 by linarith)]
  nlinarith only [lower,work,cost,extra,room,logNext]

private theorem budget (D B X : ℕ) (hD : D≠0) :
    let good := (primesLE X).filter fun p => B < p ∧ ¬ p ∣ D
    Chebyshev.theta X ≤ Chebyshev.theta B + Real.log D + good.card * Real.log X := by
  classical
  dsimp only
  let S := (primesLE X).filter fun p => B < p ∧ ¬ p ∣ D
  let w (p : ℕ) := Real.log (p:ℝ)
  have pos (p : ℕ) : 0 ≤ w p := by cases p with
    | zero => simp [w]
    | succ p => exact log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p))
  have sub : primesLE X ⊆ primesLE B ∪ D.primeFactors ∪ S := by
    intro p hp
    rcases le_or_gt p B with h | h
    · exact mem_union_left _ (mem_union_left _ (mem_primesLE.mpr ⟨h,prime_of_mem_primesLE hp⟩))
    by_cases hd : p ∣ D
    · exact mem_union_left _ (mem_union_right _ ((prime_of_mem_primesLE hp).mem_primeFactors hd hD))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h,hd⟩)
  have union (s t : Finset ℕ) : ∑ p ∈ s ∪ t, w p ≤ (∑ p ∈ s, w p) + ∑ p ∈ t, w p := by
    have eq := sum_union_inter (f := w) (s₁ := s) (s₂ := t)
    linarith [sum_nonneg (s := s ∩ t) (fun i _ => pos i)]
  have bad : ∑ p ∈ D.primeFactors, w p ≤ Real.log D := by
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hD) (Nat.prod_primeFactors_dvd D)
    have nn : 0 < ∏ p ∈ D.primeFactors, (p:ℝ) := prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    rw [show (∑ p ∈ D.primeFactors, w p) = Real.log (∏ p ∈ D.primeFactors, (p:ℝ)) by
      rw [Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]]
    apply Real.log_le_log nn
    rw [← Nat.cast_prod]
    exact_mod_cast h
  have good : ∑ p ∈ S, w p ≤ S.card * Real.log X := by
    calc
      _ ≤ ∑ _p ∈ S, Real.log X := by
        apply sum_le_sum
        intro p hp
        have hp' := (mem_filter.mp hp).1
        exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp').pos) (by exact_mod_cast Nat.le_of_mem_primesLE hp')
      _ = _ := by simp
  rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log]
  have init := sum_le_sum_of_subset_of_nonneg (f := w) sub fun p _ _ => pos p
  exact init.trans ((union _ _).trans (add_le_add ((union _ _).trans (add_le_add le_rfl bad)) good))

/-- A finite set of distinct rational primes above B, prime to a given nonzero
bad integer D, below a bound linear in Real.log D. All constants are explicit. -/
theorem small_good_primes (D B r X : ℕ) (hD : D ≠ 0) (hlarge : 64^4 ≤ X)
    (hr : (16*r)^2 ≤ X) (hbudget : (16:ℝ)*B+8*Real.log D+8 ≤ X) :
    ∃ p : Fin r ↪ ℕ, ∀ i, (p i).Prime ∧ B < p i ∧ p i ≤ X ∧ ¬ p i ∣ D := by
  classical
  let S := (primesLE X).filter fun p => B < p ∧ ¬ p ∣ D
  have enough : r ≤ S.card := by
    by_contra! small
    have b := budget D B X hD
    change Chebyshev.theta X ≤ Chebyshev.theta B + Real.log D + (S.card:ℝ) * Real.log X at b
    have upper := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg B)
    have log4 : Real.log 4 ≤ 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num1; linarith [Real.log_two_lt_d9]
    have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
    have xp : (0:ℝ) < X := by linarith
    have rt : (16:ℝ)*r ≤ √(X:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hr)
    have lx : Real.log (X:ℝ) ≤ 2 * √(X:ℝ) := by linarith [Real.log_sqrt xp.le,Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 xp)]
    have sc : (S.card:ℝ) ≤ r := by exact_mod_cast small.le
    have loss := mul_le_mul sc lx (Real.log_nonneg hx) (Nat.cast_nonneg r)
    have prod := mul_le_mul_of_nonneg_right rt (Real.sqrt_nonneg (X:ℝ))
    nlinarith only [b,theta_lower X hlarge,upper,mul_le_mul_of_nonneg_right log4 (Nat.cast_nonneg B),
      hbudget,loss,prod,Real.sq_sqrt xp.le]
  obtain ⟨T,hT,card⟩ := exists_subset_card_eq enough
  refine ⟨(T.orderEmbOfFin card).toEmbedding,fun i => ?_⟩
  obtain ⟨hp,gt,good⟩ := mem_filter.mp (hT (T.orderEmbOfFin_mem card i))
  exact ⟨prime_of_mem_primesLE hp,gt,le_of_mem_primesLE hp,good⟩

end HilbertPrime
