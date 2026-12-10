/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import HilbertPrime.Rank
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic
/-! # Explicit forcing classes in symmetric groups -/
@[expose] public section
noncomputable section
namespace HilbertPrime
open Equiv Equiv.Perm Finset MulAction
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

private theorem pair_transitive (H : Subgroup (Perm α)) (move : ∀ a b : α, ∃ g ∈ H, g a=b)
    (s : Perm α) (hs : s ∈ H) (cycle : s.IsCycle) (q : α) (fix : ∀ a, s a=a ↔ a=q) :
    IsMultiplyPretransitive H α 2 := by
  apply is_two_pretransitive_iff.mpr
  intro a b c d ab cd
  obtain ⟨u,hu,ua⟩ := move a q
  obtain ⟨v,hv,vc⟩ := move c q
  have ub : s (u b) ≠ u b := fun h => ab (u.injective (ua.trans ((fix _).mp h).symm))
  have vd : s (v d) ≠ v d := fun h => cd (v.injective (vc.trans ((fix _).mp h).symm))
  obtain ⟨k,hk⟩ := cycle.exists_pow_eq ub vd
  have fq : (s^k) q=q := pow_apply_eq_self_of_apply_eq_self ((fix q).mpr rfl) k
  refine ⟨⟨v⁻¹*s^k*u,H.mul_mem (H.mul_mem (H.inv_mem hv) (H.pow_mem hs _)) hu⟩,?_,?_⟩
  · change (v⁻¹*s^k*u) a=c
    rw [mul_apply,mul_apply,ua,fq,←vc]; exact v.symm_apply_apply c
  · change (v⁻¹*s^k*u) b=d
    rw [mul_apply,mul_apply,hk]; exact v.symm_apply_apply d

private theorem cycle_data {g : Perm α} {n : ℕ} (h : g.cycleType={n}) :
    g.IsCycle ∧ g.support.card=n :=
  ⟨card_cycleType_eq_one.mp (by simp [h]),by rw [←sum_cycleType,h,Multiset.sum_singleton]⟩

/-- Any subgroup meeting the three cycle types in Appendix A is the full
symmetric group. No assumption on how the class representatives are chosen. -/
theorem symmetric_forcing (H : Subgroup (Perm α)) (a b c : Perm α)
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (ca : a.cycleType={Fintype.card α})
    (cb : b.cycleType={Fintype.card α-1}) (cc : c.IsSwap) (hn : 3 ≤ Fintype.card α) : H=⊤ := by
  classical
  obtain ⟨ac,as⟩ := cycle_data ca
  obtain ⟨bc,bs⟩ := cycle_data cb
  have full : a.support=univ := eq_univ_of_card _ as
  have move (x y : α) : ∃ g ∈ H, g x=y := by
    have mv (w : α) : a w ≠ w := mem_support.mp (full ▸ mem_univ w)
    obtain ⟨i,hi⟩ := ac.exists_pow_eq (mv x) (mv y)
    exact ⟨_,H.pow_mem ha _,hi⟩
  have one : b.supportᶜ.card=1 := by rw [card_compl,bs]; omega
  obtain ⟨q,hq⟩ := card_eq_one.mp one
  have fixed (x : α) : b x=x ↔ x=q := by
    have := congrArg (fun T : Finset α => x ∈ T) hq
    simpa using iff_of_eq this
  exact subgroup_eq_top_of_isPreprimitive_of_isSwap_mem (isPreprimitive_of_is_two_pretransitive
    (pair_transitive H move b hb bc q fixed)) c cc hc

/-- Concrete invariable generation with three classes for all degrees n≥3. -/
theorem symmetric_rank_three (n : ℕ) : invRank (Perm (Fin (n+3))) ≤ 3 := by
  classical
  let j : Fin (n+3) := ⟨n+1,by omega⟩
  have hj : j ≠ 0 := by intro eq; have := congrArg Fin.val eq; simp [j] at this
  let l : Fin 3 → Perm (Fin (n+3)) := ![finRotate _,Fin.cycleRange j,swap 0 1]
  apply Nat.sInf_le
  refine ⟨fun i => ConjClasses.mk (l i),fun H hit => ?_⟩
  obtain ⟨a,ha,ca⟩ := hit 0
  obtain ⟨b,hb,cb⟩ := hit 1
  obtain ⟨c,hc,cc⟩ := hit 2
  have eqType {x y : Perm (Fin (n+3))} (eq : ConjClasses.mk x=ConjClasses.mk y) :=
    isConj_iff_cycleType_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp eq)
  apply symmetric_forcing H a b c ha hb hc
  · simpa [l] using eqType ca
  · simpa [l,Fin.cycleType_cycleRange hj,j] using eqType cb
  · apply isSwap_iff_cycleType.mpr
    exact (eqType cc).trans (isSwap_iff_cycleType.mp ⟨0,1,Fin.zero_ne_one,rfl⟩)
  · simp

/-- In prime degree a full cycle and a transposition force the group. -/
theorem prime_symmetric_rank (p : ℕ) (hp : p.Prime) : invRank (Perm (Fin p)) ≤ 2 := by
  classical
  let i : Fin p := ⟨0,hp.pos⟩
  let j : Fin p := ⟨1,hp.one_lt⟩
  have ne : i≠j := fun eq => Nat.zero_ne_one (congrArg Fin.val eq)
  let l : Fin 2 → Perm (Fin p) := ![finRotate p,swap i j]
  apply Nat.sInf_le
  refine ⟨fun k => ConjClasses.mk (l k),fun H hit => ?_⟩
  obtain ⟨a,ha,ca⟩ := hit 0
  obtain ⟨b,hb,cb⟩ := hit 1
  have aT := isConj_iff_cycleType_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp ca)
  have bT := isConj_iff_cycleType_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp cb)
  obtain ⟨ac,as⟩ := cycle_data (aT.trans (cycleType_finRotate_of_le hp.two_le))
  have full : a.support=univ := eq_univ_of_card _ (as.trans (Fintype.card_fin p).symm)
  have swapB : b.IsSwap := isSwap_iff_cycleType.mpr (bT.trans (isSwap_iff_cycleType.mp ⟨i,j,ne,rfl⟩))
  have gen := closure_prime_cycle_swap ((Fintype.card_fin p).symm ▸ hp) ac full swapB
  exact top_unique (gen ▸ ((Subgroup.closure_le H).mpr (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))))

/-- The prime-degree upper bound is exact in every odd prime degree. -/
theorem prime_symmetric_rank_exact (p : ℕ) (hp : p.Prime) (odd : 2<p) :
    invRank (Perm (Fin p)) = 2 := by
  let a : Fin p := ⟨0,by omega⟩
  let b : Fin p := ⟨1,by omega⟩
  let c : Fin p := ⟨2,by omega⟩
  have ab : a ≠ b := by intro h; exact (by decide : (0:ℕ)≠1) (congrArg Fin.val h)
  have bc : b ≠ c := by intro h; exact (by decide : (1:ℕ)≠2) (congrArg Fin.val h)
  have ac : a ≠ c := by intro h; exact (by decide : (0:ℕ)≠2) (congrArg Fin.val h)
  have ncomm : ¬IsMulCommutative (Perm (Fin p)) := by
    intro hm
    have h := congrArg (fun g : Perm (Fin p) => g a) (mul_comm' (swap a b) (swap b c))
    simpa [mul_apply,swap_apply_of_ne_of_ne ab ac,bc] using h
  have hi := prime_symmetric_rank p hp
  have h0 : invRank (Perm (Fin p))≠0 := by
    intro h
    letI := (rank_zero_iff _).mp h
    exact ncomm ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  have h1 : invRank (Perm (Fin p))≠1 := by
    intro h
    letI := ((rank_one_iff _).mp h).2
    exact ncomm IsCyclic.commutative
  omega

end HilbertPrime
