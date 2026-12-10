/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import HilbertPrime.Invariable
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Data.Nat.Factors
import Mathlib.Tactic
/-! # Lifting invariable generation across a solvable chief factor -/
@[expose] public section
noncomputable section
namespace HilbertPrime
open Subgroup
universe u
variable {G : Type u} [Group G] [Finite G]

theorem rank_attained (G : Type u) [Group G] [Finite G] :
    ∃ C : Fin (invRank G) → ConjClasses G, Forces C := by
  classical
  letI : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  letI := Fintype.ofFinite (ConjClasses G)
  apply Nat.sInf_mem (s := {r : ℕ | ∃ C : Fin r → ConjClasses G, Forces C})
  use Fintype.card (ConjClasses G), (Fintype.equivFin (ConjClasses G)).symm
  intro H hit
  by_contra hh
  obtain ⟨c,_,hc⟩ := missing_class H hh
  obtain ⟨x,hx,eq⟩ := hit (Fintype.equivFin _ c)
  exact hc x hx (by simpa using eq)

theorem rank_zero_iff (G : Type u) [Group G] [Finite G] : invRank G=0 ↔ Subsingleton G := by
  constructor
  · intro h
    obtain ⟨C,force⟩ := rank_attained G
    have htop := force ⊥ (fun i => by have := i.isLt; omega)
    exact (subsingleton_iff_forall_eq 1).mpr fun g => (show g ∈ (⊥ : Subgroup G) from htop ▸ mem_top g)
  · intro h
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {r : ℕ | ∃ C : Fin r → ConjClasses G, Forces C})
      ⟨fun i => i.elim0, fun _ _ => Subsingleton.elim _ _⟩)

theorem rank_one_iff (G : Type u) [Group G] [Finite G] : invRank G=1 ↔ Nontrivial G ∧ IsCyclic G := by
  constructor
  · intro h
    have nt : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun hs => by have := (rank_zero_iff G).mpr hs; omega
    have existsC := rank_attained G
    rw [h] at existsC
    obtain ⟨C,force⟩ := existsC
    obtain ⟨x,hx⟩ := (C 0).exists_rep
    refine ⟨nt,isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,force _ ?_⟩⟩
    intro i
    have : i=0 := Subsingleton.elim _ _
    exact ⟨x,mem_zpowers x,this ▸ hx⟩
  · rintro ⟨nt,cyc⟩
    obtain ⟨x,hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
    have h : invRank G ≤ 1 := by
      apply Nat.sInf_le
      refine ⟨fun _ => ConjClasses.mk x,fun H hit => ?_⟩
      obtain ⟨y,hy,cl⟩ := hit 0
      have eq : y=x := by
        obtain ⟨a,ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp cl)
        letI : IsMulCommutative G := IsCyclic.commutative
        have comm := mul_comm' a y
        simpa [comm, mul_assoc] using ha
      exact top_unique (hx ▸ (zpowers_le.mpr (eq ▸ hy)))
    have nz := (rank_zero_iff G).not.mpr (not_subsingleton_iff_nontrivial.mpr nt)
    omega

/-- One more conjugacy class suffices across a minimal nontrivial abelian
normal kernel, including nonsplit extensions. -/
theorem chief_lift (N : Subgroup G) [N.Normal] (nontriv : N ≠ ⊥)
    (minimal : ∀ K : Subgroup G, K.Normal → K ≤ N → K ≠ ⊥ → N ≤ K)
    (abelian : ∀ x ∈ N, ∀ y ∈ N, x*y=y*x) : invRank G ≤ invRank (G ⧸ N) + 1 := by
  classical
  obtain ⟨⟨x,hx⟩,hnx⟩ := N.ne_bot_iff_exists_ne_one.mp nontriv
  have hx1 : x≠1 := fun hh => hnx (Subtype.ext hh)
  let q := QuotientGroup.mk' N
  obtain ⟨C,force⟩ := rank_attained (G ⧸ N)
  choose lift lifts using fun i => ConjClasses.map_surjective (QuotientGroup.mk'_surjective N) (C i)
  apply Nat.sInf_le
  refine ⟨Fin.cons (ConjClasses.mk x) lift,fun H hit => ?_⟩
  have surj : H.map q=⊤ := by
    apply force
    intro i
    obtain ⟨y,hy,eq⟩ := hit i.succ
    refine ⟨q y,⟨y,hy,rfl⟩,?_⟩
    exact (congrArg (ConjClasses.map q) (show ConjClasses.mk y=lift i by simpa using eq)).trans (lifts i)
  have full : H ⊔ N = ⊤ := by
    have e := congrArg (Subgroup.comap q) surj
    simpa [q,Subgroup.comap_map_eq] using e
  let J := H ⊓ N
  have hj : J ≠ ⊥ := by
    obtain ⟨y,hy,eq⟩ := hit 0
    have conj := ConjClasses.mk_eq_mk_iff_isConj.mp (show ConjClasses.mk y=ConjClasses.mk x by simpa using eq)
    obtain ⟨a,ha⟩ := isConj_iff.mp conj.symm
    refine J.ne_bot_iff_exists_ne_one.mpr ⟨⟨y,hy,ha ▸ (inferInstance : N.Normal).conj_mem x hx a⟩,?_⟩
    intro h
    have hy1 : y=1 := congrArg Subtype.val h
    exact hx1 (isConj_one_right.mp (hy1 ▸ conj))
  have hn : J.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [←full]
    apply sup_le
    · apply le_normalizer_iff.mpr
      intro h hh j hj
      exact ⟨H.mul_mem (H.mul_mem hh hj.1) (H.inv_mem hh),(inferInstance : N.Normal).conj_mem j hj.2 h⟩
    · apply le_normalizer_iff.mpr
      intro n hn j hj
      simpa [abelian n hn j hj.2, mul_assoc] using hj
  have incl := minimal J hn inf_le_right hj
  exact top_unique (full ▸ (sup_le le_rfl (incl.trans inf_le_left)))

/-- The solvable-group bound of Proposition 3.2(2), with prime factors of the
group order counted with multiplicity. -/
theorem solvable_rank (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] :
    invRank G ≤ (Nat.card G).primeFactorsList.length := by
  classical
  suffices ∀ n (L : Type u) [Group L] [Finite L] [Group.IsSolvable L], Nat.card L=n →
      invRank L ≤ n.primeFactorsList.length by exact this _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L _ _ _ card
    cases subsingleton_or_nontrivial L with
    | inl hs => rw [(rank_zero_iff L).mpr hs]; exact Nat.zero_le _
    | inr ht =>
      obtain ⟨N,mn⟩ := exists_minimalFor_of_wellFoundedLT
        (fun N : Subgroup L => N.Normal ∧ N≠⊥) (fun N => Nat.card N)
        ⟨⊤,inferInstance,top_ne_bot⟩
      letI : N.Normal := mn.1.1
      have minimal (J : Subgroup L) (jn : J.Normal) (le : J ≤ N) (ne : J ≠ ⊥) : N ≤ J := by
        by_contra bad
        exact (minimalFor_iff_forall_lt.mp mn).2 (Subgroup.card_lt_of_lt (lt_of_le_not_ge le bad)) ⟨jn,ne⟩
      have lt := Group.IsSolvable.commutator_lt_of_ne_bot mn.1.2
      have ab : ⁅N,N⁆ = ⊥ := by
        by_contra bad
        exact lt.not_ge (minimal _ inferInstance lt.le bad)
      have ab' (x) (hx : x ∈ N) (y) (hy : y ∈ N) : x*y=y*x :=
        ((Subgroup.commutator_eq_bot_iff_le_centralizer.mp ab) hx y hy).symm
      have nc := N.one_lt_card_iff_ne_bot.mpr mn.1.2
      have qpos : 0 < Nat.card (L ⧸ N) := Nat.card_pos
      have mul : Nat.card N * Nat.card (L ⧸ N) = n := N.card_mul_index.trans card
      have less : Nat.card (L ⧸ N) < n := by nlinarith
      have inductionBound := ih _ less (L ⧸ N) rfl
      have f := (Nat.perm_primeFactorsList_mul (show Nat.card N≠0 by omega) qpos.ne').length_eq
      rw [mul,List.length_append] at f
      have pos : (Nat.card N).primeFactorsList ≠ [] := fun hh => by
        have := (Nat.primeFactorsList_eq_nil _).mp hh; omega
      have cc := chief_lift N mn.1.2 minimal ab'
      have := List.length_pos_iff.mpr pos
      omega

end HilbertPrime
