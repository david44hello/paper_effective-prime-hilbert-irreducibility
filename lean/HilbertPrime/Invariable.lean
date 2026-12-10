/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic
/-! # Conjugacy classes forcing full arithmetic monodromy -/
@[expose] public section
noncomputable section
namespace HilbertPrime
open Finset MulAction
universe u v
variable {G : Type u} [Group G]

/-- A list of Frobenius classes forces every subgroup realizing the list to be full. -/
def Forces {ι : Type v} (C : ι → ConjClasses G) : Prop :=
  ∀ H : Subgroup G, (∀ i, ∃ x ∈ H, ConjClasses.mk x = C i) → H = ⊤

/-- The least number of classes generating invariably. -/
def invRank (G : Type u) [Group G] : ℕ :=
  sInf {r : ℕ | ∃ C : Fin r → ConjClasses G, Forces C}

theorem forces_iff {ι : Type v} (C : ι → ConjClasses G) :
    Forces C ↔ ∀ f : ι → G, (∀ i, ConjClasses.mk (f i) = C i) →
      Subgroup.closure (Set.range f) = ⊤ := by
  constructor
  · intro h f hf
    exact h _ fun i => ⟨_,Subgroup.subset_closure ⟨i,rfl⟩,hf i⟩
  · intro h H hH
    choose f member cls using hH
    exact top_unique ((h f cls) ▸ ((Subgroup.closure_le _).mpr (Set.range_subset_iff.mpr member) :
      Subgroup.closure (Set.range f) ≤ H))

/-- Burnside's count gives at least |X|-1 fixed-point-free elements in
any transitive action of a finite group on a nonempty finite set. -/
theorem derangement_count (G : Type u) [Group G] [Fintype G] (X : Type v) [Fintype X]
    [Nonempty X] [MulAction G X] [IsPretransitive G X] :
    Fintype.card X - 1 ≤ Nat.card {g : G // ∀ x : X, g • x ≠ x} := by
  classical
  let F (g : G) := Fintype.card (fixedBy X g)
  let T := univ.filter fun g : G => F g ≠ 0
  haveI : Subsingleton (orbitRel.Quotient G X) := (pretransitive_iff_subsingleton_quotient G X).mp inferInstance
  letI : Unique (orbitRel.Quotient G X) := Classical.choice ((pretransitive_iff_unique_quotient_of_nonempty G X).mp inferInstance)
  have total : ∑ g, F g = Fintype.card G := by
    simpa only [F,Fintype.card_unique,one_mul] using sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have one : F 1 = Fintype.card X := by simp [F,fixedBy_one_eq_univ]
  have hon : 1 ∈ T := mem_filter.mpr ⟨mem_univ _,one ▸ Fintype.card_pos.ne'⟩
  have ts : ∑ g ∈ T, F g = ∑ g, F g := by exact Finset.sum_filter_ne_zero ..
  have b : (T.erase 1).card ≤ ∑ g ∈ T.erase 1, F g := by
    calc
      _ = ∑ _g ∈ T.erase 1, 1 := by simp
      _ ≤ _ := sum_le_sum fun g hg => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp (mem_of_mem_erase hg)).2
  have eq := sum_erase_add T F hon
  rw [ts,total,one] at eq
  have other : Nat.card {g : G // ∀ x : X, g • x ≠ x} = (univ.filter fun g : G => ¬ F g ≠ 0).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext g
    simp [F,Fintype.card_eq_zero_iff, isEmpty_subtype,mem_fixedBy]
  have split := card_filter_add_card_filter_not (s := (univ : Finset G)) (fun g => F g ≠ 0)
  rw [other]
  change T.card + _ = _ at split
  rw [card_erase_of_mem hon] at b
  rw [card_univ] at split
  have := card_pos.mpr ⟨1,hon⟩
  omega

theorem missing_class [Finite G] (H : Subgroup G) (proper : H ≠ ⊤) :
    ∃ C : ConjClasses G, C ≠ ConjClasses.mk 1 ∧ ∀ x ∈ H, ConjClasses.mk x ≠ C := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite (G ⧸ H)
  have count := derangement_count G (G ⧸ H)
  have card : 1 < Fintype.card (G ⧸ H) := by simpa [Subgroup.index,Nat.card_eq_fintype_card] using H.one_lt_index_of_ne_top proper
  obtain ⟨⟨g, hg⟩⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card {g : G // ∀ x : G ⧸ H, g • x ≠ x} by omega) |>.1
  have miss (x : G) (hx : x ∈ H) (eq : ConjClasses.mk x=ConjClasses.mk g) : False := by
    obtain ⟨a,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp eq)
    apply hg (QuotientGroup.mk a)
    change QuotientGroup.mk (a*x*a⁻¹*a) = (QuotientGroup.mk a : G ⧸ H)
    simpa [mul_assoc] using QuotientGroup.mk_mul_of_mem a hx
  exact ⟨_,fun h => miss 1 H.one_mem h.symm,miss⟩

theorem class_rank_bound [Finite G] :
    invRank G ≤ Nat.card (ConjClasses G) - 1 := by
  classical
  letI : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  letI := Fintype.ofFinite (ConjClasses G)
  let S := (univ : Finset (ConjClasses G)).erase (ConjClasses.mk 1)
  let e := (Fintype.equivFin S).symm
  have force : Forces (fun i => (e i).val) := by
    intro H hit
    by_contra hn
    obtain ⟨C,hC,omitC⟩ := missing_class H hn
    let j : S := ⟨C,mem_erase.mpr ⟨hC,mem_univ _⟩⟩
    obtain ⟨i,hi⟩ := e.surjective j
    obtain ⟨x,hx,eq⟩ := hit i
    exact omitC x hx (eq.trans (congrArg Subtype.val hi))
  have b : invRank G ≤ Fintype.card S := Nat.sInf_le ⟨_,force⟩
  simpa [S,Nat.card_eq_fintype_card] using b

end HilbertPrime
