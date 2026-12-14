import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

open Finset

abbrev fixedSubset (V : Type*) (k : ℕ) := {s : Finset V // s.card = k}

abbrev edgeSlot (V : Type*) := fixedSubset V 2
abbrev triangleSlot (V : Type*) := fixedSubset V 3

def edgeSupport {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset (edgeSlot V) :=
  Finset.univ.filter (fun e => e.val ⊆ S)

theorem edgeSupport_mem {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    {e : edgeSlot V} : e ∈ edgeSupport S ↔ e.val ⊆ S := by
  simp [edgeSupport]

theorem edgeSupport_card {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (edgeSupport S).card = S.card.choose 2 := by
  let e : edgeSlot V ↪ Finset V := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (edgeSupport S).map e = S.powersetCard 2 := by
    ext F
    simp only [mem_map, edgeSupport_mem, mem_powersetCard]
    constructor
    · rintro ⟨f, hF, rfl⟩
      exact ⟨hF, f.property⟩
    · rintro ⟨hs, hc⟩
      exact ⟨⟨F, hc⟩, hs, rfl⟩
  rw [← card_powersetCard, ← he, card_map]

def trianglesUsing {V : Type*} [Fintype V] [DecidableEq V] (e : edgeSlot V) :
    Finset (triangleSlot V) :=
  Finset.univ.filter (fun T => e.val ⊆ T.val)

theorem trianglesUsing_card_le {V : Type*} [Fintype V] [DecidableEq V] (e : edgeSlot V) :
    (trianglesUsing e).card ≤ Fintype.card V := by
  let f : triangleSlot V ↪ Finset V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (trianglesUsing e).map f ⊆ (Finset.univ : Finset V).image (fun v => insert v e.val) := by
    intro T hT
    obtain ⟨Q, hQ, rfl⟩ := mem_map.1 hT
    have hs : e.val ⊆ Q.val := (mem_filter.1 hQ).2
    have hc : (Q.val \ e.val).card = 1 := by
      rw [card_sdiff_of_subset hs, Q.property, e.property]
    obtain ⟨v, hv⟩ := card_eq_one.1 hc
    apply mem_image.2
    refine ⟨v, mem_univ _, ?_⟩
    change insert v e.val = Q.val
    rw [← singleton_union, ← hv, sdiff_union_of_subset hs]
  exact (by
    rw [← card_map (f := f)]
    exact (card_le_card hsub).trans (card_image_le.trans_eq card_univ))

theorem trianglesTouching_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    (Finset.univ.filter (fun T : triangleSlot V =>
      ∃ e ∈ edgeSupport S, e.val ⊆ T.val)).card ≤ (S.card.choose 2) * Fintype.card V := by
  have he : (Finset.univ.filter (fun T : triangleSlot V =>
      ∃ e ∈ edgeSupport S, e.val ⊆ T.val)) =
      (edgeSupport S).biUnion trianglesUsing := by
    ext T
    simp [trianglesUsing]
  rw [he, ← edgeSupport_card S]
  calc
    _ ≤ ∑ e ∈ edgeSupport S, (trianglesUsing e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ edgeSupport S, Fintype.card V :=
      sum_le_sum (fun e _ => trianglesUsing_card_le e)
    _ = _ := by simp


theorem fixedSubset_card (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (fixedSubset V k) = (Fintype.card V).choose k := by
  let e : fixedSubset V k ≃ ↥((Finset.univ : Finset V).powersetCard k) :=
    { toFun := fun S => ⟨S.val, mem_powersetCard.2 ⟨subset_univ _, S.property⟩⟩
      invFun := fun S => ⟨S.val, (mem_powersetCard.1 S.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ]
