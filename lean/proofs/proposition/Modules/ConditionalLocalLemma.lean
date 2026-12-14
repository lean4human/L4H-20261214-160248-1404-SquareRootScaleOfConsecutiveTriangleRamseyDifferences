import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

/-- Successive conditional bounds give a lower estimate for the probability of
avoiding all events in a second collection. -/
theorem avoid_union_lower {I : Type*} [DecidableEq I]
    (G : Finset I → ℝ) (E : I → Finset I → ℝ) (x : ℝ)
    (hx : x < 1)
    (add_event : ∀ i U, i ∉ U → G (insert i U) = G U - E i U)
    (S : Finset I)
    (small : ∀ U, U ⊂ S → ∀ i ∉ U, E i U ≤ x * G U)
    (U T : Finset I) (disjoint : Disjoint U T) (inside : U ∪ T ⊆ S) :
    (1 - x) ^ T.card * G U ≤ G (U ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have insideT : U ∪ T ⊆ S := calc
      _ ⊆ U ∪ insert i T := by
        intro j hj
        rcases mem_union.1 hj with hj | hj
        · exact mem_union_left _ hj
        · exact mem_union_right _ (mem_insert_of_mem hj)
      _ ⊆ S := inside
    have hnotU : i ∉ U := by
      intro h
      exact (Finset.disjoint_left.1 disjoint h (mem_insert_self i T))
    have hnot : i ∉ U ∪ T := by simp [hnotU, hi]
    have insidei : i ∈ S := inside (mem_union_right _ (mem_insert_self _ _))
    have proper : U ∪ T ⊂ S := Finset.ssubset_iff_subset_ne.2
      ⟨insideT, fun heq => hnot (heq ▸ insidei)⟩
    have disjointT : Disjoint U T := disjoint.mono_right (subset_insert _ _)
    rw [union_insert, add_event i (U ∪ T) hnot, card_insert_of_notMem hi, pow_succ']
    calc
      _ = (1 - x) * ((1 - x) ^ T.card * G U) := by ring
      _ ≤ (1 - x) * G (U ∪ T) :=
        mul_le_mul_of_nonneg_left (ih disjointT insideT) (sub_nonneg.mpr hx.le)
      _ ≤ _ := by linarith only [small _ proper i hnot]

/-- A finite local-lemma inequality that retains the conditional bound, in
terms of the probability of avoiding a collection and of observing one event
while avoiding that collection. -/
theorem finite_local_lemma_conditional {I : Type*} [DecidableEq I] [Fintype I]
    (G : Finset I → ℝ) (E : I → Finset I → ℝ)
    (neighbor : I → I → Prop) [DecidableRel neighbor]
    (x : ℝ) (d : ℕ) (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (zero_set : G ∅ = 1) (good_nonneg : ∀ U, 0 ≤ G U)
    (add_event : ∀ i U, i ∉ U → G (insert i U) = G U - E i U)
    (event_antitone : ∀ i U V, U ⊆ V → E i V ≤ E i U)
    (independent : ∀ i U, (∀ j ∈ U, ¬neighbor i j) → i ∉ U →
      E i U = E i ∅ * G U)
    (degree : ∀ i, (Finset.univ.filter (neighbor i)).card ≤ d)
    (single : ∀ i, E i ∅ ≤ x * (1 - x) ^ d)
    (S : Finset I) :
    0 < G S ∧ ∀ i ∉ S, E i S ≤ x * G S := by
  have hpow : 0 < 1 - x := sub_pos.mpr hx₁
  have hmain : ∀ m : ℕ, ∀ S : Finset I, S.card = m →
      0 < G S ∧ ∀ i ∉ S, E i S ≤ x * G S := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hs
      have small (U : Finset I) (hU : U ⊂ S) :
          0 < G U ∧ ∀ i ∉ U, E i U ≤ x * G U :=
        ih U.card (by rw [← hs]; exact card_lt_card hU) U rfl
      constructor
      · by_cases hempty : S = ∅
        · rw [hempty, zero_set]
          exact zero_lt_one
        · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hempty
          have hproper : S.erase i ⊂ S := erase_ssubset hi
          have hnot : i ∉ S.erase i := notMem_erase i S
          have hrec := small (S.erase i) hproper
          rw [← insert_erase hi, add_event i (S.erase i) hnot]
          have hpos : 0 < (1 - x) * G (S.erase i) := mul_pos hpow hrec.1
          linarith only [hrec.2 i hnot, hpos]
      · intro i hi
        let T := S.filter (neighbor i)
        let U := S.filter (fun j => ¬neighbor i j)
        have hS : U ∪ T = S := by
          ext j
          by_cases h : neighbor i j <;> simp [U, T, h]
        have hu : U ⊆ S := filter_subset _ _
        have hiU : i ∉ U := fun h => hi (hu h)
        have hdis : Disjoint U T := by
          refine Finset.disjoint_left.2 ?_
          intro j hjU hjT
          exact (mem_filter.1 hjU).2 (mem_filter.1 hjT).2
        have hT : T.card ≤ d := (card_le_card (by
          intro j hj
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩)).trans (degree i)
        have hlower := avoid_union_lower G E x hx₁ add_event S
          (fun V hV => (small V hV).2) U T hdis hS.le
        rw [hS] at hlower
        have hmono : (1 - x) ^ d ≤ (1 - x) ^ T.card :=
          pow_le_pow_of_le_one hpow.le (by linarith) hT
        calc
          E i S ≤ E i U := event_antitone i U S hu
          _ = E i ∅ * G U := independent i U (fun j hj => (mem_filter.1 hj).2) hiU
          _ ≤ (x * (1 - x) ^ d) * G U :=
            mul_le_mul_of_nonneg_right (single i) (good_nonneg U)
          _ ≤ (x * (1 - x) ^ T.card) * G U :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hx₀) (good_nonneg U)
          _ = x * ((1 - x) ^ T.card * G U) := by ring
          _ ≤ x * G S := mul_le_mul_of_nonneg_left hlower hx₀
  exact hmain S.card S rfl
