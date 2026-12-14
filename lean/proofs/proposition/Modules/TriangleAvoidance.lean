import BernoulliEdges
import ConditionalLocalLemma
import EdgeSupports
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators

section

variable {V : Type*} [Fintype V] [DecidableEq V]

def fixedEdges (S : Finset V) (bit : Bool) (ω : edgeSlot V → Bool) : Prop :=
  ∀ e ∈ edgeSupport S, ω e = bit

def avoidsTriangles (U : Finset (triangleSlot V)) (ω : edgeSlot V → Bool) : Prop :=
  ∀ Q ∈ U, ¬fixedEdges Q.val true ω

def trianglesTouch (S : Finset V) (T : triangleSlot V) : Prop :=
  ∃ e ∈ edgeSupport S, e.val ⊆ T.val

instance (S : Finset V) : DecidablePred (trianglesTouch S) :=
  fun _ => inferInstanceAs (Decidable (∃ e ∈ edgeSupport S, e.val ⊆ _))

theorem fixedEdges_probability (p : ℝ) (S : Finset V) (b : Bool) :
    edgeEventMass p (fixedEdges S b) = bitWeight p b ^ S.card.choose 2 := by
  change edgeEventMass p (fun ω : edgeSlot V → Bool => ∀ e, e ∈ edgeSupport S → ω e = b) = _
  rw [edgeEventMass_fixed]
  rw [Fintype.card_coe, edgeSupport_card]

theorem avoidsTriangles_independent {p : ℝ} (S : Finset V) (b : Bool) (U : Finset (triangleSlot V))
    (hU : ∀ T ∈ U, ¬trianglesTouch S T) :
    edgeEventMass p (fun ω => fixedEdges S b ω ∧ avoidsTriangles U ω) =
      edgeEventMass p (fixedEdges S b) * edgeEventMass p (avoidsTriangles U) := by
  refine edgeEventMass_independent p (fun e => e ∈ edgeSupport S) ?_ ?_
  · intro w z h
    exact ⟨fun hw e he => (h e he).symm.trans (hw e he),
      fun hz e he => (h e he).trans (hz e he)⟩
  · intro w z h
    have hfixed (T : triangleSlot V) (ht : T ∈ U) :
        fixedEdges T.val true w ↔ fixedEdges T.val true z := by
      have hnot (e : edgeSlot V) (he : e ∈ edgeSupport T.val) : e ∉ edgeSupport S :=
        fun hs => hU T ht ⟨e, hs, edgeSupport_mem.1 he⟩
      exact ⟨fun hw e he => (h e (hnot e he)).symm.trans (hw e he),
        fun hz e he => (h e (hnot e he)).trans (hz e he)⟩
    exact ⟨fun hw T hT hz => hw T hT ((hfixed T hT).2 hz),
      fun hz T hT hw => hz T hT ((hfixed T hT).1 hw)⟩

theorem exists_triangle_free_edge_assignment (k : ℕ) (p x q : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) (hx1 : x < 1) (hq : 0 ≤ q)
    (triangleBound : p ^ 3 ≤ x * (1 - x) ^ (3 * Fintype.card V))
    (edgeBound : 1 - p ≤ q * (1 - x) ^ Fintype.card V)
    (unionBound : (Fintype.card (fixedSubset V k) : ℝ) * q ^ k.choose 2 < 1) :
    ∃ ω : edgeSlot V → Bool,
      (∀ T : triangleSlot V, ¬ fixedEdges T.val true ω) ∧
      (∀ S : fixedSubset V k, ¬ fixedEdges S.val false ω) := by
  classical
  let G (U : Finset (triangleSlot V)) := edgeEventMass p (avoidsTriangles U)
  let E (T : triangleSlot V) (U : Finset (triangleSlot V)) :=
    edgeEventMass p (fun ω => fixedEdges T.val true ω ∧ avoidsTriangles U ω)
  have Gzero : G ∅ = 1 := calc
    _ = edgeEventMass (E := edgeSlot V) p (fun _ => True) :=
      edgeEventMass_congr _ (by intro ω; simp [avoidsTriangles])
    _ = 1 := edgeEventMass_univ _
  have Gnonneg (U) : 0 ≤ G U := calc
    _ = edgeEventMass (E := edgeSlot V) p (fun _ => False) := (edgeEventMass_empty p).symm
    _ ≤ _ := edgeEventMass_mono hp hp1 (fun _ h => False.elim h)
  have Ginsert (T U) (_ : T ∉ U) : G (insert T U) = G U - E T U := by
    unfold G E
    rw [← edgeEventMass_sub]
    exact edgeEventMass_congr _ (by intro w; simp [avoidsTriangles])
  have Ezero (T : triangleSlot V) : E T ∅ = p ^ 3 := by
    simp [E, avoidsTriangles, fixedEdges_probability, T.property, bitWeight]
  have Eanti (T U W) (hUW : U ⊆ W) : E T W ≤ E T U :=
    edgeEventMass_mono hp hp1 (fun _ h => ⟨h.1, fun a ha => h.2 a (hUW ha)⟩)
  have cond (U : Finset (triangleSlot V)) : 0 < G U ∧ ∀ i ∉ U, E i U ≤ x * G U := by
    apply finite_local_lemma_conditional G E (fun T => trianglesTouch T.val)
      x (3 * Fintype.card V) hx hx1 Gzero Gnonneg Ginsert Eanti
    · intro i S hind _
      rw [Ezero]
      unfold E G
      rw [avoidsTriangles_independent i.val true S hind, fixedEdges_probability]
      simp [i.property, bitWeight]
    · intro i
      have hcard := trianglesTouching_card_le (V := V) i.val
      rw [i.property] at hcard
      exact hcard
    · intro i
      rwa [Ezero]
  let allT := (Finset.univ : Finset (triangleSlot V))
  have hG : 0 < G allT := (cond allT).1
  have badBound (S : fixedSubset V k) :
      edgeEventMass p (fun ω => fixedEdges S.val false ω ∧ avoidsTriangles allT ω) ≤
        q ^ k.choose 2 * G allT := by
    let T := allT.filter (trianglesTouch S.val)
    let U := allT.filter (fun T => ¬trianglesTouch S.val T)
    have hS : U ∪ T = allT := by
      ext j
      by_cases h : trianglesTouch S.val j <;> simp [U, T, h]
    have hd : Disjoint U T := by
      refine Finset.disjoint_left.2 ?_
      intro Q hQ hQT
      exact (mem_filter.1 hQ).2 (mem_filter.1 hQT).2
    have ht : T.card ≤ k.choose 2 * Fintype.card V := by
      have hcard := trianglesTouching_card_le S.val
      rw [S.property] at hcard
      exact hcard
    have havoid := avoid_union_lower G E x hx1 Ginsert allT
      (fun W _ => (cond W).2) U T hd hS.le
    rw [hS] at havoid
    have hpow : (1 - x) ^ (Fintype.card V * k.choose 2) ≤ (1 - x) ^ T.card :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (by simpa [Nat.mul_comm] using ht)
    have hmass : (1 - p) ^ k.choose 2 * G U =
        edgeEventMass p (fun ω => fixedEdges S.val false ω ∧ avoidsTriangles U ω) := by
      have hUt (Q : triangleSlot V) (hQ : Q ∈ U) : ¬trianglesTouch S.val Q :=
        (mem_filter.1 hQ).2
      rw [avoidsTriangles_independent S.val false U hUt, fixedEdges_probability]
      simp [G, S.property, bitWeight]
    calc
      _ ≤ edgeEventMass p (fun ω => fixedEdges S.val false ω ∧ avoidsTriangles U ω) :=
        edgeEventMass_mono hp hp1 (fun _ h => ⟨h.1, fun j hj => h.2 j (filter_subset _ _ hj)⟩)
      _ = (1 - p) ^ k.choose 2 * G U := hmass.symm
      _ ≤ (q * (1 - x) ^ Fintype.card V) ^ k.choose 2 * G U :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) edgeBound _) (Gnonneg U)
      _ = q ^ k.choose 2 * ((1 - x) ^ (Fintype.card V * k.choose 2) * G U) := by
        rw [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ q ^ k.choose 2 * G allT :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpow (Gnonneg U)).trans havoid)
          (pow_nonneg hq _)
  have hUnion : edgeEventMass p (fun ω => ∃ S : fixedSubset V k,
      fixedEdges S.val false ω ∧ avoidsTriangles allT ω) < G allT := by
    have hsum := edgeEventMass_union_le hp hp1 (Finset.univ : Finset (fixedSubset V k))
      (fun S ω => fixedEdges S.val false ω ∧ avoidsTriangles allT ω)
    simp only [mem_univ, true_and] at hsum
    calc
      _ ≤ _ := hsum
      _ ≤ ∑ _S : fixedSubset V k, q ^ k.choose 2 * G allT :=
        Finset.sum_le_sum (fun S _ => badBound S)
      _ = ((Fintype.card (fixedSubset V k) : ℝ) * q ^ k.choose 2) * G allT := by
        simp [nsmul_eq_mul, mul_assoc]
      _ < _ := by simpa using mul_lt_mul_of_pos_right unionBound hG
  by_contra! h
  have hex : edgeEventMass p (fun ω => ∃ S : fixedSubset V k,
      fixedEdges S.val false ω ∧ avoidsTriangles allT ω) = G allT := by
    apply edgeEventMass_congr
    intro ω
    refine ⟨fun ⟨_, _, hw⟩ => hw, fun hw => ?_⟩
    have claim := (h ω (by simpa [avoidsTriangles, allT] using hw))
    exact ⟨claim.choose, claim.choose_spec, hw⟩
  exact (ne_of_lt hUnion) hex

end
