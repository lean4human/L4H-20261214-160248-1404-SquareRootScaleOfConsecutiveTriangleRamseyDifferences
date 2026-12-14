import DyadicProbability
import Mathlib.Combinatorics.SimpleGraph.Clique

open Finset SimpleGraph

def graphFromEdgeBits {V : Type*} [DecidableEq V] (ω : edgeSlot V → Bool) : SimpleGraph V where
  Adj u v := ∃ e : edgeSlot V, e.val = {u, v} ∧ ω e = true
  symm := by
    constructor
    intro a b
    rintro ⟨e, he, hb⟩
    exact ⟨e, he.trans (Finset.pair_comm _ _), hb⟩
  loopless := by
    constructor
    rintro a ⟨e, he, _⟩
    have hc := e.property
    rw [he] at hc
    simp at hc

theorem graphFromBits_avoids {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {ω : edgeSlot V → Bool}
    (freeT : ∀ T : triangleSlot V, ¬fixedEdges T.val true ω)
    (freeS : ∀ S : fixedSubset V k, ¬fixedEdges S.val false ω) :
    (graphFromEdgeBits ω).CliqueFree 3 ∧ (graphFromEdgeBits ω)ᶜ.CliqueFree k := by
  constructor
  · intro T hT
    apply freeT ⟨T, hT.card_eq⟩
    intro e he
    obtain ⟨u, v, huv, heq⟩ := card_eq_two.1 e.property
    have hs := edgeSupport_mem.1 he
    have ha := hT.isClique
      (show u ∈ (T : Set V) from hs (by simp [heq]))
      (show v ∈ (T : Set V) from hs (by simp [heq])) huv
    obtain ⟨f, hf, hw⟩ := ha
    have equ : f = e := Subtype.ext (hf.trans heq.symm)
    rwa [equ] at hw
  · intro S hS
    apply freeS ⟨S, hS.card_eq⟩
    intro e he
    obtain ⟨u, v, huv, heq⟩ := card_eq_two.1 e.property
    have hs := edgeSupport_mem.1 he
    have ha := hS.isClique
      (show u ∈ (S : Set V) from hs (by simp [heq]))
      (show v ∈ (S : Set V) from hs (by simp [heq])) huv
    have hna := ((graphFromEdgeBits ω).compl_adj u v).1 ha
    cases hb : ω e with
    | false => rfl
    | true => exact False.elim (hna.2 ⟨e, heq, hb⟩)

theorem triangleFree_has_large_independent {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) (k : ℕ) :
    ∀ S : Finset V, k ^ 2 ≤ S.card → ∃ I ⊆ S, Gᶜ.IsNClique k I := by
  classical
  induction k with
  | zero =>
    intro S _
    exact ⟨∅, empty_subset _, by simp⟩
  | succ k ih =>
    intro S hs
    obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le (Nat.pow_pos (by omega)) hs)
    let N := S.filter (fun w => G.Adj v w)
    by_cases hn : k + 1 ≤ N.card
    · obtain ⟨I, hI, hc⟩ := exists_subset_card_eq hn
      refine ⟨I, hI.trans (filter_subset _ _), ⟨?_, hc⟩⟩
      have hfS : G.CliqueFreeOn (S : Set V) 3 := hG.cliqueFreeOn
      have hfN : G.CliqueFreeOn ((S : Set V) ∩ G.neighborSet v) 2 :=
        SimpleGraph.CliqueFreeOn.of_succ G hfS hv
      have hfree := (SimpleGraph.cliqueFreeOn_two G).1 hfN
      intro a ha b hb hab
      have toPair (j) (hj : j ∈ I) : j ∈ (S : Set V) ∩ G.neighborSet v :=
        ⟨(mem_filter.1 (hI hj)).1, (mem_filter.1 (hI hj)).2⟩
      exact (G.compl_adj a b).2 ⟨hab, hfree (toPair a ha) (toPair b hb) hab⟩
    · let D := S \ insert v N
      have hN : N ⊆ S := filter_subset _ _
      have hdel : insert v N ⊆ S := insert_subset hv hN
      have hcardD : k ^ 2 ≤ D.card := by
        have hd : D.card + (insert v N).card = S.card := card_sdiff_add_card_eq_card hdel
        have hh : (insert v N).card ≤ k + 1 :=
          (card_insert_le _ _).trans (by omega)
        nlinarith
      obtain ⟨I, hi, hc⟩ := ih D hcardD
      refine ⟨insert v I, insert_subset hv (hi.trans sdiff_subset), hc.insert ?_⟩
      intro w hw
      have hmem := mem_sdiff.1 (hi hw)
      have hneq : v ≠ w := fun he => hmem.2 (by simp [← he])
      have hnadj : ¬G.Adj v w := fun h => hmem.2 (mem_insert_of_mem (mem_filter.2 ⟨hmem.1, h⟩))
      exact (G.compl_adj v w).2 ⟨hneq, hnadj⟩

def ramseyForces (k n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.completeGraph (Fin 3)).IsContained G ∨
      (SimpleGraph.completeGraph (Fin k)).IsContained Gᶜ

theorem ramseyForces_sq (k : ℕ) : ramseyForces k (k ^ 2) := by
  intro G
  by_cases hG : G.CliqueFree 3
  · right
    apply (not_cliqueFree_iff_top_isContained _).1
    obtain ⟨I, _, hI⟩ := triangleFree_has_large_independent hG k univ (by simp)
    exact hI.not_cliqueFree
  · exact Or.inl ((not_cliqueFree_iff_top_isContained _).1 hG)

theorem ramseyLower_of_avoiding {k n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) (hGC : Gᶜ.CliqueFree k) :
    n < sInf {m : ℕ | ramseyForces k m} := by
  by_contra! le
  have hforce := Nat.sInf_mem (s := {m : ℕ | ramseyForces k m}) ⟨k ^ 2, ramseyForces_sq k⟩
  let e := Fin.castLEEmb le
  have hrestrict : (G.comap e)ᶜ = Gᶜ.comap e := by
    ext a b
    simp [SimpleGraph.compl_adj, SimpleGraph.comap, e.injective.ne_iff]
  rcases hforce (G.comap e) with h | h
  · exact hG _ (isNClique_map_copy_top (h.trans (Embedding.comap e G).isContained).some)
  · rw [hrestrict] at h
    exact ((hGC.comap (Embedding.comap e Gᶜ).isContained).free_top_fin) h

theorem dyadic_ramsey_lower (s : ℕ) (hs : 12 ≤ s) :
    (2 ^ s) ^ 6 < sInf {m : ℕ | ramseyForces ((2 ^ s) ^ 4) m} := by
  obtain ⟨ω, ht, hi⟩ := dyadic_edge_assignment s hs
  have h := graphFromBits_avoids ht hi
  exact ramseyLower_of_avoiding _ h.1 h.2
