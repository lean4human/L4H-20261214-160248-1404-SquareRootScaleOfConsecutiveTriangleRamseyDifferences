import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

noncomputable def bitWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

noncomputable def bernoulliWeight {E : Type*} [Fintype E] (p : ℝ) (ω : E → Bool) : ℝ :=
  ∏ e, bitWeight p (ω e)

noncomputable def edgeEventMass {E : Type*} [Fintype E] (p : ℝ) (A : (E → Bool) → Prop) :
    ℝ := by
  classical
  exact ∑ ω, if A ω then bernoulliWeight p ω else 0

theorem bernoulliWeight_nonneg {E : Type*} [Fintype E] {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (ω : E → Bool) : 0 ≤ bernoulliWeight p ω := by
  apply Finset.prod_nonneg
  intro e _
  cases ω e <;> simp [bitWeight, hp, sub_nonneg.2 h1]

theorem bernoulliWeight_sum {E : Type*} [Fintype E] (p : ℝ) :
    (by classical exact (∑ ω : E → Bool, bernoulliWeight p ω) : ℝ) = 1 := by
  classical
  unfold bernoulliWeight
  rw [← Fintype.prod_sum (fun (_ : E) b => bitWeight p b)]
  simp [bitWeight]

theorem edgeEventMass_univ {E : Type*} [Fintype E] (p : ℝ) :
    edgeEventMass (E := E) p (fun _ => True) = 1 := by
  simpa [edgeEventMass] using bernoulliWeight_sum (E := E) p

theorem edgeEventMass_point {E : Type*} [Fintype E] (p : ℝ) (w : E → Bool) :
    edgeEventMass p (fun ω => ω = w) = bernoulliWeight p w := by
  classical
  unfold edgeEventMass
  rw [Finset.sum_eq_single w]
  · simp
  · intro ω _ h
    simp [h]
  · simp

theorem edgeEventMass_prod {E : Type*} [Fintype E] (p : ℝ) (S : E → Prop)
    [DecidablePred S] (A : ({e // S e} → Bool) → Prop) (B : ({e // ¬ S e} → Bool) → Prop) :
    edgeEventMass p (fun ω : E → Bool =>
      A (fun e => ω e.val) ∧ B (fun e => ω e.val)) = edgeEventMass p A * edgeEventMass p B := by
  classical
  let equiv := Equiv.piEquivPiSubtypeProd S (fun _ => Bool)
  let left : ({e // S e} → Bool) → ℝ :=
    fun x => @ite ℝ (A x) (Classical.propDecidable _) (bernoulliWeight p x) 0
  let right : ({e // ¬ S e} → Bool) → ℝ :=
    fun y => @ite ℝ (B y) (Classical.propDecidable _) (bernoulliWeight p y) 0
  calc
    _ = ∑ w : ({e // S e} → Bool) × ({e // ¬S e} → Bool), left w.1 * right w.2 := by
      unfold edgeEventMass
      refine Fintype.sum_equiv equiv _ _ ?_
      intro w
      by_cases ha : A (fun e => w e.val) <;> by_cases hb : B (fun e => w e.val) <;>
        simp [equiv, Equiv.piEquivPiSubtypeProd, left, right, ha, hb]
      unfold bernoulliWeight
      exact (Fintype.prod_subtype_mul_prod_subtype S (fun e => bitWeight p (w e))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      apply congrArg₂ (· * ·)
      · unfold edgeEventMass
        exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
      · unfold edgeEventMass
        exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)


def dependsOnEdges {E : Type*} (S : E → Prop) (A : (E → Bool) → Prop) : Prop :=
  ∀ u v, (∀ e, S e → u e = v e) → (A u ↔ A v)

theorem edgeEventMass_congr {E : Type*} [Fintype E] (p : ℝ)
    {A B : (E → Bool) → Prop} (h : ∀ ω, A ω ↔ B ω) :
    edgeEventMass p A = edgeEventMass p B := by
  classical
  unfold edgeEventMass
  apply Finset.sum_congr rfl
  intro ω _
  simp [(h ω)]

theorem edgeEventMass_independent {E : Type*} [Fintype E] (p : ℝ)
    (S : E → Prop) [DecidablePred S] {A B : (E → Bool) → Prop}
    (hA : dependsOnEdges S A) (hB : dependsOnEdges (fun e => ¬ S e) B) :
    edgeEventMass p (fun ω => A ω ∧ B ω) = edgeEventMass p A * edgeEventMass p B := by
  classical
  let e := Equiv.piEquivPiSubtypeProd S (fun _ => Bool)
  let L : ({j // S j} → Bool) → Prop := fun l => A (e.symm (l, fun _ => false))
  let R : ({j // ¬ S j} → Bool) → Prop := fun r => B (e.symm (fun _ => false, r))
  have hL (ω : E → Bool) : A ω ↔ L (fun j => ω j.val) := by
    apply hA
    intro j hj
    simp [e, Equiv.piEquivPiSubtypeProd, hj]
  have hR (ω : E → Bool) : B ω ↔ R (fun j => ω j.val) := by
    apply hB
    intro j hj
    simp [e, Equiv.piEquivPiSubtypeProd, hj]
  have hleft : edgeEventMass p A = edgeEventMass p L := calc
    _ = edgeEventMass p (fun ω : E → Bool => L (fun j => ω j.val) ∧ True) :=
      edgeEventMass_congr _ (by intro ω; simpa using hL ω)
    _ = _ := by rw [edgeEventMass_prod p S L (fun _ => True), edgeEventMass_univ, mul_one]
  have hright : edgeEventMass p B = edgeEventMass p R := calc
    _ = edgeEventMass p (fun ω : E → Bool => True ∧ R (fun j => ω j.val)) :=
      edgeEventMass_congr _ (by intro ω; simpa using hR ω)
    _ = _ := by rw [edgeEventMass_prod p S (fun _ => True) R, edgeEventMass_univ, one_mul]
  calc
    _ = edgeEventMass p (fun ω : E → Bool => L (fun j => ω j.val) ∧ R (fun j => ω j.val)) :=
      edgeEventMass_congr _ (fun ω => and_congr (hL ω) (hR ω))
    _ = _ := by rw [edgeEventMass_prod p S L R, hleft, hright]

theorem edgeEventMass_fixed {E : Type*} [Fintype E] (p : ℝ) (S : E → Prop)
    [DecidablePred S] (b : Bool) :
    edgeEventMass p (fun ω : E → Bool => ∀ j, S j → ω j = b) =
      bitWeight p b ^ Fintype.card {j // S j} := by
  classical
  let target : {j // S j} → Bool := fun _ => b
  let L : ({j // S j} → Bool) → Prop := fun l => l = target
  calc
    _ = edgeEventMass p (fun ω : E → Bool => L (fun j => ω j.val) ∧ True) := by
      apply edgeEventMass_congr
      intro ω
      simp only [and_true, L]
      exact ⟨fun h => funext fun j => h j.val j.property, fun h j hj => congrFun h ⟨j, hj⟩⟩
    _ = edgeEventMass p L := by
      rw [edgeEventMass_prod p S L (fun _ => True), edgeEventMass_univ, mul_one]
    _ = _ := by
      rw [show edgeEventMass p L = bernoulliWeight p target from edgeEventMass_point p target]
      simp [bernoulliWeight, target]


theorem edgeEventMass_mono {E : Type*} [Fintype E] {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    {A B : (E → Bool) → Prop} (h : ∀ ω, A ω → B ω) :
    edgeEventMass p A ≤ edgeEventMass p B := by
  classical
  unfold edgeEventMass
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω
  · simp [ha, h ω ha]
  · by_cases hb : B ω
    · simp [ha, hb, bernoulliWeight_nonneg hp h1]
    · simp [ha, hb]

theorem edgeEventMass_sub {E : Type*} [Fintype E] (p : ℝ) (A B : (E → Bool) → Prop) :
    edgeEventMass p (fun ω => ¬ A ω ∧ B ω) =
      edgeEventMass p B - edgeEventMass p (fun ω => A ω ∧ B ω) := by
  classical
  unfold edgeEventMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases ha : A w <;> by_cases hb : B w <;> simp [ha, hb]

theorem edgeEventMass_empty {E : Type*} [Fintype E] (p : ℝ) :
    edgeEventMass (E := E) p (fun _ => False) = 0 := by
  classical
  simp [edgeEventMass]

theorem edgeEventMass_union_le {E I : Type*} [Fintype E] {p : ℝ}
    (hp : 0 ≤ p) (h1 : p ≤ 1) (S : Finset I) (A : I → (E → Bool) → Prop) :
    edgeEventMass p (fun ω => ∃ i ∈ S, A i ω) ≤ ∑ i ∈ S, edgeEventMass p (A i) := by
  classical
  unfold edgeEventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : ∃ i ∈ S, A i ω
  · obtain ⟨i, hi, ha⟩ := h
    rw [ite_eq_left ⟨i, hi, ha⟩]
    have hterm := Finset.single_le_sum
      (f := fun j => if A j ω then bernoulliWeight p ω else 0)
      (fun j _ => by split <;> simp [bernoulliWeight_nonneg hp h1]) hi
    simpa only [ite_eq_left ha] using hterm
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg (fun j _ => by split <;> simp [bernoulliWeight_nonneg hp h1])
