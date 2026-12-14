import DyadicCounts
import TriangleAvoidance
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

theorem dyadic_edge_assignment (s : ℕ) (hs : 12 ≤ s) :
    let t := 2 ^ s
    let k := t ^ 4
    let n := t ^ 6
    ∃ ω : edgeSlot (Fin n) → Bool,
      (∀ T : triangleSlot (Fin n), ¬fixedEdges T.val true ω) ∧
      (∀ S : fixedSubset (Fin n) k, ¬fixedEdges S.val false ω) := by
  dsimp only
  let t : ℕ := 2 ^ s
  let k : ℕ := t ^ 4
  let n : ℕ := t ^ 6
  let L : ℕ := 20 * t ^ 3
  let p : ℝ := 1 / (10 * (t : ℝ) ^ 3)
  let x : ℝ := 2 * p ^ 3
  let q : ℝ := 1 - p / 2
  have ht : 1 ≤ t := Nat.one_le_pow _ _ (by decide)
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have ht3 : (1 : ℝ) ≤ (t : ℝ) ^ 3 := one_le_pow₀ htR
  have hk : 0 < k := Nat.pow_pos (by omega)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hnp : (n : ℝ) * p ^ 2 = 1 / 100 := by
    dsimp [n, p]
    push_cast
    field_simp [htpos.ne']
    ring
  have hnx : (n : ℝ) * x = p / 50 := by
    change (n : ℝ) * (2 * p ^ 3) = p / 50
    calc
      _ = 2 * p * ((n : ℝ) * p ^ 2) := by ring
      _ = _ := by rw [hnp]; ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_pow _ _ ht
  have hx1 : x < 1 := by nlinarith [mul_le_mul_of_nonneg_right hn1 hx]
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have bernoulli (m : ℕ) : 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
    simpa only [sub_eq_add_neg, mul_neg] using
      (one_add_mul_le_pow (a := -x) (by linarith) m)
  have hthree : (1 / 2 : ℝ) ≤ (1 - x) ^ (3 * n) := by
    calc
      _ ≤ 1 - ((3 * n : ℕ) : ℝ) * x := by push_cast; nlinarith only [hnx, hp1]
      _ ≤ _ := bernoulli _
  have htri : p ^ 3 ≤ x * (1 - x) ^ (3 * n) := by
    calc
      _ = x * (1 / 2) := by dsimp [x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hthree hx
  have hprod : 1 - p ≤ q * (1 - x) ^ n := by
    have hlow : 1 - p / 4 ≤ (1 - x) ^ n := calc
      _ ≤ 1 - (n : ℝ) * x := by linarith only [hnx, hp.le]
      _ ≤ _ := bernoulli n
    calc
      _ ≤ q * (1 - p / 4) := by dsimp [q]; nlinarith only [hp.le, sq_nonneg p]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hq
  have hLp : (L : ℝ) * (p / 2) = 1 := by
    dsimp [L, p]
    push_cast
    field_simp [htpos.ne']
    ring
  have hLg : (2 : ℝ) ≤ (1 + p / 2) ^ L := by
    have hb := one_add_mul_le_pow (a := p / 2) (by linarith) L
    rw [hLp] at hb
    linarith only [hb]
  have hqL : q ^ L ≤ (1 / 2 : ℝ) := by
    have hmul : (1 + p / 2) * q ≤ 1 := by dsimp [q]; nlinarith only [sq_nonneg p]
    have hmul_pos : 0 ≤ (1 + p / 2) * q := mul_nonneg (by linarith) hq
    have h := pow_le_one₀ hmul_pos hmul (n := L)
    rw [mul_pow] at h
    have htwo := (mul_le_mul_of_nonneg_right hLg (pow_nonneg hq _)).trans h
    linarith only [htwo]
  have hblocks : L * ((6 * s + 1) * k) ≤ k.choose 2 := by
    rw [Nat.choose_two_right]
    exact dyadic_edge_blocks s hs
  have hprob : q ^ k.choose 2 ≤ (1 / 2 : ℝ) ^ ((6 * s + 1) * k) := calc
    _ ≤ q ^ (L * ((6 * s + 1) * k)) := pow_le_pow_of_le_one hq hq1 hblocks
    _ = (q ^ L) ^ ((6 * s + 1) * k) := by rw [pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hq _) hqL _
  have hchoose : (Fintype.card (fixedSubset (Fin n) k) : ℝ) ≤ (n : ℝ) ^ k := by
    rw [fixedSubset_card, Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow n k
  have hnorm : (n : ℝ) ^ k * (1 / 2 : ℝ) ^ ((6 * s + 1) * k) = (1 / 2 : ℝ) ^ k := by
    have hn : (n : ℝ) = (2 : ℝ) ^ (6 * s) := by
      dsimp [n, t]
      push_cast
      rw [← pow_mul, Nat.mul_comm s 6]
    rw [hn, ← pow_mul, Nat.add_mul, one_mul, pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  have hUnion : (Fintype.card (fixedSubset (Fin n) k) : ℝ) * q ^ k.choose 2 < 1 := calc
    _ ≤ (n : ℝ) ^ k * (1 / 2 : ℝ) ^ ((6 * s + 1) * k) :=
      mul_le_mul hchoose hprob (pow_nonneg hq _) (by positivity)
    _ = (1 / 2 : ℝ) ^ k := hnorm
    _ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
  exact exists_triangle_free_edge_assignment k p x q hp.le hp1 hx hx1 hq
    (by simpa only [Fintype.card_fin] using htri) (by simpa only [Fintype.card_fin] using hprod) hUnion
