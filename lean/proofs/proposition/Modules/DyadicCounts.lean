import Mathlib.Data.Nat.Choose.Basic

theorem dyadic_threshold (s : Nat) (hs : 12 ≤ s) :
    40 * (6 * s + 1) + 1 ≤ 2 ^ s := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction u with
  | zero => decide
  | succ u ih =>
      change 40 * (6 * (12 + (u + 1)) + 1) + 1 ≤ 2 ^ ((12 + u) + 1)
      rw [Nat.pow_succ]
      omega

theorem dyadic_edge_blocks (s : Nat) (hs : 12 ≤ s) :
    (20 * (2 ^ s) ^ 3) * ((6 * s + 1) * (2 ^ s) ^ 4) ≤
      ((2 ^ s) ^ 4 * ((2 ^ s) ^ 4 - 1)) / 2 := by
  let t := 2 ^ s
  have ht : 40 * (6 * s + 1) + 1 ≤ t := dyadic_threshold s hs
  have hweak : 40 * (6 * s + 1) ≤ t - 1 := by omega
  have ht1 : 1 ≤ t := by omega
  have hpow : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ ht1
  have hscale : 1 ≤ t ^ 3 * 1 := by simpa only [Nat.mul_one] using hpow
  have hmul : t ^ 3 * (40 * (6 * s + 1)) ≤ t ^ 4 - 1 := by
    rw [Nat.pow_succ]
    calc
      _ ≤ t ^ 3 * (t - 1) := Nat.mul_le_mul_left _ hweak
      _ = t ^ 3 * t - t ^ 3 * 1 := Nat.mul_sub_left_distrib _ _ _
      _ ≤ t ^ 3 * t - 1 := Nat.sub_le_sub_left hscale _
  change (20 * t ^ 3) * ((6 * s + 1) * t ^ 4) ≤ (t ^ 4 * (t ^ 4 - 1)) / 2
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  calc
    _ = t ^ 4 * (t ^ 3 * (40 * (6 * s + 1))) := by
      conv => rhs; rw [show 40 = 20 * 2 by decide]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hmul
