import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Topology

theorem telescope_sqrt_increment {f : ℕ → ℝ}
    (h : Tendsto (fun n => (f (n + 1) - f n) / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ≤ f N + ε * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (Iio_mem_nhds hε))
  let N₀ := max N 1
  refine ⟨N₀, ?_⟩
  intro n hn
  have hstep (j : ℕ) (hj : N₀ ≤ j) (hjn : j ≤ n) :
      f (j + 1) ≤ f j + ε * Real.sqrt (n : ℝ) := by
    have hjpos : (0 : ℝ) < j := by
      exact_mod_cast (show 0 < j from lt_of_lt_of_le Nat.zero_lt_one
        ((le_max_right N 1).trans hj))
    have hjN : N ≤ j := (le_max_left N 1).trans hj
    have hdiff : f (j + 1) - f j ≤ ε * Real.sqrt (j : ℝ) :=
      ((div_lt_iff₀ (Real.sqrt_pos.2 hjpos)).1 (hN j hjN)).le
    have hsqrt : Real.sqrt (j : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hjn)
    linarith only [hdiff, mul_le_mul_of_nonneg_left hsqrt hε.le]
  have htel (d : ℕ) (hd : N₀ + d ≤ n) :
      f (N₀ + d) ≤ f N₀ + (d : ℝ) * (ε * Real.sqrt (n : ℝ)) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, Nat.cast_succ, add_mul]
      linarith only [hstep (N₀ + d) (Nat.le_add_right _ _) (by omega),
        ih (by omega)]
  have hEq : N₀ + (n - N₀) = n := by omega
  have hsum := htel (n - N₀) (le_of_eq hEq)
  rw [hEq] at hsum
  have hmul : ((n - N₀ : ℕ) : ℝ) * (ε * Real.sqrt (n : ℝ)) ≤
      (n : ℝ) * (ε * Real.sqrt (n : ℝ)) := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n N₀)
      (mul_nonneg hε.le (Real.sqrt_nonneg _))
  nlinarith only [hsum, hmul]

theorem not_tendsto_sqrt_increment_of_fourth_power {f : ℕ → ℝ}
    (lower : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ (t : ℝ) ^ 6 ≤ f (t ^ 4)) :
    ¬ Tendsto (fun n => (f (n + 1) - f n) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  intro h
  obtain ⟨N, htel⟩ := telescope_sqrt_increment h (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * f N)
  obtain ⟨t, ht, hlo⟩ := lower (max N (max M 1))
  have htN : N ≤ t := (le_max_left N _).trans ht
  have htM : M ≤ t := ((le_max_left M 1).trans (le_max_right N _)).trans ht
  have ht1 : 1 ≤ t := ((le_max_right M 1).trans (le_max_right N _)).trans ht
  have ht4 : t ≤ t ^ 4 := by
    have hnat : (1 : ℕ) ≤ t ^ 3 := Nat.one_le_pow _ _ ht1
    simpa [pow_succ] using Nat.mul_le_mul_right t hnat
  have hreal : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht6 : (t : ℝ) ≤ (t : ℝ) ^ 6 := by
    have h5 : ∀ j : ℕ, (1 : ℝ) ≤ (t : ℝ) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        simpa using mul_le_mul ih hreal zero_le_one (by linarith)
    have step := h5 5
    simpa [pow_succ] using mul_le_mul_of_nonneg_right step (by positivity : 0 ≤ (t : ℝ))
  have hroot : Real.sqrt (((t ^ 4 : ℕ) : ℝ)) = (t : ℝ) ^ 2 := by
    rw [Nat.cast_pow, show (t : ℝ) ^ 4 = ((t : ℝ) ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (sq_nonneg _)
  have hup := htel (t ^ 4) (htN.trans ht4)
  rw [hroot, Nat.cast_pow] at hup
  have hstrict : 2 * f N < (t : ℝ) ^ 6 :=
    hM.trans_le ((by exact_mod_cast htM : (M : ℝ) ≤ t).trans ht6)
  nlinarith only [hup, hlo, hstrict]
