import FiniteRamsey
import Telescope

open Filter Topology

theorem ramsey_sqrt_disproof :
    ¬ Tendsto
      (fun n : ℕ => (((sInf {m : ℕ | ramseyForces (n + 1) m} : ℕ) : ℝ) -
         ((sInf {m : ℕ | ramseyForces n m} : ℕ) : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
  apply not_tendsto_sqrt_increment_of_fourth_power
    (f := fun n => ((sInf {m : ℕ | ramseyForces n m} : ℕ) : ℝ))
  intro T
  let s := max T 12
  refine ⟨2 ^ s, ?_, ?_⟩
  · have hb := dyadic_threshold s (le_max_right _ _)
    have hf : T ≤ s := le_max_left _ _
    omega
  · exact_mod_cast (dyadic_ramsey_lower s (le_max_right _ _)).le
