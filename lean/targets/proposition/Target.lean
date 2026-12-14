import Mathlib

/-- The least host order forcing a triangle or an independent set of size k. -/
noncomputable def E544RamseyNumber (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.completeGraph (Fin 3)).IsContained G ∨
      (SimpleGraph.completeGraph (Fin k)).IsContained Gᶜ}

def wishpool_target_prop : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      ((E544RamseyNumber (n + 1) : ℝ) - (E544RamseyNumber n : ℝ)) /
        Real.sqrt (n : ℝ))
    Filter.atTop (nhds (0 : ℝ))
