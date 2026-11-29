import Mathlib

/-!
# Absolute continuity of DOS measure for Schrödinger operators

Source: https://mathoverflow.net/questions/290321
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- Mathlib has no Schrödinger operators, Floquet-Bloch theory or density of states, so the claim is stated at its core step.
- By Floquet-Bloch theory the DOS of a one-dimensional periodic operator is the sum over bands of the pushforward of Lebesgue measure on the Brillouin zone under a band function.
- Band functions are real analytic and nonconstant, so the band function is any analytic nonconstant E from the reals to the reals.
- The Brillouin zone is taken as the unit interval Icc 0 1 and absolute continuity is with respect to Lebesgue measure.
-/

namespace OMA.S_mo_290321

open MeasureTheory

/-- One band of the DOS measure is absolutely continuous. -/
theorem main :
    ∀ E : ℝ → ℝ, AnalyticOnNhd ℝ E Set.univ → (¬ ∃ c, ∀ x, E x = c) →
      (volume.restrict (Set.Icc (0:ℝ) 1)).map E ≪ volume := by
  sorry

end OMA.S_mo_290321
