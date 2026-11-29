import Mathlib

/-!
# Going in the direction of the gradient

Source: https://mathoverflow.net/questions/101661
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- The claim stated is the asker's worked example: g(x) = (x1 + x2 - 2)^2 and f(x) = x1^2 + x2^2 on the plane, where solutions approach (1,1).
- The minimum of f on the minimizing set of g (the line x1 + x2 = 2) is (1,1).
- The ODE is xdot = -(1/t) grad f(x) - grad g(x), with grad f = (2 x1, 2 x2) and grad g = 2 (x1 + x2 - 2) (1, 1), written coordinatewise.
- A solution is any pair of real functions with these derivatives at every time t greater than some start time t0 > 0 (so 1/t is defined).
- Drives x(t) to (1,1) means each coordinate tends to 1 as t tends to infinity.
-/

namespace OMA.S_mo_101661

open Filter Topology

/-- Every solution of the asker's example ODE converges to the minimum (1,1) of f on argmin g. -/
theorem main :
    ∀ t0 : ℝ, 0 < t0 → ∀ x1 x2 : ℝ → ℝ,
      (∀ t, t0 < t → HasDerivAt x1 (-(1 / t) * (2 * x1 t) - 2 * (x1 t + x2 t - 2)) t) →
      (∀ t, t0 < t → HasDerivAt x2 (-(1 / t) * (2 * x2 t) - 2 * (x1 t + x2 t - 2)) t) →
      Tendsto x1 atTop (𝓝 1) ∧ Tendsto x2 atTop (𝓝 1) := by
  sorry

end OMA.S_mo_101661
