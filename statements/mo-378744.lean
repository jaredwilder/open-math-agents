import Mathlib

/-!
# Is there a "natural" proof of the equality 4^2=2^4?

Source: https://mathoverflow.net/questions/378744
Credit: @jaredwilder

The asker's lightweight version: find a natural bijection between `{1,2,3,4} × {1,2,3,4}` and the
subsets of `{0,1,2,3,4}` with an even number of elements, natural meaning invariant, e.g. under
the action of as large a group as possible. Stated here: a bijection commuting with the natural
action of the symmetric group on `{1,2,3,4}` (diagonal on pairs, fixing `0` on subsets) exists.

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- `{1,2,3,4}` is `Fin 4`; `{0,1,2,3,4}` is `Option (Fin 4)` with `none` playing `0`.
- Natural is read as equivariant for every permutation `σ` of `{1,2,3,4}`: `σ` acts on pairs coordinatewise and on subsets of `{0,...,4}` by `Option.map σ` (so `0` is fixed).
- Subsets with an even number of elements are `Finset`s whose card is `Even`.
-/

namespace OMA.S_mo_378744

theorem main :
    ∃ f : Fin 4 × Fin 4 ≃ {s : Finset (Option (Fin 4)) // Even s.card},
      ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 × Fin 4),
        (f (σ x.1, σ x.2)).1 = (f x).1.image (Option.map σ) := by
  sorry

end OMA.S_mo_378744
