import OMAStatements.S_mo_47974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_47974.main := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · decide
    · apply (orderOf_eq_iff (by norm_num)).2
      constructor
      · decide
      · intro m hm hpos
        interval_cases m <;> decide
