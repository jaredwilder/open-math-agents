import OMAStatements.S_mo_347601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347601.main := by
  intro a b x t hx
  constructor
  · intro h
    have hprod : (b - a / x - t) * (b - t) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hleft | hright
    · right
      linarith
    · left
      linarith
  · rintro (h | h)
    · subst t
      ring
    · rw [h]
      ring
