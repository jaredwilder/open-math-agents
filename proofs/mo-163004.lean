import OMAStatements.S_mo_163004
import Mathlib

open OMA.S_mo_163004

theorem OMA.solution : type_of% @OMA.S_mo_163004.main := by
  intro h
  have hbad := h 3 3 2 12 2 2 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hf : ¬ (up 12 2 2 < up 3 3 2) := by decide
  exact hf hbad
