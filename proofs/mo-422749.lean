import OMAStatements.S_mo_422749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422749.main := by
  intro c m hc
  have hbase : (0 : ℕ) < 1 + c ^ 2 := by omega
  have hpow : (0 : ℕ) < (1 + c ^ 2) ^ m := pow_pos hbase _
  refine ⟨hpow, ?_, ?_⟩
  · nlinarith [mul_pos (show (0 : ℕ) < c - 1 by omega) hpow]
  · calc
      (1 + c ^ 2) ^ (2 * m + 1) = ((1 + c ^ 2) ^ m) ^ 2 * (1 + c ^ 2) := by
        rw [show 2 * m + 1 = m * 2 + 1 by omega, pow_add, pow_mul]
        ring
      _ = ((1 + c ^ 2) ^ m) ^ 2 + (c * (1 + c ^ 2) ^ m) ^ 2 := by ring
