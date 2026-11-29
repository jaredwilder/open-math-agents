import OMAStatements.S_mo_309114
import Mathlib

open Matrix

private def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
private def B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

private theorem hA_sym : Aᵀ = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.transpose_apply]

private theorem hB_sym : Bᵀ = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.transpose_apply]

private theorem hA_psd : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  intro v
  simp only [dotProduct, Matrix.mulVec, Matrix.mulVec_apply, Fin.sum_univ_two]
  dsimp [A]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private theorem hB_psd : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (B *ᵥ v) := by
  intro v
  simp only [dotProduct, Matrix.mulVec, Matrix.mulVec_apply, Fin.sum_univ_two]
  dsimp [B]
  nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]

private theorem hAB_psd : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ ((A * B) *ᵥ v) := by
  intro v
  simp only [dotProduct, Matrix.mulVec, Matrix.mulVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
  dsimp [A, B]
  nlinarith [sq_nonneg (4 * v 0 + 3 * v 1), sq_nonneg (v 1)]

private theorem hAB_not_sym : (A * B)ᵀ ≠ A * B := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [A, B, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem OMA.solution : type_of% @OMA.S_mo_309114.main := by
  intro h
  have hiff := h 2 A B hA_sym hA_psd hB_sym hB_psd
  exact hAB_not_sym (hiff.mp hAB_psd)
