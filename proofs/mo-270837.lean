import OMAStatements.S_mo_270837
import Mathlib
open Matrix
namespace OMA.P_mo_270837
abbrev H := EuclideanSpace ℂ (Fin 2)
def Am : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]
def Pm : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]
noncomputable def A : H →L[ℂ] H := (Matrix.toEuclideanLin Am).toContinuousLinearMap
noncomputable def P : H →L[ℂ] H := (Matrix.toEuclideanLin Pm).toContinuousLinearMap

theorem A_symmetric : IsSelfAdjoint A := by
  apply (LinearMap.isSelfAdjoint_toContinuousLinearMap_iff (toEuclideanLin Am)).2
  rw [isSelfAdjoint_iff]
  change LinearMap.adjoint (toEuclideanLin Am) = toEuclideanLin Am
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Am, Matrix.conjTranspose_apply]

theorem P_symmetric : IsSelfAdjoint P := by
  apply (LinearMap.isSelfAdjoint_toContinuousLinearMap_iff (toEuclideanLin Pm)).2
  rw [isSelfAdjoint_iff]
  change LinearMap.adjoint (toEuclideanLin Pm) = toEuclideanLin Pm
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pm, Matrix.conjTranspose_apply]

theorem A_sq : A * A = 1 := by
  ext x i
  fin_cases i <;>
    simp [A, Am, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem P_sq : P * P = P := by
  ext x i
  fin_cases i <;>
    simp [P, Pm, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem P_proj : IsStarProjection P := by
  rw [isStarProjection_iff]
  exact ⟨P_sq, P_symmetric⟩

theorem not_comm : A * P ≠ P * A := by
  intro h
  have h' := congrArg (fun f : H →L[ℂ] H => f (WithLp.toLp 2 ![(1 : ℂ),0])) h
  have h'' := congrArg (fun x : H => WithLp.ofLp x (1 : Fin 2)) h'
  norm_num [A, P, Am, Pm, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at h''

theorem A_pow_sq (n : ℕ) : A ^ n * A ^ n = 1 := by
  calc
    A ^ n * A ^ n = A ^ (n + n) := (pow_add A n n).symm
    _ = (A ^ 2) ^ n := by
      rw [← pow_mul]
      congr 1
      omega
    _ = 1 := by rw [pow_two, A_sq, one_pow]

theorem counterexample : ¬ (∀ (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (a p : H →L[ℂ] H), IsStarProjection p →
    (∀ n : ℕ, a ^ n * star a ^ n * p = p) →
    (∀ n : ℕ, star a ^ n * a ^ n * p = p) →
    a * p = p * a) := by
  intro h
  have hAS : star A = A := isSelfAdjoint_iff.mp A_symmetric
  apply not_comm
  apply h H A P P_proj
  · intro n
    rw [hAS, A_pow_sq, one_mul]
  · intro n
    rw [hAS, A_pow_sq, one_mul]

end OMA.P_mo_270837

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270837.main) :=
  OMA.P_mo_270837.counterexample
