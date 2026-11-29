import OMAStatements.S_mo_210153
import Mathlib

open OMA.S_mo_210153
open scoped RealInnerProductSpace

private theorem score_identity {ι E : Type} [DecidableEq ι]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset ι) (X : ι → E) :
    (∑ i ∈ S, ∑ j ∈ S, ‖X i - X j‖^2) =
      2 * ((S.card : ℝ) * (∑ i ∈ S, ‖X i‖^2) -
        ‖∑ i ∈ S, X i‖^2) := by
  have hleft : (∑ i ∈ S, ∑ j ∈ S, ‖X i‖^2) =
      (S.card : ℝ) * (∑ i ∈ S, ‖X i‖^2) := by
    simp [Finset.sum_mul, Finset.mul_sum, mul_comm]
  have hright : (∑ i ∈ S, ∑ j ∈ S, ‖X j‖^2) =
      (S.card : ℝ) * (∑ i ∈ S, ‖X i‖^2) := by
    simp [Finset.sum_mul, Finset.mul_sum, mul_comm]
  have hcross : (∑ i ∈ S, ∑ j ∈ S, inner ℝ (X i) (X j)) =
      ‖∑ i ∈ S, X i‖^2 := by
    simp_rw [← inner_sum]
    rw [← sum_inner, real_inner_self_eq_norm_sq]
  simp_rw [norm_sub_sq_real]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hleft, hright, hcross]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_210153.main := by
  intro N d n hn X
  let C : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N)).powersetCard n
  have hC : C.Nonempty := by
    change ((Finset.univ : Finset (Fin N)).powersetCard n).Nonempty
    exact Finset.powersetCard_nonempty.mpr (by simpa using hn)
  have hl : C.toList ≠ [] := by
    intro he
    obtain ⟨a, ha⟩ := hC
    have hm : a ∈ C.toList := by simpa using ha
    simp [he] at hm
  cases harg : C.toList.argmax (momentScore X) with
  | none =>
      have hnil : C.toList = [] :=
        (List.argmax_eq_none).mp harg
      exact False.elim (hl hnil)
  | some S =>
      have hm : S ∈ C.toList := by
        apply List.argmax_mem (f := momentScore X)
        rw [harg]
        simp
      have hs : S.card = n := by
        have hSC : S ∈ C := by simpa using hm
        exact (Finset.mem_powersetCard.mp hSC).2
      refine ⟨S, ?_, hs, ?_⟩
      · change C.toList.argmax (momentScore X) = some S
        exact harg
      · intro T ht
        have hTC : T ∈ C := by
          change T ∈ (Finset.univ : Finset (Fin N)).powersetCard n
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩
        have hmT : T ∈ C.toList := by simpa using hTC
        have hmax : momentScore X T ≤ momentScore X S :=
          List.le_of_mem_argmax (f := momentScore X) hmT (by
            rw [harg]
            simp)
        have hscoreT :
            (∑ i ∈ T, ∑ j ∈ T, ‖X i - X j‖^2) =
                2 * momentScore X T := by
          simpa only [momentScore] using score_identity T X
        have hscoreS :
            (∑ i ∈ S, ∑ j ∈ S, ‖X i - X j‖^2) =
                2 * momentScore X S := by
          simpa only [momentScore] using score_identity S X
        rw [hscoreT, hscoreS]
        linarith
