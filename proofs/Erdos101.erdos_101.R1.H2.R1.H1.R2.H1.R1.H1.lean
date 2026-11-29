import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1

-- Two distinct affine lines containing the same pair of distinct points are equal.
-- Uses the line-uniqueness lemma from Mathlib.
open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro S v hv
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu
  rintro ⟨z, hzS, hu1, hu2, hzu1, hzv1, hzu2, hzv2, hdiff, hz1, hz2⟩
  have hL1 : line[ℝ, z, v.1] = line[ℝ, u.1, v.1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hz1
      (right_mem_affineSpan_pair ℝ u.1 v.1) hzv1
  have hL2 : line[ℝ, z, v.1] = line[ℝ, u.2, v.2] := by
    rw [hv]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hz2
      (right_mem_affineSpan_pair ℝ u.2 v.2) hzv2
  exact hdiff (hL1.symm.trans hL2)
