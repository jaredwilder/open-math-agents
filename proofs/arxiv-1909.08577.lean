import OMAStatements.S_arxiv_1909_08577
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08577.main := by
  intro R _ d D hd h
  -- (1 - D d) d = d, always
  have hk : (1 - D * d) * d = d := by
    rw [sub_mul, one_mul, mul_assoc, hd, mul_zero, sub_zero]
  have hVd : D * d * D * (1 - D * d) * d = D * d * D * d := by
    rw [mul_assoc (D * d * D), hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h with hA | hB
    · have h1 : D * d * D * d = D * d := by
        rw [mul_assoc (D * d) D d, mul_assoc D d (D * d), ← mul_assoc d D d, hA]
      have h0 : (1 - D * d) * (D * d) = 0 := by
        rw [sub_mul, one_mul, ← mul_assoc, h1, sub_self]
      calc D * d * D * (1 - D * d) * (D * d * D * (1 - D * d))
          = D * d * D * ((1 - D * d) * (D * d)) * D * (1 - D * d) := by noncomm_ring
        _ = 0 := by rw [h0]; noncomm_ring
    · have h0 : (1 - D * d) * D = 0 := by
        rw [sub_mul, one_mul, hB, sub_self]
      calc D * d * D * (1 - D * d) * (D * d * D * (1 - D * d))
          = D * d * D * ((1 - D * d) * D) * d * D * (1 - D * d) := by noncomm_ring
        _ = 0 := by rw [h0]; noncomm_ring
  · rcases h with hA | hB
    · have h1 : D * d * D * d = D * d := by
        rw [mul_assoc (D * d) D d, mul_assoc D d (D * d), ← mul_assoc d D d, hA]
      rw [hVd, h1]
      calc D * d * (D * d * D * (1 - D * d))
          = (D * d * D * d) * D * (1 - D * d) := by noncomm_ring
        _ = D * d * D * (1 - D * d) := by rw [h1]
    · rw [hVd]
      calc D * d * D * d * (D * d * D * (1 - D * d))
          = (D * d * D) * d * (D * d * D) * (1 - D * d) := by noncomm_ring
        _ = D * d * D * (1 - D * d) := by rw [hB, hB]
  · intro hA
    calc d * (D * d * D * (1 - D * d)) * d
        = d * (D * d * D * (1 - D * d) * d) := by noncomm_ring
      _ = d * (D * d * D * d) := by rw [hVd]
      _ = (d * D * d) * D * d := by noncomm_ring
      _ = d := by rw [hA, hA]
  · intro hDD hB
    rw [hB]
    calc D * (1 - D * d) = D - D * D * d := by noncomm_ring
      _ = D := by rw [hDD, zero_mul, sub_zero]
