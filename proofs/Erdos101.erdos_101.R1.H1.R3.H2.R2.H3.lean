import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R2
-- Credit: @jaredwilder
-- H3 := ∀ S : Finset ℝ², ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H3 := by
  intro S
  classical
  let bad := (S.product S).image (fun pq => (pq.2 0-pq.1 0)/(pq.1 1-pq.2 1))
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t,?_⟩
  intro p hp q hq he
  by_cases h : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h] at he; linarith
    ext i
    fin_cases i <;> assumption
  · have hne : p 1-q 1 ≠ 0 := sub_ne_zero.mpr h
    have ht' : t = (q 0-p 0)/(p 1-q 1) := (eq_div_iff hne).mpr (by nlinarith [he])
    exact (ht (Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,ht'.symm⟩)).elim
