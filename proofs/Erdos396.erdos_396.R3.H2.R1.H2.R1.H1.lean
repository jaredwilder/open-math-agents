import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1.H1 := by
  intro k k' B n L hkk ⟨h1, h2⟩
  have hs (p : ℕ) :
      ∑ i ∈ Finset.range (k' + 1), padicValNat p (n - i) ≤
        ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  exact ⟨fun p hp hb => ⟨(h1 p hp hb).1, (hs p).trans (h1 p hp hb).2⟩,
    fun p hp hb => (hs p).trans (h2 p hp hb)⟩
