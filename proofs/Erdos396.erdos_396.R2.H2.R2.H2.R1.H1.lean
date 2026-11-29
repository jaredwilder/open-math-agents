import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1.H1 := by
  intro n k p hp
  induction k with
  | zero =>
    intro h
    exact ⟨0,by simp,by simpa using h⟩
  | succ k ih =>
    intro h
    rw [Nat.descFactorial_succ] at h
    rcases (hp.dvd_mul).mp h with h|h
    · exact ⟨k+1,le_refl _,h⟩
    · rcases ih h with ⟨i,hi,h⟩
      exact ⟨i,by omega,h⟩
