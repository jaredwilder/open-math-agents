import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R1
-- Credit: @jaredwilder
-- H1 := ∀ k t p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ t * Nat.factorial (k + 1) ^ (k + 1)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1.H1 := by
  intro k t p hp hk
  have h : p ∣ Nat.factorial (k+1) := (Nat.Prime.dvd_factorial hp).mpr hk
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _
