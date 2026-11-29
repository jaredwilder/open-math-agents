import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R2.H2.R2
-- Credit: @jaredwilder
-- H1 := ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2.H1 := by
  intro n p i hi hin hp
  have hpos : 0 < p := by omega
  have hn : n=(n-i)+i := by omega
  rw [hn,Nat.add_mod,Nat.mod_eq_zero_of_dvd hp,Nat.mod_eq_of_lt hi]
  simpa using Nat.mod_eq_of_lt hi
