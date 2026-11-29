import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R3
-- Credit: @jaredwilder
-- H1 := ∀ p n m : ℕ, p.Prime → m ≤ n →     (Nat.factorial m).factorization p + (Nat.choose n m).factorization p =       ∑ j ∈ Finset.Icc 1 (Nat.log p n), (n / p ^ j - (n - m) / p ^ j)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3.H1 := by
  exact OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3.h1_holds
