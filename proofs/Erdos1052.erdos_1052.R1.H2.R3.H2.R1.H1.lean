import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1
import Mathlib

/-! Exact valuation at 2 for odd prime powers in the even-exponent / one-mod-four cases. -/

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R1
-- Credit: @jaredwilder
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →     (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H1 := by
  intro p e hp hp2 h
  have ho : Odd p := hp.odd_of_ne_two hp2
  have hm : p^e % 4 = 1 := by
    rcases h with he | hp4
    · obtain ⟨k, rfl⟩ := he
      rw [← two_mul, pow_mul, Nat.pow_mod]
      have hh : p^2 % 4 = 1 := by
        rw [Nat.pow_mod]
        have hrem : p % 4 = 1 ∨ p % 4 = 3 := by
          obtain ⟨t, ht⟩ := ho
          omega
        rcases hrem with h1 | h3
        · rw [h1]
        · rw [h3]
      rw [hh, one_pow]
      decide
    · rw [Nat.pow_mod, hp4, one_pow]
      decide
  have hv : (1+p^e) % 4 = 2 := by rw [Nat.add_mod, hm]
  have hn : 1+p^e ≠ 0 := by omega
  have h1 : 2 ∣ 1+p^e := by omega
  have h2 : ¬ 2^2 ∣ 1+p^e := by norm_num <;> omega
  have hl := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp h1
  have hu : ¬ 2 ≤ (1+p^e).factorization 2 := fun h => h2 ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h)
  omega

