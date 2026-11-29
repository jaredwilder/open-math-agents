import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2
import Mathlib

/-! Elementary modular powers and factorization bounds. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2
-- Credit: @jaredwilder
-- H2 := ∀ n z : ℕ, n.factorization 3 = 1 → 137 ≤ z → z % 24 = 17 → 2 * padicValNat 2 n ∣ z - 1 →     (1 + z ^ n.factorization z).factorization 2 = 1 ∧     (1 + 3 ^ n.factorization 3).factorization 2 = 2 ∧     2 * padicValNat 2 n + 1 ≤ z

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2.H2 := by
  intro n z h3 hz hmod hdiv
  have hz4 : z % 4 = 1 := by omega
  have hpow : z ^ n.factorization z % 4 = 1 := by
    rw [Nat.pow_mod,hz4,one_pow]
    decide
  have hv : (1 + z ^ n.factorization z) % 4 = 2 := by
    rw [Nat.add_mod,hpow]
  have hvpos : 1 + z ^ n.factorization z ≠ 0 := by omega
  have h2dvd : 2 ∣ 1 + z ^ n.factorization z := by omega
  have h4not : ¬ 2 ^ 2 ∣ 1 + z ^ n.factorization z := by norm_num; omega
  have hlo := (Nat.prime_two.dvd_iff_one_le_factorization hvpos).mp h2dvd
  have hhi : ¬ 2 ≤ (1 + z ^ n.factorization z).factorization 2 :=
    fun h => h4not ((Nat.prime_two.pow_dvd_iff_le_factorization hvpos).mpr h)
  have hfirst : (1 + z ^ n.factorization z).factorization 2 = 1 := by omega
  refine ⟨hfirst,?_,?_⟩
  · rw [h3]
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using (Nat.factorization_pow_self (p := 2) (n := 2) Nat.prime_two)
  · have hbound := Nat.le_of_dvd (show 0 < z-1 by omega) hdiv
    omega

