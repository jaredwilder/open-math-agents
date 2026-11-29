import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2
import Mathlib

/-! Parity of the 2-adic valuation of 1 + 3^e. -/

namespace OMA.ThreeValK8r
theorem three_pow_mod_four_even (e : ℕ) (he : Even e) : 3 ^ e % 4 = 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul, pow_mul, Nat.pow_mod]
  norm_num

theorem three_pow_mod_four_odd (e : ℕ) (he : Odd e) : 3 ^ e % 4 = 3 := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem proof :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
      3 ∈ n.primeFactors ∧
      (Odd (n.factorization 3) → 2 ≤ (1 + 3 ^ n.factorization 3).factorization 2) ∧
      (Even (n.factorization 3) → (1 + 3 ^ n.factorization 3).factorization 2 = 1) := by
  intro n hn h3
  have hn0 : n ≠ 0 := hn.2.ne'
  refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn0⟩,?_,?_⟩
  · intro he
    have hm : (1 + 3 ^ n.factorization 3) % 4 = 0 := by
      rw [Nat.add_mod, three_pow_mod_four_odd (n.factorization 3) he]
    have hd : 2 ^ 2 ∣ 1 + 3 ^ n.factorization 3 := by
      norm_num
      omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hd
  · intro he
    have hm : (1 + 3 ^ n.factorization 3) % 4 = 2 := by
      rw [Nat.add_mod, three_pow_mod_four_even (n.factorization 3) he]
    have hnz : 1 + 3 ^ n.factorization 3 ≠ 0 := by omega
    have hd : 2 ∣ 1 + 3 ^ n.factorization 3 := by omega
    have hnd : ¬ 2 ^ 2 ∣ 1 + 3 ^ n.factorization 3 := by norm_num; omega
    have hl := (Nat.prime_two.dvd_iff_one_le_factorization hnz).mp hd
    have hu : ¬ 2 ≤ (1 + 3 ^ n.factorization 3).factorization 2 :=
      fun h => hnd ((Nat.prime_two.pow_dvd_iff_le_factorization hnz).mpr h)
    omega

end OMA.ThreeValK8r

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2
-- Credit: @jaredwilder
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →     3 ∈ n.primeFactors ∧     (Odd (n.factorization 3) → 2 ≤ (1 + 3 ^ n.factorization 3).factorization 2) ∧     (Even (n.factorization 3) → (1 + 3 ^ n.factorization 3).factorization 2 = 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2.H2 := by
  exact OMA.ThreeValK8r.proof

