import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3
import Mathlib

/-! Prime-factor counts are controlled by the exact 2-adic product budget. -/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R3
-- Credit: @jaredwilder
-- H2 := ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →     (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3.H2 := by
  intro n hnpos hprod
  have hbalance : padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
      ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    have hn0 : n ≠ 0 := hnpos.ne'
    have h2val : (2 * n).factorization 2 = 1 + padicValNat 2 n := by
      rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two]
    have hlhs_val : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
    have hdrop : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
      by_cases hmem : 2 ∈ n.primeFactors
      · have he : 1 ≤ n.factorization 2 :=
          (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp
            (Nat.dvd_of_mem_primeFactors hmem)
        have hzero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hd
          have hpow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
          have hsub : 2 ∣ (1 + 2 ^ n.factorization 2) - 2 ^ n.factorization 2 :=
            Nat.dvd_sub hd hpow
          simp at hsub
        simpa [hzero] using
          (Finset.sum_erase_add (n.primeFactors)
            (fun p => (1 + p ^ n.factorization p).factorization 2) hmem).symm
      · rw [Finset.erase_eq_self.mpr hmem]
    constructor
    · calc
        padicValNat 2 n + 1 = (2 * n).factorization 2 := by omega
        _ = (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by rw [hprod]
        _ = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := hlhs_val
        _ = _ := hdrop
    · intro p hp
      have hmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hmem
      have hpne : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hodd : Odd p := hpprime.odd_of_ne_two hpne
      have hpowodd : Odd (p ^ n.factorization p) := hodd.pow
      have heven : 2 ∣ 1 + p ^ n.factorization p := by
        rw [← even_iff_two_dvd]
        simpa [add_comm] using hpowodd.add_one
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  obtain ⟨hval, h_each⟩ := hbalance
  have hc : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum h_each
  have hv : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  omega

