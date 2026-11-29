import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R2.H2.R2
-- Credit: @jaredwilder
-- H1 := ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →     (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =       (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →     2 ^ a + 1 ∣ c * (∏ p ∈ S, p)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R2.H1 := by
  intro c a S hc ha hS hbal
  have hc0 : c ≠ 0 := by obtain ⟨k,hk⟩ := hc; omega
  have heven : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
  have hcodd : ¬ 2 ∣ c := by
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    obtain ⟨k,hk⟩ := hc
    omega
  have h2mem : 2 ∈ (2^a*c).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, dvd_mul_of_dvd_left heven c, mul_ne_zero (pow_ne_zero _ (by decide)) hc0⟩
  have h2fac : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hc0, Finsupp.add_apply]
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply]
    rw [Nat.factorization_eq_zero_of_not_dvd hcodd]
    simp
  have hd : 2^a+1 ∣ ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p) := by
    have hd0 := Finset.dvd_prod_of_mem (s:=(2^a*c).primeFactors) (f:=fun p => 1+p^(2^a*c).factorization p) h2mem
    simpa only [h2fac, Nat.add_comm] using hd0
  have hbound : 2^a+1 ∣ 2^(a+1) * (c * (∏ p ∈ S, p)) := by
    have h := dvd_mul_of_dvd_left hd (∏ p ∈ S, (1+p))
    rw [hbal] at h
    have heq : (2*(2^a*c)) * (∏ p ∈ S, p) =
        2^(a+1) * (c * (∏ p ∈ S,p)) := by
      rw [pow_succ]
      ring
    rwa [heq] at h
  have hodd : Odd (1+2^a) := by
    apply Nat.odd_iff.mpr
    have hmod : (2^a)%2=0 := Nat.mod_eq_zero_of_dvd heven
    omega
  have hcop2 : (1+2^a).Coprime 2 := Nat.coprime_two_right.mpr hodd
  have hcop : (1+2^a).Coprime (2^(a+1)) := hcop2.pow_right (a+1)
  have hbound' : (1+2^a) ∣ 2^(a+1)*(c*(∏ p ∈ S,p)) := by
    simpa only [add_comm] using hbound
  simpa only [add_comm] using (hcop.dvd_of_dvd_mul_left hbound')
