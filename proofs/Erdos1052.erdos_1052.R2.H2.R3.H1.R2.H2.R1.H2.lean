import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1

/-! Odd-factor balance and prime-source tracing. The auxiliary balance lemmas are adapted from @Progren in the merged R1 reduction of R2.H2.R3.H1. -/

namespace NewOdd
open scoped BigOperators
open ArithmeticFunction
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]


theorem odd_balance_eq {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (2 ^ a + 1) * ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
      (∏ p ∈ S, ordCompl[2] (1 + p)) = c * (∏ p ∈ S, p) := by
  let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hσ0 : σ ≠ 0 := (Finset.prod_pos fun _ _ => by omega).ne'
  rw [sigma_power_two_times ha hc] at hbal
  change ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) at hbal
  let vL := σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2
  let oddL := (2 ^ a + 1) * ordCompl[2] σ * (∏ p ∈ S, ordCompl[2] (1 + p))
  let oddR := c * (∏ p ∈ S, p)
  have hprod_split :
      (∏ p ∈ S, (1 + p)) =
        2 ^ (∑ p ∈ S, (1 + p).factorization 2) * (∏ p ∈ S, ordCompl[2] (1 + p)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => (Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2).symm
  have hL : 2 ^ vL * oddL = ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) := by
    have hσ_split : 2 ^ σ.factorization 2 * ordCompl[2] σ = σ :=
      Nat.ordProj_mul_ordCompl_eq_self σ 2
    calc 2 ^ vL * oddL
        = (2 ^ a + 1) * (2 ^ σ.factorization 2 * ordCompl[2] σ) *
            (2 ^ (∑ p ∈ S, (1 + p).factorization 2) * (∏ p ∈ S, ordCompl[2] (1 + p))) := by
          dsimp [vL, oddL]; rw [pow_add]; ring
      _ = ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) := by rw [hσ_split, ← hprod_split]
  have hR : 2 ^ (a + 1) * oddR = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    dsimp [oddR]; rw [pow_succ]; ring
  have heq : 2 ^ vL * oddL = 2 ^ (a + 1) * oddR := hL.trans (hbal.trans hR.symm)
  have hoddL : ¬ 2 ∣ oddL := by
    have h1 : ¬ 2 ∣ 2 ^ a + 1 := by
      have : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero ha.ne').add_odd odd_one
      obtain ⟨k, hk⟩ := this; omega
    have h2 : ¬ 2 ∣ ordCompl[2] σ := Nat.not_dvd_ordCompl Nat.prime_two hσ0
    have h3 : ¬ 2 ∣ ∏ p ∈ S, ordCompl[2] (1 + p) := by
      intro hd
      obtain ⟨p, _, hdp⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) hdp
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h12 | h3'
    · rcases Nat.prime_two.dvd_mul.mp h12 with h1' | h2'
      · exact h1 h1'
      · exact h2 h2'
    · exact h3 h3'
  have hoddR : ¬ 2 ∣ oddR := by
    have h1 : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
    have h2 : ¬ 2 ∣ ∏ p ∈ S, p := by
      intro hd
      obtain ⟨p, hpS, hdp⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
      have hpe := ((hp p hpS).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp hdp
      exact (hp p hpS).2 hpe
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h1' | h2'
    · exact h1 h1'
    · exact h2 h2'
  have hoddL0 : oddL ≠ 0 := by intro h; rw [h] at hoddL; exact hoddL (dvd_zero 2)
  have hoddR0 : oddR ≠ 0 := by intro h; rw [h] at hoddR; exact hoddR (dvd_zero 2)
  have hv : vL = a + 1 := by
    have hf := congrArg (fun n : ℕ => n.factorization 2) heq
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hoddL0,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) hoddR0,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hoddL,
      Nat.factorization_eq_zero_of_not_dvd hoddR,
      add_zero, add_zero] at hf
    exact hf
  rw [hv] at heq
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (a + 1)) heq


end NewOdd
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1.H2 := by
  intro c a hc ha S
  dsimp only
  intro hp hbal
  have ha0 : 0 < a := by omega
  have hP : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hpS
    refine ⟨(hp p hpS).1, ?_⟩
    intro h
    subst p
    exact (hp 2 hpS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') c)
  have E := NewOdd.odd_balance_eq ha0 hc hP hbal
  refine ⟨?_, ?_⟩
  · rw [← E]
    exact dvd_mul_left _ _
  · intro r hr
    have hrp := (hP r hr).1
    have hprod : r ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem id hr
    have hd := dvd_mul_of_dvd_right hprod (2 * (2 ^ a * c))
    rw [← hbal, NewOdd.sigma_power_two_times ha0 hc] at hd
    rcases hrp.dvd_mul.mp hd with hl | hr'
    · rcases hrp.dvd_mul.mp hl with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · obtain ⟨p, hpS, hd⟩ := (hrp.prime.dvd_finsetProd_iff _).mp hr'
      refine Or.inr (Or.inr ⟨p, hpS, ?_, hd⟩)
      have hlo := Nat.le_of_dvd (by omega : 0 < 1 + p) hd
      have hro := hrp.odd_of_ne_two (hP r hr).2
      have hpo := (hP p hpS).1.odd_of_ne_two (hP p hpS).2
      by_contra! h
      have eq : r = p ∨ r = 1 + p := by omega
      rcases eq with rfl | h'
      · exact hrp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl r)).mpr hd)
      · obtain ⟨i, hi⟩ := hpo
        obtain ⟨j, hj⟩ := hro
        omega
