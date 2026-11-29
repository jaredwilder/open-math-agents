import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2
import Mathlib

/-! Selected prime powers of the 2-adic successor lie above 16 and have valuation one. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1
namespace OMA.SubsetK8r
theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

end OMA.SubsetK8r



-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R3
-- Credit: @jaredwilder
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧     (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ padicValNat 2 n + 1


-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R2
-- Credit: @jaredwilder
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →     ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →       q ∈ n.primeFactors.erase 2 ∧ 17 ≤ q ∧ (1 + q ^ n.factorization q).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H2 := by
  intro n hn hqmod q hqp hd
  let a : ℕ := padicValNat 2 n
  let f : ℕ := 2 ^ a + 1
  have hn0 : n ≠ 0 := hn.2.ne'
  have htwo : 2 ∣ n := OMA.SubsetK8r.two_dvd_of_isUnitaryPerfect hn
  have ha : 1 ≤ a := by
    have h := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp htwo
    simpa [a, Nat.factorization_def n Nat.prime_two] using h
  have hmem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hn0⟩
  have hfac : f ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
    simpa only [f, a, add_comm, Nat.factorization_def n Nat.prime_two] using hd
  have hdiv2n : f ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact hfac
  have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega : a ≠ 0)
  have hodd : Odd f := by
    rw [Nat.odd_iff]
    dsimp [f]
    omega
  have hcop : Nat.Coprime f 2 := Nat.coprime_two_right.mpr hodd
  have hdivn : f ∣ n := hcop.dvd_of_dvd_mul_left hdiv2n
  have hsubset : f.primeFactors ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      intro he
      subst q
      have hd : 2 ∣ f := Nat.dvd_of_mem_primeFactors hq
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
    exact Finset.mem_erase.mpr ⟨hq2, (Nat.primeFactors_mono hdivn hn0) hq⟩
  have hfacmem : q ∈ f.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨hqp, (by simpa [f, a] using hd), (by dsimp [f]; omega)⟩
  have hqmem : q ∈ n.primeFactors.erase 2 := hsubset hfacmem
  have hmod8 : q % 8 = 1 := hqmod q hqp hd
  have hmod4 : q % 4 = 1 := by omega
  have hge : 17 ≤ q := by
    by_contra hh
    have hchoices : q = 1 ∨ q = 9 := by omega
    rcases hchoices with h1 | h9
    · subst q
      norm_num at hqp
    · subst q
      norm_num at hqp
  have hpow : q ^ n.factorization q % 4 = 1 := by
    rw [Nat.pow_mod, hmod4, one_pow]
    decide
  have hv : (1 + q ^ n.factorization q) % 4 = 2 := by
    rw [Nat.add_mod, hpow]
  have hnz : 1 + q ^ n.factorization q ≠ 0 := by omega
  have hd2 : 2 ∣ 1 + q ^ n.factorization q := by omega
  have hn4 : ¬ 2 ^ 2 ∣ 1 + q ^ n.factorization q := by
    norm_num
    omega
  have hlow := (Nat.prime_two.dvd_iff_one_le_factorization hnz).mp hd2
  have hupp : ¬ 2 ≤ (1 + q ^ n.factorization q).factorization 2 :=
    fun h => hn4 ((Nat.prime_two.pow_dvd_iff_le_factorization hnz).mpr h)
  refine ⟨hqmem, hge, ?_⟩
  omega

