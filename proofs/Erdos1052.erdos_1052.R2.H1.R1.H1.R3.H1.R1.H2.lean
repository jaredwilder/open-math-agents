import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R1
import Mathlib

open Finset

lemma odd_prime_factor_prod (n : ℕ) (hn : n ≠ 0)
    (h2 : 2 ∈ n.primeFactors) :
    n / 2 ^ n.factorization 2 =
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  let P := n.primeFactors
  let T := P.erase 2
  let S := P.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := P.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hsplit : P = insert 2 T := by
    ext p
    simp only [P, T, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hp
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · exact Or.inr ⟨hp2, hp⟩
    · rintro (h | h)
      · simpa [h] using h2
      · exact h.2
  have h2not : 2 ∉ T := by simp [T]
  have ht : n = 2 ^ n.factorization 2 * (∏ p ∈ T, p ^ n.factorization p) := by
    calc
      n = ∏ p ∈ P, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
      _ = _ := by rw [hsplit, Finset.prod_insert h2not]
  have hnT : n / 2 ^ n.factorization 2 = ∏ p ∈ T, p ^ n.factorization p := by
    calc
      n / 2 ^ n.factorization 2 =
        (2 ^ n.factorization 2 * (∏ p ∈ T, p ^ n.factorization p)) / 2 ^ n.factorization 2 :=
          congrArg (fun x : ℕ => x / 2 ^ n.factorization 2) ht
      _ = _ := by
        rw [Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < 2) _)]
  have hSR : S ∪ R = T := by
    ext p
    simp only [S, R, T, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hdisj : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro p hpS hpR
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hSprod : (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ S, p := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [(Finset.mem_filter.mp hp).2.2]
  calc
    n / 2 ^ n.factorization 2 = ∏ p ∈ T, p ^ n.factorization p := hnT
    _ = (∏ p ∈ S, p) * (∏ q ∈ R, q ^ n.factorization q) := by
      rw [← hSR, Finset.prod_union hdisj, hSprod]
    _ = _ := by simp only [S, R]; ac_rfl

lemma balance_cross (a : ℕ) (R S : Finset ℕ) (f : ℕ → ℕ)
    (hbal : (1+2^a) * (∏ r ∈ R, (1+r^(f r))) * (∏ p ∈ S, (1+p)) =
      2^(a+1) * (∏ r ∈ R, r^(f r)) * (∏ p ∈ S, p))
    (q : ℕ) (hq : q ∈ R) :
    q^(f q) ∣ (1+2^a) * (∏ r ∈ R.erase q, (1+r^(f r))) * (∏ p ∈ S, (1+p)) := by
  have hdprod : q^(f q) ∣ ∏ r ∈ R, r^(f r) :=
    Finset.dvd_prod_of_mem (fun r => r^(f r)) hq
  have hsum : q^(f q) ∣ (1+2^a) * (∏ r ∈ R, (1+r^(f r))) * (∏ p ∈ S, (1+p)) := by
    rw [hbal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdprod _) _
  have hreorder : (1+2^a) * (∏ r ∈ R, (1+r^(f r))) * (∏ p ∈ S, (1+p)) =
      (1+q^(f q)) * ((1+2^a) * (∏ r ∈ R.erase q, (1+r^(f r))) * (∏ p ∈ S, (1+p))) := by
    rw [← Finset.mul_prod_erase R (fun r => 1+r^(f r)) hq]
    ac_rfl
  rw [hreorder] at hsum
  have hcop : Nat.Coprime (q^(f q)) (1+q^(f q)) := by
    simpa only [add_comm] using
      (Nat.coprime_self_add_right (m:=q^(f q)) (n:=1)).mpr (Nat.coprime_one_right _)
  exact hcop.dvd_of_dvd_mul_left hsum


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R1.H2 := by
  intro n hn
  dsimp only
  intro ha hbal
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let a := n.factorization 2
  have hn0 : n ≠ 0 := (Nat.ne_of_gt hn.2)
  have ha0 : 0 < a := by omega
  have hpow : 2 ^ a ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr le_rfl
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, (dvd_pow_self 2 ha0.ne').trans hpow, hn0⟩
  have hoddpart : n / 2 ^ a =
      (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) :=
    odd_prime_factor_prod n hn0 h2
  have heven : Even (2^a) :=
    even_iff_two_dvd.mpr (dvd_pow_self 2 ha0.ne')
  have hseed_cop : Nat.Coprime (2^a+1) (2^(a+1)) :=
    (Nat.coprime_two_right.mpr heven.add_one).pow_right _
  have hseedprod : 2^a+1 ∣
      (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by
    apply hseed_cop.dvd_of_dvd_mul_left
    have hd : 2^a+1 ∣
        2^(a+1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by
      rw [← hbal]
      have hv : (1+2^a) ∣
          (1+2^a) * (∏ q ∈ R, (1+q^n.factorization q)) *
            (∏ p ∈ S, (1+p)) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _
      simpa only [add_comm] using hv
    simpa only [mul_assoc] using hd
  refine ⟨?_, ?_⟩
  · rw [hoddpart]
    exact hseedprod
  · intro q hq
    exact balance_cross a R S (fun p => n.factorization p) hbal q hq
