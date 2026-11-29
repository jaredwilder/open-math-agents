import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3
import Mathlib


/-! The 3-adic valuation of a finite product bounds its mod-three odd-exponent contributors. -/

namespace OMA.Count3K8r

theorem mod3_two_odd (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) : p ^ e % 3 = 2 := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have hs : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  rw [hs, one_pow, pow_one, hp]
  decide


theorem proof :
    ∀ (P : Finset ℕ) (e : ℕ → ℕ),
      (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
        (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  classical
  intro P e
  have hsum : (∏ p ∈ P, (1 + p ^ e p)).factorization 3 =
      ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hlow : (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)),
        (1 + p ^ e p).factorization 3 := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hmod, hodd⟩ := (Finset.mem_filter.mp hp).2
    have hdvd : 3 ∣ 1 + p ^ e p := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, mod3_two_odd p (e p) hmod hodd]
    exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp hdvd
  calc
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)),
      (1 + p ^ e p).factorization 3 := hlow
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := hsum.symm


end OMA.Count3K8r

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R2
-- Credit: @jaredwilder
-- H2 := ∀ (P : Finset ℕ) (e : ℕ → ℕ),     (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤       (∏ p ∈ P, (1 + p ^ e p)).factorization 3


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3.H1 := by
  exact OMA.Count3K8r.proof
