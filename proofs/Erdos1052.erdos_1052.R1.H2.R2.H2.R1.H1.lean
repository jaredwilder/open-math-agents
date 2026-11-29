import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1
import Mathlib

/-! Short prime-square divisor obstruction proof. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H1 := by
  intro n hn hsq
  have hn0 := hn.2.ne'
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨r,hr,hdvd⟩ := hsq
  have hrn : r*r ∣ n := hdvd.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact pow_succ_padicValNat_not_dvd hn0 (by
      rw [pow_succ]
      exact Nat.mul_dvd_of_dvd_div pow_padicValNat_dvd
        ((dvd_mul_right (2 : ℕ) 2).trans hdvd))
  refine ⟨r, Nat.mem_primeFactors.mpr
    ⟨hr, (dvd_mul_right r r).trans hrn, hn0⟩, hr2, ?_⟩
  rw [← pow_two] at hrn
  exact (hr.pow_dvd_iff_le_factorization hn0).mp hrn
