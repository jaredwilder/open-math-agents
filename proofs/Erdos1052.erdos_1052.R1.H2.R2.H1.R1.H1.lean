import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1
import Mathlib

/-! A nonsquarefree odd part has an odd prime with exponent at least two. -/

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R1
-- Credit: @jaredwilder
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1.H1 := by
  intro n hn hsf
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdiv : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  let m : ℕ := n / 2 ^ padicValNat 2 n
  have hm0 : m ≠ 0 := by
    dsimp [m]
    exact (Nat.div_pos (Nat.le_of_dvd hn.2 hdiv) (by positivity)).ne'
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 ≤ m.factorization r := by
    by_contra h
    push_neg at h
    exact hsf ((Nat.squarefree_iff_factorization_le_one hm0).mpr (fun p => by have := h p; omega))
  have hrprime : r.Prime := by
    by_contra hp
    have hzero := Nat.factorization_eq_zero_of_not_prime m hp
    omega
  have hrdvdm : r ∣ m :=
    (hrprime.dvd_iff_one_le_factorization hm0).mpr (by omega)
  have hmdvd : m ∣ n := by
    dsimp [m]
    exact Nat.div_dvd_of_dvd hdiv
  have hrdvdn : r ∣ n := hrdvdm.trans hmdvd
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrprime,hrdvdn,hn0⟩
  have hrneq2 : r ≠ 2 := by
    intro hre
    subst r
    have hf : m.factorization 2 = 0 := by
      dsimp [m]
      rw [Nat.factorization_div hdiv, Finsupp.tsub_apply,
        Nat.factorization_pow_self Nat.prime_two, Nat.factorization_def n Nat.prime_two]
      exact tsub_self _
    omega
  refine ⟨r,hrmem,hrneq2,?_⟩
  exact hr.trans ((Nat.factorization_le_iff_dvd hm0 hn0).mpr hmdvd r)

