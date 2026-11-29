import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3
import Mathlib

/-! Divisibility and prime support from the unitary Euler-product equation. -/

open Finset
open scoped BigOperators

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R3
-- Credit: @jaredwilder
-- H1 := ∀ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),     1 ≤ a → (∀ p ∈ P, p.Prime) →     (1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p →     1 + 2 ^ a ∣ ∏ p ∈ P, p ^ e p ∧       ∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ a → q ∈ P

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3.H1 := by
  intro a P e ha hp hprod
  let f := 1 + 2 ^ a
  have htwo : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega : a ≠ 0)
  have hodd : Odd f := by
    rw [Nat.odd_iff]
    dsimp [f]
    omega
  have hcop : Nat.Coprime f (2 ^ (a + 1)) :=
    (Nat.coprime_two_right.mpr hodd).pow_right (a + 1)
  have hdf : f ∣ 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p := by
    rw [← hprod]
    dsimp [f]
    exact dvd_mul_right (1 + 2 ^ a) _
  have hdiv : f ∣ ∏ p ∈ P, p ^ e p :=
    hcop.dvd_of_dvd_mul_left hdf
  constructor
  · exact hdiv
  · intro q hq hd
    have hqd : q ∣ ∏ p ∈ P, p ^ e p :=
      hd.trans (by simpa [f] using hdiv)
    obtain ⟨p, hmem, hqpow⟩ :=
      (Prime.dvd_finsetProd_iff hq.prime (fun p => p ^ e p)).mp hqd
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hqpow
    have heq : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq (hp p hmem)).mp hqp
    simpa [heq] using hmem

