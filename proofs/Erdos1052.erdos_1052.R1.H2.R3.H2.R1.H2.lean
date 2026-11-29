import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1
import Mathlib

/-! The factorization at two of an even Euler-product identity. -/

open Finset
open scoped BigOperators

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R1
-- Credit: @jaredwilder
-- H2 := ∀ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),     1 ≤ a → (∀ p ∈ P, p.Prime ∧ p ≠ 2) →     (1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p →     ∑ p ∈ P, (1 + p ^ e p).factorization 2 = a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H2 := by
  intro a P e ha hp hprod
  have hd2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hzero : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hsub : 2 ∣ (1 + 2 ^ a) - 2 ^ a := Nat.dvd_sub hd hd2
    simp at hsub
  have hpodd : ∀ p ∈ P, ¬ 2 ∣ p ^ e p := by
    intro p hmem
    have ho : Odd p := (hp p hmem).1.odd_of_ne_two (hp p hmem).2
    have hodd : Odd (p ^ e p) := ho.pow
    intro hd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
  have hRprodPos : 0 < ∏ p ∈ P, p ^ e p := by
    apply Finset.prod_pos
    intro p hmem
    exact pow_pos (hp p hmem).1.pos _
  have hrzero : (∏ p ∈ P, p ^ e p).factorization 2 = 0 := by
    rw [Nat.factorization_prod
      (fun p hmem => pow_ne_zero _ (hp p hmem).1.ne_zero), Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro p hmem
    exact Nat.factorization_eq_zero_of_not_dvd (hpodd p hmem)
  have hleft : (∏ p ∈ P, (1 + p ^ e p)).factorization 2 =
      ∑ p ∈ P, (1 + p ^ e p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hpow : (2 ^ (a + 1)).factorization 2 = a + 1 :=
    Nat.factorization_pow_self Nat.prime_two
  have hfacL : ((1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p)).factorization 2 =
      (1 + 2 ^ a).factorization 2 +
        (∏ p ∈ P, (1 + p ^ e p)).factorization 2 := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
  have hfacR : (2 ^ (a + 1) * ∏ p ∈ P, p ^ e p).factorization 2 =
      (2 ^ (a + 1)).factorization 2 +
        (∏ p ∈ P, p ^ e p).factorization 2 := by
    rw [Nat.factorization_mul (by positivity) hRprodPos.ne', Finsupp.add_apply]
  have hval : (1 + 2 ^ a).factorization 2 +
       (∏ p ∈ P, (1 + p ^ e p)).factorization 2 =
       (2 ^ (a + 1)).factorization 2 +
       (∏ p ∈ P, p ^ e p).factorization 2 := by
    calc
      _ = ((1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p)).factorization 2 := hfacL.symm
      _ = (2 ^ (a + 1) * ∏ p ∈ P, p ^ e p).factorization 2 := by rw [hprod]
      _ = _ := hfacR
  rw [hzero, hpow, hrzero, zero_add, add_zero, hleft] at hval
  exact hval

