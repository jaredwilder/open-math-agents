import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4
-- Credit: @jaredwilder
-- H1 := ∀ n p : ℕ, p.Prime →     ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card =       ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

open Finset
namespace OMA.WindowCarry
private lemma twice_div_carry (n d : ℕ) (hd : 0 < d) :
    (2*n)/d - 2*(n/d) = if d ≤ 2*(n%d) then 1 else 0 := by
  have he : 2*n = d*(2*(n/d)) + 2*(n%d) := by
    nlinarith [Nat.mod_add_div n d]
  have hdiv : (2*n)/d = 2*(n/d) + (2*(n%d))/d := by
    rw [he, Nat.mul_add_div hd]
  have hsmall : (2*(n%d))/d < 2 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have hmod := Nat.mod_lt n hd
    omega
  by_cases h : d ≤ 2*(n%d)
  · have hpos : 1 ≤ (2*(n%d))/d := (Nat.one_le_div_iff hd).mpr h
    have hone : (2*(n%d))/d = 1 := by omega
    rw [if_pos h, hdiv, hone]
    omega
  · have hlt : 2*(n%d) < d := by omega
    have hzero : (2*(n%d))/d = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hlt)
    rw [if_neg h, hdiv, hzero]
    omega

private theorem carry_filter (n p : ℕ) (hp : p.Prime) :
    ((Icc 1 (Nat.log p (2*n))).filter fun j => p^j ≤ 2*(n % p^j)).card =
    ∑ j ∈ Icc 1 (Nat.log p (2*n)), ((2*n)/p^j - 2*(n/p^j)) := by
  classical
  calc
    _ = ∑ j ∈ Icc 1 (Nat.log p (2*n)), if p^j ≤ 2*(n % p^j) then 1 else 0 := by
      exact (Finset.sum_boole (fun j => p^j ≤ 2*(n % p^j)) (Icc 1 (Nat.log p (2*n)))).symm
    _ = ∑ j ∈ Icc 1 (Nat.log p (2*n)), ((2*n)/p^j - 2*(n/p^j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (twice_div_carry n (p^j) (pow_pos hp.pos _)).symm


end OMA.WindowCarry

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4.H1 := by
  intro n p hp
  exact OMA.WindowCarry.carry_filter n p hp
