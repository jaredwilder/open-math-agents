import OMAStatements.S_mo_243149
import Mathlib

open OMA.S_mo_243149

theorem OMA.solution : type_of% @OMA.S_mo_243149.main := by
  constructor
  · intro s
    unfold sigma
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]
    have h := geom_sum_mul_add (1 : ℕ) (s + 1)
    simp only [one_add_one_eq_two, mul_one] at h
    rw [pow_succ] at h
    omega
  · change (∑ d ∈ (3*7*11*13 : ℕ).divisors, d) = 5376
    rw [Nat.Coprime.sum_divisors_mul
          (show Nat.Coprime (3*7*11) 13 by norm_num),
        Nat.Coprime.sum_divisors_mul
          (show Nat.Coprime (3*7) 11 by norm_num),
        Nat.Coprime.sum_divisors_mul
          (show Nat.Coprime 3 7 by norm_num)]
    decide
