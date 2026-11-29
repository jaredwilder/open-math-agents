import OMAStatements.S_mo_412192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412192.main := by
  constructor
  · norm_num
  · intro p hp
    constructor
    · intro h
      have hd : p ∣ ((2 : ℕ) ^ 4 * 3 ^ 4) * 5 ^ 3 := by
        rw [show ((2 : ℕ) ^ 4 * 3 ^ 4) * 5 ^ 3 = 162000 by norm_num]
        exact h
      rcases hp.dvd_mul.mp hd with h23 | h5
      · rcases hp.dvd_mul.mp h23 with h2 | h3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h2))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h3)))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h5)))
    · rintro (rfl | rfl | rfl) <;> norm_num
