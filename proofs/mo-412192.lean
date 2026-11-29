import OMAStatements.S_mo_412192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412192.main := by
  constructor
  · norm_num
  · intro p hp
    have hgt : 1 < p := hp.one_lt
    have hfactor : (162000 : ℕ) = 2 ^ 4 * 3 ^ 4 * 5 ^ 3 := by norm_num
    constructor
    · intro h
      rw [hfactor] at h
      rcases (hp.dvd_mul).mp h with h | h
      · rcases (hp.dvd_mul).mp h with h | h
        · have hh := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
          rcases hh with hh | hh
          · omega
          · exact Or.inl hh
        · have hh := (Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow h)
          rcases hh with hh | hh
          · omega
          · exact Or.inr (Or.inl hh)
      · have hh := (Nat.dvd_prime Nat.prime_five).mp (hp.dvd_of_dvd_pow h)
        rcases hh with hh | hh
        · omega
        · exact Or.inr (Or.inr hh)
    · rintro (rfl | rfl | rfl)
      · norm_num
      · norm_num
      · norm_num
