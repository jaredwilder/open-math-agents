import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2
import Mathlib

/-! A complete exact Lean kernel proof of the assigned arithmetic lemma. -/


private theorem mod3_one (p e : ℕ) (hp : p % 3 = 1) : p ^ e % 3 = 1 := by
  rw [Nat.pow_mod, hp]
  simp

private theorem mod3_two_even (p e : ℕ) (hp : p % 3 = 2) (he : Even e) : p ^ e % 3 = 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul, pow_mul, Nat.pow_mod]
  have hs : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  rw [hs, one_pow]
  norm_num

private theorem mod3_two_odd (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) : p ^ e % 3 = 2 := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have hs : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  rw [hs, one_pow, pow_one, hp]
  decide


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2.H2 := by
  intro p e
  constructor
  · rintro ⟨hp,he⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, mod3_two_odd p e hp he]
  · intro h hd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at hd
    rcases h with h1 | ⟨h2,he⟩
    · rw [mod3_one p e h1] at hd
      norm_num at hd
    · rw [mod3_two_even p e h2 he] at hd
      norm_num at hd
