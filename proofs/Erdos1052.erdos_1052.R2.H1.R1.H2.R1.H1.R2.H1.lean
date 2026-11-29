import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2
import Mathlib

namespace OMA.Mod3K8r

theorem mod3_one (p e : ℕ) (hp : p % 3 = 1) : p ^ e % 3 = 1 := by
  rw [Nat.pow_mod, hp]
  simp

theorem mod3_two_even (p e : ℕ) (hp : p % 3 = 2) (he : Even e) : p ^ e % 3 = 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul, pow_mul, Nat.pow_mod]
  have hs : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  rw [hs, one_pow]
  norm_num

theorem mod3_two_odd (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) : p ^ e % 3 = 2 := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have hs : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  rw [hs, one_pow, pow_one, hp]
  decide

theorem three_component_mod :
    ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
      ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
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


end OMA.Mod3K8r


-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2
-- Credit: @jaredwilder
-- H1 := ∀ p e : ℕ,     (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧     ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2.H1 := by
  exact OMA.Mod3K8r.three_component_mod

