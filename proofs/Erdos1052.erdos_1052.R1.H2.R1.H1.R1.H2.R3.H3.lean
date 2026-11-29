import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3
import Mathlib.NumberTheory.Multiplicity

-- First accepted proof: @futurum-dev. Shorter proof using the Mathlib multiplicity lemma.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H3 := by
  intro z e hz
  rcases Nat.even_or_odd' e with ⟨t, rfl | rfl⟩
  · have hm : (1 + z^(2*t)) % 4 = 2 := by
      have ho : (z^t)%2=1 := Nat.odd_iff.mp hz.pow
      rw [mul_comm, pow_mul]
      rcases (show (z^t)%4=1 ∨ (z^t)%4=3 by omega) with h|h <;>
        simp [Nat.add_mod, Nat.pow_mod, h]
    have h₁ : (1+z^(2*t)).factorization 2 ≤ 1 := by
      by_contra! h
      have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+z^(2*t)≠0)).mpr (show 2≤(1+z^(2*t)).factorization 2 by omega)
      omega
    exact h₁.trans ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by
      simpa [add_comm] using (hz.add_odd odd_one).two_dvd))
  · have h := @emultiplicity_pow_sub_pow_of_prime ℤ _ _ 2 Int.prime_two (z:ℤ) (-1)
      (by rw [show (z:ℤ)-(-1)=((z+1:ℕ):ℤ) by push_cast; ring]; exact_mod_cast (hz.add_odd odd_one).two_dvd)
      (by exact_mod_cast hz.not_two_dvd_nat)
      (n:=2*t+1) (by norm_cast; omega)
    have ho : Odd (2*t+1) := ⟨t,rfl⟩
    rw [ho.neg_one_pow, sub_neg_eq_add] at h
    have h' : emultiplicity 2 (1+z^(2*t+1) : ℕ) = emultiplicity 2 (1+z : ℕ) := by
      rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
      push_cast
      simpa [add_comm] using h
    simp only [Nat.factorization_def _ Nat.prime_two]
    rw [← Nat.cast_le (α := ℕ∞), padicValNat_eq_emultiplicity (by omega), padicValNat_eq_emultiplicity (by omega), h']

