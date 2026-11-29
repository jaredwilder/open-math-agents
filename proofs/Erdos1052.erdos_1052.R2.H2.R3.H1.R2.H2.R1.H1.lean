import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1

-- First accepted proof: @dogaozden. Shorter proof candidate: @jaredwilder.

/-! The seed identity follows from the ancestor's factorization lemma; its odd factor cancels
the entire power of two in the balance equation. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1.H1 := by
  intro c a hc ha S
  dsimp only
  intro hbal
  have ha0 : 0 < a := by omega
  have hs := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times ha0 hc
  refine ⟨hs, ?_⟩
  rw [hs] at hbal
  have hd : 2 ^ a + 1 ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
    rw [← hbal]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rw [show (2 * (2 ^ a * c)) * (∏ p ∈ S, p) =
      2 ^ (a + 1) * (c * ∏ p ∈ S, p) by rw [pow_succ]; ac_rfl] at hd
  have ho : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero ha0.ne').add_odd odd_one
  have hn : ¬ 2 ∣ 2 ^ a + 1 := by obtain ⟨k, hk⟩ := ho; omega
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm.pow_right (a + 1)).dvd_of_dvd_mul_left hd
