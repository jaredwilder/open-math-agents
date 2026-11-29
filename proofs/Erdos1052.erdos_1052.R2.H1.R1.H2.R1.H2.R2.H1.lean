import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R2

open Nat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R2.H1 := by
  intro p e
  constructor
  · rintro ⟨h1,h2⟩
    simpa using (by omega : 3 ∣ 1+p).trans (h2.nat_add_dvd_pow_add_pow 1 p)
  · rintro (h|⟨h,r,rfl⟩) <;> simp [dvd_iff_mod_eq_zero, add_mod, ←two_mul,pow_mul,pow_mod,h]
