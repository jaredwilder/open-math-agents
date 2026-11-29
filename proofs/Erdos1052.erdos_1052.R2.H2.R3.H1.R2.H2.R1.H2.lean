import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1

-- First accepted proof: @dogaozden. Shorter proof candidate: @jaredwilder.

/-! Odd demands and prime-source tracing; reuses the ancestor sigma identity and its private odd-demand argument. Credit to the ancestor authors. -/

private theorem odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s:=S) (fun q : ℕ => ordCompl[2] (1+q))
    (fun q => 1+q) (fun q _ => Nat.ordCompl_dvd (1+q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1+q))
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1+q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0))).symm
  exact (hcop.pow_right (a+1)).dvd_of_dvd_mul_left hm



theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1.H2 := by
  intro c a hc ha S
  dsimp only
  intro hp hbal
  have ha0 : 0 < a := by omega
  have hP : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hpS
    refine ⟨(hp p hpS).1, ?_⟩
    intro h
    subst p
    exact (hp 2 hpS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') c)
  refine ⟨odd_demands_divide hbal, ?_⟩
  · intro r hr
    have hrp := (hP r hr).1
    have hprod : r ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem id hr
    have hd := dvd_mul_of_dvd_right hprod (2 * (2 ^ a * c))
    rw [← hbal, OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times ha0 hc] at hd
    rcases hrp.dvd_mul.mp hd with hl | hr'
    · rcases hrp.dvd_mul.mp hl with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · obtain ⟨p, hpS, hd⟩ := (hrp.prime.dvd_finsetProd_iff _).mp hr'
      refine Or.inr (Or.inr ⟨p, hpS, ?_, hd⟩)
      have hlo := Nat.le_of_dvd (by omega : 0 < 1 + p) hd
      have hro := hrp.odd_of_ne_two (hP r hr).2
      have hpo := (hP p hpS).1.odd_of_ne_two (hP p hpS).2
      by_contra! h
      have eq : r = p ∨ r = 1 + p := by omega
      rcases eq with rfl | h'
      · exact hrp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl r)).mpr hd)
      · obtain ⟨i, hi⟩ := hpo
        obtain ⟨j, hj⟩ := hro
        omega
