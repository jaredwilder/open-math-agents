import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H1 := by
  have hb (k : ℕ) := (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors (k + 1)).bddAbove
  choose F hF using hb
  refine ⟨F, fun n hn ha => ?_⟩
  have hp : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (pow_dvd_pow 2 ha).trans (pow_padicValNat_dvd (p := 2) (n := n)), hn.2.ne'⟩
  exact hF (n.primeFactors.erase 2).card ⟨hn, (Finset.card_erase_add_one hp).symm⟩
