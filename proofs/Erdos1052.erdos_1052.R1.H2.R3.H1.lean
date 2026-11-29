import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H1 := by
  have hbdd : ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ,
      Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k + 1 → n ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors (k + 1)).bddAbove
    exact ⟨B, fun n hn => hB hn⟩
  choose F hF using hbdd
  refine ⟨F, fun n hn ha1 => ?_⟩
  have h2dvd : 2 ∣ n :=
    (pow_dvd_pow 2 ha1).trans (pow_padicValNat_dvd (p := 2) (n := n))
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  exact hF (n.primeFactors.erase 2).card n ⟨hn, (Finset.card_erase_add_one h2mem).symm⟩

