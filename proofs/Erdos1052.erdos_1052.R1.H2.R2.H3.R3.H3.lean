import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3
import Mathlib

/-! A large prime divisor of 2^v₂(n)+1 exists in the odd support. -/

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R3
-- Credit: @jaredwilder
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →     (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →     (2 ^ padicValNat 2 n + 1).primeFactors.Nonempty →     n.primeFactors.card ≤ padicValNat 2 n + 2 ∧     ∃ q ∈ n.primeFactors.erase 2, 17 ≤ q ∧ q ∣ 2 ^ padicValNat 2 n + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H3 := by
  intro n hn hmods hsubset hnonempty
  have hbound := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  obtain ⟨q, hq⟩ := hnonempty
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hq
  have hmod8 : q % 8 = 1 := hmods q hqp hqd
  have hge : 17 ≤ q := by
    by_contra hh
    have hchoices : q = 1 ∨ q = 9 := by omega
    rcases hchoices with h1 | h9
    · subst q
      norm_num at hqp
    · subst q
      norm_num at hqp
  exact ⟨hbound, ⟨q, hsubset hq, hge, hqd⟩⟩

