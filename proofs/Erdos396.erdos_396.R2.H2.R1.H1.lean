import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1

/-!
# Kummer Digit, Remainder, and Legendre Jump Divisibility Criteria for `Nat.centralBinom`
-/

-- Credit: @DPS0340

namespace Scratch396R2H2H1

open Finset

theorem h1_rem : ∀ n p j : ℕ, p.Prime → 1 ≤ j →
    p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom := by
  intro n p j hp hj hrem
  let b := j + Nat.log p (n+n) + 2
  have hb : Nat.log p (n+n) < b := by dsimp [b]; omega
  have hm : j ∈ (Finset.Ico 1 b).filter
      (fun i => p^i ≤ n%p^i + n%p^i) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hj,by dsimp [b]; omega⟩,by omega⟩
  have hc : 0 < ((Finset.Ico 1 b).filter
      (fun i => p^i ≤ n%p^i + n%p^i)).card :=
    Finset.card_pos.mpr ⟨j,hm⟩
  have hf : (n.centralBinom).factorization p = ((Finset.Ico 1 b).filter
      (fun i => p^i ≤ n%p^i + n%p^i)).card := by
    simpa [Nat.centralBinom, two_mul] using
      (Nat.factorization_choose' (p:=p) (n:=n) (k:=n) (b:=b) hp hb)
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mpr (by omega)

theorem h1_digit :
    ∀ n p r : ℕ, p.Prime → p ≤ 2 * ((n / p ^ r) % p) → p ∣ n.centralBinom := by
  intro n p r hp hdig
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hpr1 : p ^ (r + 1) = p ^ r * p := pow_succ p r
  have hdiv_eq : (n / p ^ r) % p = (n % p ^ (r + 1)) / p ^ r := by
    have hlt : (n % p ^ (r + 1)) / p ^ r < p := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← hpr1]
      exact Nat.mod_lt n (pow_pos hp.pos (r + 1))
    have hsplit : n / p ^ r = (n % p ^ (r + 1)) / p ^ r + p * (n / p ^ (r + 1)) := by
      conv_lhs => rw [← Nat.div_add_mod n (p ^ (r + 1))]
      rw [hpr1, Nat.mul_assoc, Nat.add_comm,
        Nat.add_mul_div_left _ _ hpr_pos]
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hdiv_eq] at hdig
  have hmul : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc
      p ^ (r + 1) = p ^ r * p := hpr1
      _ ≤ p ^ r * (2 * ((n % p ^ (r + 1)) / p ^ r)) :=
        Nat.mul_le_mul_left (p ^ r) hdig
      _ = 2 * (p ^ r * ((n % p ^ (r + 1)) / p ^ r)) := by ring
      _ ≤ 2 * (n % p ^ (r + 1)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_div_le (n % p ^ (r + 1)) (p ^ r))
  exact h1_rem n p (r + 1) hp (by omega) hmul

end Scratch396R2H2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1.H1 := Scratch396R2H2H1.h1_digit
