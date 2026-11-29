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
  intro n p r hp hd
  apply h1_rem n p (r+1) hp (by omega)
  rw [Nat.mod_pow_succ, pow_succ]
  have h := Nat.mul_le_mul_left (p^r) hd
  nlinarith [Nat.zero_le (n%p^r)]

end Scratch396R2H2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1.H1 := Scratch396R2H2H1.h1_digit
