import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3

open Finset

-- Step Erdos396.erdos_396.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1
-- Credit: @jaredwilder
-- H1 := ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →     L ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3.H1 := by
  intro p n L hp hn hd
  have hpow := Nat.le_of_dvd (by omega : 0 < n+1) hd
  have hL : L ≤ n := by
    have haux : ∀ k : ℕ, k+1 ≤ 2^k := by
      intro k
      induction k with
      | zero => simp
      | succ L ih => rw [pow_succ]; omega
    have h1 := haux L
    have h2 : 2^L ≤ p^L := Nat.pow_le_pow_left hp.two_le L
    omega
  have hs : Ico 1 (L+1) ⊆ (Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n % p^j)) := by
    intro j hj
    obtain ⟨hj1,hjL⟩ := Finset.mem_Ico.mp hj
    have hj' : j ≤ L := by omega
    have hdiv : p^j ∣ n+1 := (pow_dvd_pow p hj').trans hd
    have h2 : 2 ≤ p^j := by
      have h := Nat.pow_le_pow_right hp.pos hj1
      exact hp.two_le.trans (by simpa only [pow_one] using h)
    have hmod : (n+1) % p^j = 0 := Nat.mod_eq_zero_of_dvd hdiv
    rw [Nat.add_mod] at hmod
    have hone : 1 % p^j = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hone] at hmod
    have hlt := Nat.mod_lt n (by omega : 0 < p^j)
    have hrem : n % p^j + 1 = p^j := by
      by_contra hne
      have hh : n % p^j + 1 < p^j := by omega
      have hz : n % p^j + 1 = 0 := (Nat.mod_eq_of_lt hh).symm.trans hmod
      exact Nat.succ_ne_zero _ hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1,by omega⟩,by omega⟩
  simpa using Finset.card_le_card hs
