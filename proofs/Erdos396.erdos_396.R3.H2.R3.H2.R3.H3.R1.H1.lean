import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1
-- Credit: @weed1231 (same argument as the proof of Erdos396.erdos_396.R3.H2.R3.H2.R1.H1, also by weed1231)
-- Kummer's theorem (Mathlib: Nat.factorization_choose') counts the positions j at which
-- p ^ j ≤ n % p ^ j + n % p ^ j, and at each such position the quotient difference is at least 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1.H1 := by
  intro p n hp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := 2*n+1) (n:=n) (k:=n) hp (by have := Nat.log_le_self p (n+n); omega),
    Finset.card_filter]
  simp only [← two_mul]
  apply Finset.sum_le_sum
  intro j hj
  split_ifs with hc
  · have hmul : (2*(n/p^j)+1)*p^j ≤ 2*n := by
      nlinarith [Nat.mod_add_div n (p^j)]
    have := (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr hmul
    omega
  · exact Nat.zero_le _
