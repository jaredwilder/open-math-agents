import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1

private theorem descent_mod (n L : ℕ) (hn : L ≤ n)
    (hd : L.factorial ^ 2 ∣ n + 1) :
    ((n.descFactorial L : ℕ) : ℤ) ≡
      (-1 : ℤ) ^ L * (L.factorial : ℤ)
      [ZMOD ((L.factorial : ℤ) ^ 2)] := by
  let M : ℕ := L.factorial
  have hdiv : ((M:ℤ)^2) ∣ (n:ℤ)+1 := by
    dsimp [M]
    exact_mod_cast hd
  have hbase : (n:ℤ)+1 ≡ 0 [ZMOD ((M:ℤ)^2)] :=
    (Int.modEq_zero_iff_dvd).2 hdiv
  have hterm (i : ℕ) (hi : i ∈ Finset.range L) :
      (((n-i:ℕ):ℤ)) ≡ -((i:ℤ)+1) [ZMOD ((M:ℤ)^2)] := by
    have hil : i < L := Finset.mem_range.mp hi
    have hin : i ≤ n := by omega
    have hcast : ((n-i:ℕ):ℤ) = (n:ℤ)-i := Int.natCast_sub hin
    have hh := hbase.sub (Int.ModEq.refl ((i:ℤ)+1))
    convert hh using 1 <;> simp [hcast] <;> ring
  have hprod : (∏ i ∈ Finset.range L, (((n-i:ℕ):ℤ))) ≡
      (∏ i ∈ Finset.range L, (-((i:ℤ)+1))) [ZMOD ((M:ℤ)^2)] :=
    Int.ModEq.prod hterm
  have hleft : (∏ i ∈ Finset.range L, (((n-i:ℕ):ℤ))) =
      ((n.descFactorial L:ℕ):ℤ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hright : (∏ i ∈ Finset.range L, (-((i:ℤ)+1))) =
      (-1:ℤ)^L * (M:ℤ) := by
    rw [Finset.prod_neg]
    simp only [Finset.card_range]
    have hfact : (∏ i ∈ Finset.range L, ((i:ℤ)+1)) = (M:ℤ) := by
      have h := Nat.factorial_eq_prod_range_add_one L
      dsimp [M]
      rw [h, Nat.cast_prod]
      congr 1
    rw [hfact]
  rw [hleft, hright] at hprod
  exact hprod

private theorem choose_mod_neg_one (n L : ℕ) (hn : L ≤ n)
    (hd : L.factorial ^ 2 ∣ n+1) :
    (n.choose L : ℤ) ≡ (-1:ℤ)^L [ZMOD (L.factorial:ℤ)] := by
  have h := descent_mod n L hn hd
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  have hm : (L.factorial:ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos L).ne'
  have h' : (L.factorial:ℤ) * (n.choose L:ℤ) ≡
      (L.factorial:ℤ) * (-1:ℤ)^L
      [ZMOD (L.factorial:ℤ) * (L.factorial:ℤ)] := by
    convert h using 1 <;> ring
  exact (Int.ModEq.mul_left_cancel' hm) h'

private theorem choose_coprime_factorial (n L : ℕ) (hn : L ≤ n)
    (hd : L.factorial ^ 2 ∣ n+1) :
    Nat.Coprime (n.choose L) L.factorial := by
  have h := choose_mod_neg_one n L hn hd
  have hz : ((n.choose L:ℕ) : ZMod L.factorial) =
      (-1:ZMod L.factorial)^L := by
    simpa only [Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
      using (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  apply (ZMod.isUnit_iff_coprime (n.choose L) L.factorial).mp
  rw [hz]
  exact isUnit_neg_one.pow L


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H2 := by
  intro n L hn hd
  exact choose_coprime_factorial n L hn hd
