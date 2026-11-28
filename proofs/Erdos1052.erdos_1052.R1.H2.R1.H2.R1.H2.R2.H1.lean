import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2

-- The graph-weight lemmas below are reproduced from the merged sibling reduction
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H2.R1.lean,
-- upstream commit 52913fe78b3e1d7293eaf02740a96852a661d8a1.
-- Only the implication forcing 13 is needed here. The new bridge is the
-- contradiction between its simple 7-source and the hypothesized repeated source.
namespace OMA.No19Bridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1 hiding H1 H2 main
theorem big_notMem {N : Finset ℕ} (hNb : ∀ z ∈ N, 2100 ≤ z) {c : ℕ} (hc : c < 2100) : c ∉ N :=
  fun h => by
    have := hNb c h
    omega

-- A prime p ≠ 823 whose least odd child is 103 is at least 13183.

theorem par5_ii {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (H5 : ∀ p ∈ P, 5 ∣ p + 1 → 415 ≤ p)
    (h13 : 13 ∉ P) : False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (416 / 414)) else
      if p = 5 then 6 / 5 * (416 / 414) else
      if p = 7 then 8 / 7 * (224 / 222) else
      if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (416 / 414)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (416 / 414) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      have hge : 415 ≤ p := H5 p hp hd
      rw [b5]
      exact step_ge (t := 415) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ p := R7 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h13 (S1 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

-- Graham sub-case (iii) with a parent of 5 that is at least 661: 13 in P, 103 not in P.

theorem par5_139 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (h139 : 139 ∈ P) : False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (140 / 138)) else
      if p = 5 then 6 / 5 * (140 / 138) else
      if p = 7 then 8 / 7 else
      if p = 31 then 32 / 31 * (62 / 61 * (488 / 486)) else
      if p = 61 then 62 / 61 * (488 / 486) else
      if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (140 / 138)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (140 / 138) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by rw [hβ]; norm_num
  have b61 : β 61 = 62 / 61 * (488 / 486) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 31 → c ≠ 61 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e31 e61 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e61, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [b61]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e31 e61 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 139 := S2 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 139 h139 hd (by norm_num)
      rw [b5, bd 139 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 139 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 139 h139 hd (by norm_num)
      have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) (by norm_num)
      omega
    by_cases e31 : c = 31
    · subst e31
      by_cases e : p = 61
      · subst e; rw [b31, b61]; norm_num
      have hge : 991 ≤ p := Q31 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        e
      rw [b31]
      exact step_ge (t := 991) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e61 : c = 61
    · subst e61
      have hge : 487 ≤ p := Q61 (hP p hp).1 hd
      rw [b61]
      exact step_ge (t := 487) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e31 e61 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num


-- A prime p ≠ 13, 223 with 7 ∣ p + 1 and none of 3, 5, 11, 13, 49 dividing p + 1 is at least 433.
theorem Q7c {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1)
    (h13 : ¬ 13 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1) (hne : p ≠ 223) (hne13 : p ≠ 13) :
    433 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcc : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := hcc
  have hjlt : j < 31 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

-- A prime p ≠ 157 with 79 ∣ p + 1 is at least 631.
theorem Q79 {p : ℕ} (hp : p.Prime) (hd : 79 ∣ p + 1) (hne : p ≠ 157) :
    631 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcc : 158 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := hcc
  have hjlt : j < 4 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 158 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

-- A prime p ≠ 487 with 61 ∣ p + 1 and none of 3, 5, 7 dividing p + 1 is at least 975.
theorem Q61b {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1)
    (hne : p ≠ 487) :
    975 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcc : 122 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := hcc
  have hjlt : j < 8 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 122 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

-- A prime p ≠ 313 whose least odd child is 157 is at least 5023.
theorem R157b {p : ℕ} (hp : p.Prime) (hd : 157 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 157 ≤ c') (hne : p ≠ 313) : 5023 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 5 := by
      by_contra hcon
      have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> first | (exfalso; omega) |
      (norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp)
  · omega

-- A prime whose least odd child is 313 is at least 2503.
theorem R313 {p : ℕ} (hp : p.Prime) (hd : 313 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 313 ≤ c') : 2503 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 3 := by
      by_contra hcon
      have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp
  · omega

-- A prime p ≠ 1783 whose least odd child is 223 is at least 3567.
theorem R223b {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 223 ≤ c') (hne : p ≠ 1783) : 3567 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 4 := by
      by_contra hcon
      have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> first | (exfalso; omega) |
      (norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp)
  · omega

-- A prime whose least odd child is 1783 is at least 28527.
set_option maxHeartbeats 2000000 in
theorem R1783 {p : ℕ} (hp : p.Prime) (hd : 1783 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 1783 ≤ c') : 28527 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 4 := by
      by_contra hcon
      have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp
  · omega

-- A prime whose least odd child is 487 is at least 15583.
theorem R487 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 487 ≤ c') : 15583 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 5 := by
      by_contra hcon
      have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp
  · omega

-- The parent of 5 is 79 and 13 is not in P: impossible.  Every chain is taken at its largest
-- possible weight: 79, 157, 313; 7, 223, 1783; 31, 61, 487; 127.
theorem par5_79_no13 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (h79 : 79 ∈ P) (h13 : 13 ∉ P) : False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h11 : 11 ∉ P := fun h => by
    have := T3 11 h (by norm_num)
    omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))) else
      if p = 5 then 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))) else
      if p = 79 then 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))) else
      if p = 157 then 158 / 157 * (314 / 313 * (2504 / 2502)) else
      if p = 313 then 314 / 313 * (2504 / 2502) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (28528 / 28526))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (28528 / 28526)) else
      if p = 1783 then 1784 / 1783 * (28528 / 28526) else
      if p = 31 then 32 / 31 * (62 / 61 * (488 / 487 * (15584 / 15582))) else
      if p = 61 then 62 / 61 * (488 / 487 * (15584 / 15582)) else
      if p = 487 then 488 / 487 * (15584 / 15582) else
      if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))) := by rw [hβ]; norm_num
  have b157 : β 157 = 158 / 157 * (314 / 313 * (2504 / 2502)) := by rw [hβ]; norm_num
  have b313 : β 313 = 314 / 313 * (2504 / 2502) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (28528 / 28526))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (28528 / 28526)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (28528 / 28526) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 487 * (15584 / 15582))) := by rw [hβ]; norm_num
  have b61 : β 61 = 62 / 61 * (488 / 487 * (15584 / 15582)) := by rw [hβ]; norm_num
  have b487 : β 487 = 488 / 487 * (15584 / 15582) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 157 → c ≠ 313 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 61 → c ≠ 487 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e157 e313 e7 e223 e1783 e31 e61 e487 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e157, if_neg e313, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e61, if_neg e487, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e157 : p = 157
    · subst e157; rw [b157]; norm_num
    by_cases e313 : p = 313
    · subst e313; rw [b313]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [b61]; norm_num
    by_cases e487 : p = 487
    · subst e487; rw [b487]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e79 e157 e313 e7 e223 e1783 e31 e61 e487 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 79 := S2 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      by_cases e : p = 157
      · subst e; rw [b79, b157]; norm_num
      have hge : 631 ≤ p := Q79 (hP p hp).1 hd e
      rw [b79]
      exact step_ge (t := 631) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e157 : c = 157
    · subst e157
      by_cases e : p = 313
      · subst e; rw [b157, b313]; norm_num
      have hge : 5023 ≤ p := R157b (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega
          else hmin c' h1 h2 hcN h3)
        e
      rw [b157]
      exact step_ge (t := 5023) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e313 : c = 313
    · subst e313
      have hge : 2503 ≤ p := R313 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega
          else hmin c' h1 h2 hcN h3)
      rw [b313]
      exact step_ge (t := 2503) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      by_cases e : p = 223
      · subst e; rw [b7, b223]; norm_num
      have hge : 433 ≤ p := Q7c (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h11 (S1 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (fun h => h13 (S1 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        e
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 433) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e223 : c = 223
    · subst e223
      by_cases e : p = 1783
      · subst e; rw [b223, b1783]; norm_num
      have hge : 3567 ≤ p := R223b (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega
          else hmin c' h1 h2 hcN h3)
        e
      rw [b223]
      exact step_ge (t := 3567) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 28527 ≤ p := R1783 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega
          else hmin c' h1 h2 hcN h3)
      rw [b1783]
      exact step_ge (t := 28527) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      by_cases e : p = 61
      · subst e; rw [b31, b61]; norm_num
      have hge : 991 ≤ p := Q31 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        e
      rw [b31]
      exact step_ge (t := 991) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e61 : c = 61
    · subst e61
      by_cases e : p = 487
      · subst e; rw [b61, b487]; norm_num
      have hge : 975 ≤ p := Q61b (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        e
      rw [b61]
      exact step_ge (t := 975) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e487 : c = 487
    · subst e487
      have hge : 15583 ≤ p := R487 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega
          else hmin c' h1 h2 hcN h3)
      rw [b487]
      exact step_ge (t := 15583) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e157 e313 e7 e223 e1783 e31 e61 e487 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

-- Abundancy: a subset A of P and one more element q of P together have product of 1 + 1/p below 2.

theorem par5_cands {p : ℕ} (hp : p.Prime) (hd : 5 ∣ p + 1) (hlt : p < 1592) (hne : p ≠ 19)
    (h3 : ¬ 3 ∣ p + 1) (h25 : ¬ 5 * 5 ∣ p + 1)
    (h11 : ¬ 11 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1) (h23 : ¬ 23 ∣ p + 1) (h37 : ¬ 37 ∣ p + 1) (h41 : ¬ 41 ∣ p + 1) (h43 : ¬ 43 ∣ p + 1) (h71 : ¬ 71 ∣ p + 1) (h73 : ¬ 73 ∣ p + 1) (h79 : ¬ 79 ∣ p + 1) (h83 : ¬ 83 ∣ p + 1) (h101 : ¬ 101 ∣ p + 1) (h107 : ¬ 107 ∣ p + 1) (h113 : ¬ 113 ∣ p + 1) (h149 : ¬ 149 ∣ p + 1) :
    p = 79 ∨ p = 139 ∨ p = 619 ∨ p = 1039 ∨ p = 1279 := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcc : 10 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := hcc
  have hjlt : j < 160 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 10 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

-- The core without 19, for the balance equation (E) with m at least 16 and exceptional primes
-- at least 2100.  Let p₀ be the parent of 5.  Then p₀ = 79, 13 is in P, the elements of P
-- below 342 are exactly 3, 5, 7, 13, 79, and 631 or 1663 is in P.

theorem adm_ge_2100 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ N, 2100 ≤ z := by
  intro z hz
  have hNq : ∀ w ∈ N, (N.card : ℚ) + 3 ≤ w := fun w hw => by exact_mod_cast (hN w hw).2.2
  have h1 : ∀ w ∈ N, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ)) := fun w hw => by
    have := hNq w hw
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)) ≤
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) := by
    have := Finset.prod_le_prod_of_subset_of_one_le (f := fun w : ℕ =>
      ((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) (Finset.singleton_subset_iff.mpr hz)
      (fun w hw => by
        rw [Finset.mem_singleton] at hw
        subst hw
        exact le_trans zero_le_one (h1 w hz))
      (fun w hw _ => h1 w hw)
    rwa [Finset.prod_singleton] at this
  have hc1 : (1 : ℚ) ≤ (N.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
  have hzq := hNq z hz
  have h2 := hle.trans hΛ
  rw [div_le_iff₀ (by linarith)] at h2
  have h3 : (2100 : ℚ) ≤ z := by linarith
  exact_mod_cast h3

-- 17 divides 2^m + 1 when m = 4 mod 8.

theorem exists_balance {n : ℕ} {N : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1) (h2 : 2 ∣ n) :
    ∃ (K K' : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) ∧
      (K ≤ K' ∧
        (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) ∧
      ((2 ^ padicValNat 2 n + 1) * K' * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * K * ∏ p ∈ P, p) ∧
      (∀ q, q ∈ P ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ N) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have E := kernel_balance h h2 hs
  rw [hfac] at E
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
      z.Prime ∧ z ∈ N ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzN,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z →
      c ∈ N := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ N, (N.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hN z hz).2.2
  have hK2 : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := by
    have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
      Finset.prod_nonneg fun z hz => by
        have := hNq z hz
        exact div_nonneg (by linarith) (by linarith)
    have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
          (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) ≤
        ∏ z ∈ N, (1 + 1 / (z : ℚ)) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
        (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
          (fun z _ => by positivity)
          (fun z _ _ => by
            have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
            linarith))
      · positivity
      · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
        have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
        have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
          calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
        have hzpos : (0 : ℚ) < z := by linarith
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
          rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
          linarith
        nlinarith
    calc _ ≤ (∏ z ∈ N, (1 + 1 / (z : ℚ))) * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (N.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 2101 / 2097 := hΛ
  refine ⟨_, _, _, hP, hK, ⟨hK1, hK2⟩, E, fun q => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hq2, hqp, hqn, _⟩, hqN⟩
    exact ⟨hqp, hq2, hqn, hqN⟩
  · rintro ⟨hqp, hq2, hqn, hqN⟩
    exact ⟨⟨hq2, hqp, hqn, hn0⟩, hqN⟩

-- The same for N = S, the set of non-simple odd primes, when S is admissible.
theorem core_setup {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) (h2 : 2 ∣ n) :
    (∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z) ∧ (∀ z ∈ S, 2100 ≤ z) ∧
    ∃ (K K' : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ∣ K → c ∈ S) ∧
      (K ≤ K' ∧
        (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      ((2 ^ padicValNat 2 n + 1) * K' * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * K * ∏ p ∈ P, p) ∧
      (∀ q, q ∈ P ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrN
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hrN ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  exact ⟨hNS, adm_ge_2100 hNS hadm2, exists_balance h hNS hadm2 hs h2⟩

-- In the 5-chain core the 2-adic valuation a satisfies 16 ∣ a and a is not 32 mod 64.
theorem core_forces_thirteen {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm16 : 16 ≤ m)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∉ P)
    {p₀ : ℕ} (hp₀ : p₀ ∈ P) (hd₀ : 5 ∣ p₀ + 1) :
    13 ∈ P := by
  have hm : 10 ≤ m := by omega
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h3 : 3 ∈ P := S1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 5 h5 (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = p₀ := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp p₀ hp₀ hd hd₀
  have n11 : 11 ∉ P := fun h => by
    have := T3 11 h (by norm_num)
    omega
  have n23 : 23 ∉ P := fun h => by
    have := T3 23 h (by norm_num)
    omega
  have n41 : 41 ∉ P := fun h => by
    have := T3 41 h (by norm_num)
    omega
  have n71 : 71 ∉ P := fun h => by
    have := T3 71 h (by norm_num)
    omega
  have n83 : 83 ∉ P := fun h => by
    have := T3 83 h (by norm_num)
    omega
  have n101 : 101 ∉ P := fun h => by
    have := T3 101 h (by norm_num)
    omega
  have n107 : 107 ∉ P := fun h => by
    have := T3 107 h (by norm_num)
    omega
  have n113 : 113 ∉ P := fun h => by
    have := T3 113 h (by norm_num)
    omega
  have n149 : 149 ∉ P := fun h => by
    have := T3 149 h (by norm_num)
    omega
  have n37 : 37 ∉ P := fun h => h19 (S1 19 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 37 h (by norm_num))
  have n43 : 43 ∉ P := fun h => n11 (S1 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 43 h (by norm_num))
  have n73 : 73 ∉ P := fun h => n37 (S1 37 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 73 h (by norm_num))
  have c79 : ¬ 79 ∣ p₀ + 1 := fun h => by
    have h79 := S1 79 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h
    have := T5 79 h79 (by norm_num)
    subst this
    omega
  have hne19 : p₀ ≠ 19 := fun h => h19 (h ▸ hp₀)
  have c3 : ¬ 3 ∣ p₀ + 1 := fun h => by
    have := T3 p₀ hp₀ h
    subst this
    omega
  have cands : p₀ < 1592 → p₀ = 79 ∨ p₀ = 139 ∨ p₀ = 619 ∨ p₀ = 1039 ∨ p₀ = 1279 := fun hlt =>
    par5_cands (hP p₀ hp₀).1 hd₀ hlt hne19 c3
      (S4b 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀)
      (fun h => n11 (S1 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      (fun h => h19 (S1 19 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      (fun h => n23 (S1 23 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      (fun h => n37 (S1 37 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      (fun h => n41 (S1 41 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      (fun h => n43 (S1 43 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      (fun h => n71 (S1 71 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      (fun h => n73 (S1 73 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      c79
      (fun h => n83 (S1 83 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      (fun h => n101 (S1 101 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      (fun h => n107 (S1 107 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      (fun h => n113 (S1 113 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p₀ hp₀ h))
      (fun h => n149 (S1 149 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p₀ hp₀ h))
  have H5 : ∀ t : ℕ, t ≤ p₀ → ∀ p ∈ P, 5 ∣ p + 1 → t ≤ p := fun t ht p hp hd => by
    rw [T5 p hp hd]; exact ht
  have no139 : p₀ ≠ 139 := fun h => par5_139 hP hN hK hKK E hm T3 (h ▸ hp₀)
  have no619 : 13 ∈ P → p₀ ≠ 619 := fun h13 h => by
    subst h
    have h31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 619 hp₀ (by norm_num)
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  have h13 : 13 ∈ P := by
    by_contra h13
    have hlt : p₀ < 415 := by
      by_contra hc
      exact par5_ii hP hN hK hKK E hm T3 (H5 415 (by omega)) h13
    rcases cands (by omega) with h | h | h | h | h
    · exact par5_79_no13 hP hN hK hKK E hm hNb T3 (h ▸ hp₀) h13
    · exact absurd h no139
    · omega
    · omega
    · omega
  exact h13

end OMA.No19Bridge

open OMA.No19Bridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2 hiding H1 H2 main

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2.H1 := by
  refine ⟨0, fun n hn _ S hS hadm1 hadm2 ha h16 h3 h5 h7 h19 hres hparent hsource => ?_⟩
  exfalso
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨hNS, hNb, K, K', P, hP, hK, hKK, E, hmem⟩ := core_setup hn hS hadm1 hadm2 h2
  obtain ⟨p, hp, hpS, hp1, hp79, hp30, hp5, huniq⟩ := hparent
  have hpP : p ∈ P := (hmem p).mpr ⟨Nat.prime_of_mem_primeFactors hp, by omega,
    Nat.dvd_of_mem_primeFactors hp, hpS⟩
  have h13P := core_forces_thirteen hP hNS hK hKK E ha hNb
    ((hmem 5).mpr ⟨by norm_num, by norm_num, h5, big_notMem hNb (by norm_num)⟩)
    ((hmem 7).mpr ⟨by norm_num, by norm_num, h7, big_notMem hNb (by norm_num)⟩)
    (fun hc => h19 ((hmem 19).mp hc).2.2.1) hpP (by simpa [add_comm] using hp5)
  have h13n := ((hmem 13).mp h13P).2.2.1
  have h13f := factorization_eq_one_of_notMem hn.2 hS (by norm_num : Nat.Prime 13)
    (by norm_num) h13n (big_notMem hNb (by norm_num))
  have h7f := factorization_eq_one_of_notMem hn.2 hS (by norm_num : Nat.Prime 7)
    (by norm_num) h7 (big_notMem hNb (by norm_num))
  obtain ⟨z, hz, hz7⟩ := hsource
  have hzm : z ∈ n.primeFactors := by
    obtain ⟨hzp, hz2, hzd⟩ := (hS z).mp hz
    exact Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzd, hn.2.ne'⟩
  have h13m : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h13n, hn.2.ne'⟩
  have h13d : 7 ∣ 1 + 13 ^ n.factorization 13 := by rw [h13f]; norm_num
  obtain ⟨r, hr, hr7, hruniq⟩ := unique_factor_of_simple_prime hn (by norm_num : Nat.Prime 7) (by norm_num) h7f
  have hr13 : r = 13 := by
    by_contra hh
    exact hruniq 13 (Finset.mem_erase.mpr ⟨Ne.symm hh, h13m⟩) h13d
  subst r
  exact hruniq z (Finset.mem_erase.mpr ⟨by have := hNb z hz; omega, hzm⟩) hz7
