import FormalConjectures.ErdosProblems.«1160»

/-!
A reduction of the sum variant that does not go through the classification of finite simple groups.

Write `n = 2 ^ e * q` with `q` odd and `m` the exponent of the bound. The sum is controlled term by term:
the terms with `4 e ≤ 3 m` by H1, H2 and H4 (Higman's upper bound against the lower bound), the top quarter
`3 m < 4 e` by H3.

H1 (two-part bound): `g (2 ^ e * q) ≤ 8 * 2 ^ e * g (2 ^ e) * g q` for odd `q` with `2 ^ e * q < 2 ^ m`, `m` large.
H2 (odd orders): `g q ≤ 2 ^ (b * ((12 b / 19) ^ 2 / 6 + 12 b / 19 + 2))` for odd `q < 2 ^ b`.
H3 (2-group ratio): `g (2 ^ e) * 2 ^ (2e + b + 4 + H(b)) ≤ g (2 ^ (e + b))` when `3 (e + b) < 4 e`, `e + b` large.
H4 (2-group bounds): Higman's upper bound `g (2 ^ e) ≤ 2 ^ (e ^ 3 / 6 + e ^ 2)` and the lower bound
`2 ^ (2 m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (32 m ^ 2)` (Higman's class-2 construction). Both have kernel-checked,
classification-free proofs (a power-commutator code count; rigidity plus a fiber cap), filed as the proof of H4.
-/

open Filter Finset Erdos1160 CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R5


theorem mixed_ineq_higman32 (e b A : ℕ) (hA : 19 * A ≤ 12 * b) (he : 4 * e ≤ 3 * (e + b))
    (hm : 100000 ≤ e + b) :
    27 * (4 + e + (e + b)) + 27 * ((e + b) ^ 2 / 8) + 27 * (e ^ 3 / 6 + e ^ 2) +
      27 * b * (A ^ 2 / 6 + A + 2) + 32 * (e + b) ^ 2 < 2 * (e + b) ^ 3 := by
  have hd : 6 * (A ^ 2 / 6) ≤ A ^ 2 := Nat.mul_div_le _ _
  have hd3 : 6 * (e ^ 3 / 6) ≤ e ^ 3 := Nat.mul_div_le _ _
  have hd8 : 8 * ((e + b) ^ 2 / 8) ≤ (e + b) ^ 2 := Nat.mul_div_le _ _
  have hA2 : 361 * A ^ 2 ≤ 144 * b ^ 2 := by nlinarith
  have heb : e ≤ 3 * b := by omega
  -- cubic core: 9747 e³ + 3888 b³ ≤ 4200 (e+b)³ when e ≤ 3b
  have hcore : 9747 * e ^ 3 + 3888 * b ^ 3 ≤ 4200 * (e + b) ^ 3 := by
    nlinarith [Nat.mul_le_mul_left (e * e) heb, Nat.mul_le_mul_left (e * b) heb,
      Nat.zero_le (e * b * b), Nat.zero_le (b * b * b), Nat.zero_le (e * e * b),
      Nat.mul_le_mul_left (b * b) heb]
  have hAb : A ≤ b := by omega
  have hm2 : 100000 * (e + b) ^ 2 ≤ (e + b) ^ 3 := by
    nlinarith [Nat.mul_le_mul_left ((e + b) ^ 2) hm]
  have hbm : b ≤ e + b := Nat.le_add_left _ _
  have hem : e ≤ e + b := Nat.le_add_right _ _
  nlinarith [Nat.mul_le_mul_left b hA2, Nat.mul_le_mul_left b hAb, Nat.mul_le_mul_left b hd,
    Nat.pow_le_pow_left hem 2, Nat.pow_le_pow_left hbm 2, Nat.mul_le_mul_left (e + b) hm,
    Nat.mul_le_mul_left b (Nat.pow_le_pow_left hbm 2)]


/-- ONE MIXED TERM with Higman's bound replacing L4 (valid for 4e ≤ 3m). -/
theorem mixed_term_higman32 (e b A gn g2e gq gm : ℕ) (hA : 19 * A ≤ 12 * b)
    (he : 4 * e ≤ 3 * (e + b)) (hm : 100000 ≤ e + b)
    (hL1 : gn ≤ 2 ^ ((e + b) ^ 2 / 8) * (8 * 2 ^ e * g2e * gq))
    (hH : g2e ≤ 2 ^ (e ^ 3 / 6 + e ^ 2))
    (hodd : gq ≤ 2 ^ (b * (A ^ 2 / 6 + A + 2)))
    (hlow : 2 ^ (2 * (e + b) ^ 3) ≤ gm ^ 27 * 2 ^ (32 * (e + b) ^ 2)) :
    2 ^ (e + b + 1) * gn < gm := by
  by_contra hc
  push_neg at hc
  have key := mixed_ineq_higman32 e b A hA he hm
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  have hgn : (2 ^ (e + b + 1) * gn) ^ 27 ≤
      2 ^ (27 * (4 + e + (e + b)) + 27 * ((e + b) ^ 2 / 8)) * g2e ^ 27 * gq ^ 27 := by
    calc (2 ^ (e + b + 1) * gn) ^ 27
        ≤ (2 ^ (e + b + 1) * (2 ^ ((e + b) ^ 2 / 8) * (8 * 2 ^ e * g2e * gq))) ^ 27 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hL1) _
      _ = 2 ^ (27 * (4 + e + (e + b)) + 27 * ((e + b) ^ 2 / 8)) * g2e ^ 27 * gq ^ 27 := by
          rw [h8]; ring_nf
  have hq27 : gq ^ 27 ≤ 2 ^ (27 * (b * (A ^ 2 / 6 + A + 2))) := by
    rw [mul_comm 27, pow_mul]; exact Nat.pow_le_pow_left hodd _
  have h227 : g2e ^ 27 ≤ 2 ^ (27 * (e ^ 3 / 6 + e ^ 2)) := by
    rw [mul_comm 27, pow_mul]; exact Nat.pow_le_pow_left hH _
  have hchain : 2 ^ (2 * (e + b) ^ 3) ≤
      2 ^ (27 * (4 + e + (e + b)) + 27 * ((e + b) ^ 2 / 8) + 27 * (e ^ 3 / 6 + e ^ 2) +
        27 * (b * (A ^ 2 / 6 + A + 2)) + 32 * (e + b) ^ 2) := by
    calc 2 ^ (2 * (e + b) ^ 3)
        ≤ gm ^ 27 * 2 ^ (32 * (e + b) ^ 2) := hlow
      _ ≤ (2 ^ (e + b + 1) * gn) ^ 27 * 2 ^ (32 * (e + b) ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
      _ ≤ 2 ^ (27 * (4 + e + (e + b)) + 27 * ((e + b) ^ 2 / 8)) * g2e ^ 27 * gq ^ 27 *
            2 ^ (32 * (e + b) ^ 2) := Nat.mul_le_mul_right _ hgn
      _ ≤ 2 ^ (27 * (4 + e + (e + b)) + 27 * ((e + b) ^ 2 / 8)) * 2 ^ (27 * (e ^ 3 / 6 + e ^ 2)) *
            2 ^ (27 * (b * (A ^ 2 / 6 + A + 2))) * 2 ^ (32 * (e + b) ^ 2) := by gcongr
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hchain
  have hb27 : 27 * (b * (A ^ 2 / 6 + A + 2)) = 27 * b * (A ^ 2 / 6 + A + 2) := by ring
  omega

/-- The sum from a relaxed two-part bound, the odd-order bound, the 2-group bounds and the top-quarter terms. -/
theorem close_v2
    (hHig : (∀ e : ℕ, g (2 ^ e) ≤ 2 ^ (e ^ 3 / 6 + e * e)) ∧
      ∀ m : ℕ, 3 ≤ m → 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (32 * m ^ 2))
    (hL1 : ∀ e q m : ℕ, 100000 ≤ m → Odd q → 2 ^ e * q < 2 ^ m →
      g (2 ^ e * q) ≤ 2 ^ (m ^ 2 / 8) * (8 * 2 ^ e * g (2 ^ e) * g q))
    (hodd : ∀ q b : ℕ, Odd q → q < 2 ^ b →
      g q ≤ 2 ^ (b * ((12 * b / 19) ^ 2 / 6 + 12 * b / 19 + 2)))
    (hTop : ∀ e q m : ℕ, 100000 ≤ m → Odd q → 2 ^ e * q < 2 ^ m → 3 * m < 4 * e →
      2 ^ (m + 1) * g (2 ^ e * q) ≤ g (2 ^ m)) :
    ∀ᶠ m : ℕ in Filter.atTop, ∑ n ∈ Finset.Ico 1 (2 ^ m), g n ≤ g (2 ^ m) := by
  filter_upwards [Filter.eventually_ge_atTop 100000] with m hm
  have hterm : ∀ n ∈ Finset.Ico 1 (2 ^ m), 2 ^ (m + 1) * g n ≤ g (2 ^ m) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    obtain ⟨e, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
    have hq1 : 1 ≤ q := hq.pos
    have he : e < m := by
      by_contra h
      push_neg at h
      have : 2 ^ m ≤ 2 ^ e * q :=
        (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.le_mul_of_pos_right _ hq1)
      omega
    set b := m - e with hbdef
    have hmb : m = e + b := by omega
    have hqb : q < 2 ^ b := by
      have h1 : 2 ^ e * q < 2 ^ e * 2 ^ b := by rw [← pow_add, ← hmb]; exact hn.2
      exact Nat.lt_of_mul_lt_mul_left h1
    have hA19 : 19 * (12 * b / 19) ≤ 12 * b := by have := Nat.div_mul_le_self (12 * b) 19; omega
    rcases Nat.lt_or_ge (3 * m) (4 * e) with htop | hlow
    · exact hTop e q m hm hq hn.2 htop
    · have hH : g (2 ^ e) ≤ 2 ^ (e ^ 3 / 6 + e ^ 2) := by
        have := hHig.1 e
        rwa [show e * e = e ^ 2 by ring] at this
      have := mixed_term_higman32 e b (12 * b / 19) (g (2 ^ e * q)) (g (2 ^ e)) (g q) (g (2 ^ m))
        hA19 (by omega) (by omega) (by rw [← hmb]; exact hL1 e q m hm hq hn.2) hH (hodd q b hq hqb)
        (by rw [← hmb]; exact hHig.2 m (by omega))
      rw [← hmb] at this
      exact this.le
  have hsum : 2 ^ (m + 1) * ∑ n ∈ Finset.Ico 1 (2 ^ m), g n ≤ 2 ^ m * g (2 ^ m) := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ Finset.Ico 1 (2 ^ m), 2 ^ (m + 1) * g n
        ≤ ∑ _n ∈ Finset.Ico 1 (2 ^ m), g (2 ^ m) := Finset.sum_le_sum hterm
      _ = (2 ^ m - 1) * g (2 ^ m) := by simp
      _ ≤ 2 ^ m * g (2 ^ m) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hpos : 0 < 2 ^ m := by positivity
  rw [pow_succ, mul_comm (2 ^ m) 2, mul_assoc] at hsum
  have h2 : 2 ^ m * (2 * ∑ n ∈ Finset.Ico 1 (2 ^ m), g n) ≤ 2 ^ m * g (2 ^ m) := by linarith
  have h3 := Nat.le_of_mul_le_mul_left h2 hpos
  omega

/-- The top quarter from the 2-group ratio: g(2^e) · 2^(2e+b+4+H(b)) ≤ g(2^(e+b)) when 3(e+b) < 4e. -/
theorem close_v6
    (hHig : (∀ e : ℕ, g (2 ^ e) ≤ 2 ^ (e ^ 3 / 6 + e * e)) ∧
      ∀ m : ℕ, 3 ≤ m → 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (32 * m ^ 2))
    (hL1 : ∀ e q m : ℕ, 100000 ≤ m → Odd q → 2 ^ e * q < 2 ^ m → g (2 ^ e * q) ≤ 8 * 2 ^ e * g (2 ^ e) * g q)
    (hodd : ∀ q b : ℕ, Odd q → q < 2 ^ b →
      g q ≤ 2 ^ (b * ((12 * b / 19) ^ 2 / 6 + 12 * b / 19 + 2)))
    (hRatio : ∀ e b : ℕ, 1 ≤ b → 100000 ≤ e + b → 3 * (e + b) < 4 * e →
      g (2 ^ e) * 2 ^ (2 * e + b + 4 + b * ((12 * b / 19) ^ 2 / 6 + 12 * b / 19 + 2)) ≤ g (2 ^ (e + b))) :
    ∀ᶠ m : ℕ in Filter.atTop, ∑ n ∈ Finset.Ico 1 (2 ^ m), g n ≤ g (2 ^ m) := by
  apply close_v2 hHig
  · intro e q m hm0 hq hlt
    calc g (2 ^ e * q) ≤ 8 * 2 ^ e * g (2 ^ e) * g q := hL1 e q m hm0 hq hlt
      _ ≤ 2 ^ (m ^ 2 / 8) * (8 * 2 ^ e * g (2 ^ e) * g q) :=
        Nat.le_mul_of_pos_left _ (by positivity)
  · exact hodd
  · intro e q m hm0 hq hlt htop
    have he : e < m := by
      by_contra h; push_neg at h
      have : 2 ^ m ≤ 2 ^ e * q :=
        (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.le_mul_of_pos_right _ hq.pos)
      omega
    set b := m - e with hb
    have hmb : m = e + b := by omega
    have hqb : q < 2 ^ b := by
      have h1 : 2 ^ e * q < 2 ^ e * 2 ^ b := by rw [← pow_add, ← hmb]; exact hlt
      exact Nat.lt_of_mul_lt_mul_left h1
    set H := b * ((12 * b / 19) ^ 2 / 6 + 12 * b / 19 + 2)
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · rw [h0, pow_zero] at hqb
        have : q = 0 := by omega
        rw [this] at hq; exact absurd hq (by decide)
      · exact h0
    have hR := hRatio e b hb1 (by omega) (by rw [← hmb]; exact htop)
    rw [← hmb] at hR
    calc 2 ^ (m + 1) * g (2 ^ e * q)
        ≤ 2 ^ (m + 1) * (8 * 2 ^ e * g (2 ^ e) * 2 ^ H) := by
          gcongr; exact (hL1 e q m hm0 hq hlt).trans (Nat.mul_le_mul_left _ (hodd q b hq hqb))
      _ = g (2 ^ e) * 2 ^ (2 * e + b + 4 + H) := by
          rw [hmb, show (8 : ℕ) = 2 ^ 3 by norm_num]; ring_nf
      _ ≤ g (2 ^ m) := hR




/-- Two-part bound: the 2-part and the odd part of an order contribute at most multiplicatively. -/
def H1 : Prop :=
  ∀ e q m : ℕ, 100000 ≤ m → Odd q → 2 ^ e * q < 2 ^ m →
    g (2 ^ e * q) ≤ 8 * 2 ^ e * g (2 ^ e) * g q

/-- Odd orders below `2 ^ b` have at most `2 ^ (b * ((12 b / 19) ^ 2 / 6 + 12 b / 19 + 2))` groups. -/
def H2 : Prop :=
  ∀ q b : ℕ, Odd q → q < 2 ^ b →
    g q ≤ 2 ^ (b * ((12 * b / 19) ^ 2 / 6 + 12 * b / 19 + 2))

/-- 2-group ratio on the top quarter: `g (2 ^ (e + b))` beats `g (2 ^ e)` by the odd-part budget. -/
def H3 : Prop :=
  ∀ e b : ℕ, 1 ≤ b → 100000 ≤ e + b → 3 * (e + b) < 4 * e →
    g (2 ^ e) * 2 ^ (2 * e + b + 4 + b * ((12 * b / 19) ^ 2 / 6 + 12 * b / 19 + 2)) ≤ g (2 ^ (e + b))

/-- 2-group bounds: Higman's upper bound and the class-2 lower bound. -/
def H4 : Prop :=
  (∀ e : ℕ, g (2 ^ e) ≤ 2 ^ (e ^ 3 / 6 + e * e)) ∧
    ∀ m : ℕ, 3 ≤ m → 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (32 * m ^ 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos1160.erdos_1160.variants.sum := by
  intro h1 h2 h3 h4
  exact close_v6 h4 h1 h2 h3

end OMA.R_Erdos1160_erdos_1160_variants_sum_R5
