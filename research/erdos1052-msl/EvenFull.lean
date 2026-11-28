import FormalConjectures.ErdosProblems.«1052»
import Mathlib
namespace MSLAbundance
open Finset

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩


theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity

theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h


theorem master_gen {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpath hfac

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

theorem two_pow_mul_pow_of_odd_primes_eq {M z : ℕ} (hM : M ≠ 0)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ M → c = z) : ∃ k j, M = 2 ^ k * z ^ j := by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self M 2
  have hu0 : M / 2 ^ M.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hM).ne'
  have hodd : ¬ 2 ∣ M / 2 ^ M.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hM
  have hu := Nat.eq_prime_pow_of_unique_prime_dvd (p := z) hu0 (fun {d} hd hdd =>
    h d hd (fun h2 => hodd (h2 ▸ hdd)) (hdd.trans (Nat.ordCompl_dvd M 2)))
  exact ⟨M.factorization 2, _, by rw [← hu]; exact hmul.symm⟩

theorem three_dvd_two_pow_add_one {m : ℕ} (hm : m % 2 = 1) : 3 ∣ 2 ^ m + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.mpr hm)
  rwa [one_pow] at h


theorem one_le_fact3 {x : ℕ} (hx : x ≠ 0) (h : 3 ∣ x) : 1 ≤ x.factorization 3 :=
  Nat.prime_three.factorization_pos_of_dvd hx h

theorem two_le_fact3 {x : ℕ} (hx : x ≠ 0) (h : 9 ∣ x) : 2 ≤ x.factorization 3 := by
  have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
  rw [h9] at h
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hx).mp h


theorem zleaf_form {q z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ))
    (hnm : ¬ ∃ k, q + 1 = 2 ^ k) : ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := z) (by omega)
    (fun c hc hc2 hcd => Finset.mem_singleton.mp (hleaf c hc hc2 hcd))
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h' | h'
    · exact absurd h' hq2
    · exact h'
  have hzodd : z % 2 = 1 := by
    rcases hz.eq_two_or_odd with h' | h'
    · exact absurd h' hz2
    · exact h'
  refine ⟨k, j, ?_, ?_, hkj⟩
  · by_contra hk
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hkj
    have : (z ^ j) % 2 = 1 := by
      simp [Nat.pow_mod, hzodd]
    omega
  · by_contra hj
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    exact hnm ⟨k, hkj⟩

theorem prime_dvd_prime_pow {z e : ℕ} (hz : z.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
  fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp
    (hc.dvd_of_dvd_pow hd))


end MSLAbundance
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace MSLAbundance
open Finset
def B (q : ℕ) : ℚ := ((q : ℚ)+1)/((q : ℚ)-1)
def beta (q : ℕ) : ℚ :=
  if q=5 then 659/500 else if q=19 then 549/500 else if q=37 then 1043/1000 else if q=73 then 2031/2000 else if q=1021 then 2003/2000 else if q=23 then 211/200 else if q=137 then 1011/1000 else if q=47 then 1027/1000 else if q=281 then 2011/2000 else if q=31 then 263/250 else if q=61 then 1019/1000 else if q=487 then 401/400 else if q=127 then 101/100 else if q=761 then 501/500 else if q=53 then 411/400 else if q=211 then 126/125 else if q=421 then 1003/1000 else if q=71 then 2039/2000 else if q=283 then 201/200 else B q

theorem beta_bounds {q : ℕ} (hq : 2 ≤ q) :
    1 + 1/(q:ℚ) ≤ beta q ∧ beta q ≤ B q := by
  by_cases h5 : q=5
  · subst q; norm_num [beta,B]
  by_cases h19 : q=19
  · subst q; norm_num [beta,B]
  by_cases h37 : q=37
  · subst q; norm_num [beta,B]
  by_cases h73 : q=73
  · subst q; norm_num [beta,B]
  by_cases h1021 : q=1021
  · subst q; norm_num [beta,B]
  by_cases h23 : q=23
  · subst q; norm_num [beta,B]
  by_cases h137 : q=137
  · subst q; norm_num [beta,B]
  by_cases h47 : q=47
  · subst q; norm_num [beta,B]
  by_cases h281 : q=281
  · subst q; norm_num [beta,B]
  by_cases h31 : q=31
  · subst q; norm_num [beta,B]
  by_cases h61 : q=61
  · subst q; norm_num [beta,B]
  by_cases h487 : q=487
  · subst q; norm_num [beta,B]
  by_cases h127 : q=127
  · subst q; norm_num [beta,B]
  by_cases h761 : q=761
  · subst q; norm_num [beta,B]
  by_cases h53 : q=53
  · subst q; norm_num [beta,B]
  by_cases h211 : q=211
  · subst q; norm_num [beta,B]
  by_cases h421 : q=421
  · subst q; norm_num [beta,B]
  by_cases h71 : q=71
  · subst q; norm_num [beta,B]
  by_cases h283 : q=283
  · subst q; norm_num [beta,B]
  simp only [beta,h5,h19,h37,h73,h1021,h23,h137,h47,h281,h31,h61,h487,h127,h761,h53,h211,h421,h71,h283,if_false]
  exact ⟨one_add_le_B hq,le_rfl⟩

theorem beta_pos {q : ℕ} (hq : 2 ≤ q) : 0 < beta q := by
  have h := (beta_bounds hq).1
  have : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
  linarith

theorem beta_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hd : q ∣ p+1)
    (hs : beta q ≠ B q) :
    (1+1/(q:ℚ))*beta p ≤ beta q := by
  have hb := (beta_bounds hp.two_le).2
  have ho' := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  by_cases h5 : q=5
  · subst q
    by_cases hsmall : p < 22
    · obtain ⟨t,ht⟩ := hd
      have he : p = 9 ∨ p = 19 := by omega
      rcases he with he | he
      · exact False.elim ((by norm_num : ¬ Nat.Prime 9) (he ▸ hp))
      · rw [he]; norm_num [beta,B]
    · have hge : 22 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(5:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 22) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h19 : q=19
  · subst q
    by_cases hsmall : p < 48
    · obtain ⟨t,ht⟩ := hd
      have he : p = 37 := by omega
      rw [he]; norm_num [beta,B]
    · have hge : 48 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(19:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 48) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h37 : q=37
  · subst q
    by_cases hsmall : p < 130
    · obtain ⟨t,ht⟩ := hd
      have he : p = 73 := by omega
      rw [he]; norm_num [beta,B]
    · have hge : 130 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(37:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 130) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h73 : q=73
  · subst q
    by_cases hsmall : p < 1127
    · obtain ⟨t,ht⟩ := hd
      have he : p = 145 ∨ p = 291 ∨ p = 437 ∨ p = 583 ∨ p = 729 ∨ p = 875 ∨ p = 1021 := by omega
      rcases he with he | he | he | he | he | he | he
      · exact False.elim ((by norm_num : ¬ Nat.Prime 145) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 291) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 437) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 583) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 729) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 875) (he ▸ hp))
      · rw [he]; norm_num [beta,B]
    · have hge : 1127 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(73:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 1127) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h1021 : q=1021
  · subst q
    by_cases hsmall : p < 3847
    · obtain ⟨t,ht⟩ := hd
      have he : p = 2041 := by omega
      exact False.elim ((by norm_num : ¬ Nat.Prime 2041) (he ▸ hp))
    · have hge : 3847 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(1021:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 3847) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h23 : q=23
  · subst q
    by_cases hsmall : p < 183
    · obtain ⟨t,ht⟩ := hd
      have he : p = 45 ∨ p = 91 ∨ p = 137 := by omega
      rcases he with he | he | he
      · exact False.elim ((by norm_num : ¬ Nat.Prime 45) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 91) (he ▸ hp))
      · rw [he]; norm_num [beta,B]
    · have hge : 183 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(23:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 183) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h137 : q=137
  · subst q
    by_cases hsmall : p < 546
    · obtain ⟨t,ht⟩ := hd
      have he : p = 273 := by omega
      exact False.elim ((by norm_num : ¬ Nat.Prime 273) (he ▸ hp))
    · have hge : 546 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(137:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 546) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h47 : q=47
  · subst q
    by_cases hsmall : p < 358
    · obtain ⟨t,ht⟩ := hd
      have he : p = 93 ∨ p = 187 ∨ p = 281 := by omega
      rcases he with he | he | he
      · exact False.elim ((by norm_num : ¬ Nat.Prime 93) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 187) (he ▸ hp))
      · rw [he]; norm_num [beta,B]
    · have hge : 358 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(47:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 358) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h281 : q=281
  · subst q
    by_cases hsmall : p < 1035
    · obtain ⟨t,ht⟩ := hd
      have he : p = 561 := by omega
      exact False.elim ((by norm_num : ¬ Nat.Prime 561) (he ▸ hp))
    · have hge : 1035 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(281:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 1035) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h31 : q=31
  · subst q
    by_cases hsmall : p < 106
    · obtain ⟨t,ht⟩ := hd
      have he : p = 61 := by omega
      rw [he]; norm_num [beta,B]
    · have hge : 106 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(31:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 106) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h61 : q=61
  · subst q
    by_cases hsmall : p < 781
    · obtain ⟨t,ht⟩ := hd
      have he : p = 121 ∨ p = 243 ∨ p = 365 ∨ p = 487 ∨ p = 609 ∨ p = 731 := by omega
      rcases he with he | he | he | he | he | he
      · exact False.elim ((by norm_num : ¬ Nat.Prime 121) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 243) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 365) (he ▸ hp))
      · rw [he]; norm_num [beta,B]
      · exact False.elim ((by norm_num : ¬ Nat.Prime 609) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 731) (he ▸ hp))
    · have hge : 781 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(61:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 781) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h487 : q=487
  · subst q
    by_cases hsmall : p < 4489
    · obtain ⟨t,ht⟩ := hd
      have he : p = 973 ∨ p = 1947 ∨ p = 2921 ∨ p = 3895 := by omega
      rcases he with he | he | he | he
      · exact False.elim ((by norm_num : ¬ Nat.Prime 973) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 1947) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 2921) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 3895) (he ▸ hp))
    · have hge : 4489 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(487:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 4489) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h127 : q=127
  · subst q
    by_cases hsmall : p < 950
    · obtain ⟨t,ht⟩ := hd
      have he : p = 253 ∨ p = 507 ∨ p = 761 := by omega
      rcases he with he | he | he
      · exact False.elim ((by norm_num : ¬ Nat.Prime 253) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 507) (he ▸ hp))
      · rw [he]; norm_num [beta,B]
    · have hge : 950 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(127:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 950) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h761 : q=761
  · subst q
    by_cases hsmall : p < 2921
    · obtain ⟨t,ht⟩ := hd
      have he : p = 1521 := by omega
      exact False.elim ((by norm_num : ¬ Nat.Prime 1521) (he ▸ hp))
    · have hge : 2921 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(761:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 2921) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h53 : q=53
  · subst q
    by_cases hsmall : p < 238
    · obtain ⟨t,ht⟩ := hd
      have he : p = 105 ∨ p = 211 := by omega
      rcases he with he | he
      · exact False.elim ((by norm_num : ¬ Nat.Prime 105) (he ▸ hp))
      · rw [he]; norm_num [beta,B]
    · have hge : 238 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(53:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 238) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h211 : q=211
  · subst q
    by_cases hsmall : p < 618
    · obtain ⟨t,ht⟩ := hd
      have he : p = 421 := by omega
      rw [he]; norm_num [beta,B]
    · have hge : 618 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(211:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 618) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h421 : q=421
  · subst q
    by_cases hsmall : p < 3211
    · obtain ⟨t,ht⟩ := hd
      have he : p = 841 ∨ p = 1683 ∨ p = 2525 := by omega
      rcases he with he | he | he
      · exact False.elim ((by norm_num : ¬ Nat.Prime 841) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 1683) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 2525) (he ▸ hp))
    · have hge : 3211 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(421:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 3211) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h71 : q=71
  · subst q
    by_cases hsmall : p < 376
    · obtain ⟨t,ht⟩ := hd
      have he : p = 141 ∨ p = 283 := by omega
      rcases he with he | he
      · exact False.elim ((by norm_num : ¬ Nat.Prime 141) (he ▸ hp))
      · rw [he]; norm_num [beta,B]
    · have hge : 376 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(71:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 376) hge) hnon)).trans (by norm_num [beta,B])
  by_cases h283 : q=283
  · subst q
    by_cases hsmall : p < 1370
    · obtain ⟨t,ht⟩ := hd
      have he : p = 565 ∨ p = 1131 := by omega
      rcases he with he | he
      · exact False.elim ((by norm_num : ¬ Nat.Prime 565) (he ▸ hp))
      · exact False.elim ((by norm_num : ¬ Nat.Prime 1131) (he ▸ hp))
    · have hge : 1370 ≤ p := by omega
      have hnon : (0:ℚ) ≤ 1+1/(283:ℚ) := by positivity
      exact ((mul_le_mul_of_nonneg_left hb hnon).trans
        (mul_le_mul_of_nonneg_left (B_anti (by norm_num : 2 ≤ 1370) hge) hnon)).trans (by norm_num [beta,B])
  exact (hs (by simp [beta,h5,h19,h37,h73,h1021,h23,h137,h47,h281,h31,h61,h487,h127,h761,h53,h211,h421,h71,h283])).elim

end MSLAbundance
namespace MSLAbundance
open Finset

def C : ℚ := 96/95
def extra (q : ℕ) : ℚ :=
  if q=5 then (659/500)/C else if q=23 then (211/200)/C
  else if q=47 then (1027/1000)/C else 1

theorem extra_ge (q : ℕ) : 1 ≤ extra q := by
  unfold extra
  split_ifs <;> norm_num [C]

theorem fac3_form {q k j : ℕ} (h : q+1=2^k*3^j) :
    (q+1).factorization 3 = j := by
  rw [h, Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow]
  simp

theorem leaf_weight {q : ℕ} (hp : q.Prime) (h2 : q ≠ 2) (h11 : q ≠ 11)
    (h17 : q ≠ 17) (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({3}:Finset ℕ))
    (hnm : ¬ ∃ k, q+1=2^k) :
    beta q ≤ C^((q+1).factorization 3)*extra q := by
  obtain ⟨k,j,hk,hj,hform⟩ := zleaf_form Nat.prime_three (by decide) hp h2 hleaf hnm
  rw [fac3_form hform]
  by_cases hbig : 191 ≤ q
  · have hb := (beta_bounds hp.two_le).2
    have hB := B_anti (by norm_num : 2 ≤ 191) hbig
    have hC : (1:ℚ) ≤ C := by norm_num [C]
    have hpow : C ≤ C^j := by simpa using pow_le_pow_right₀ hC hj
    exact hb.trans (hB.trans ((by norm_num [C,B] : B 191 ≤ C).trans
      (hpow.trans (le_mul_of_one_le_right (by positivity : 0 ≤ C^j) (extra_ge q)))))
  have hk7 : k ≤ 8 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ k by omega)
    have hg : 2^k ≤ 2^k*3^j := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hj4 : j ≤ 4 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show 5 ≤ j by omega)
    have hg : 3^j ≤ 2^k*3^j := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hq : q=2^k*3^j-1 := by omega
  subst q
  interval_cases k <;> interval_cases j <;>
    (try norm_num at hbig) <;> (try norm_num at hp) <;> (try norm_num at h2) <;> (try norm_num at h11) <;> (try norm_num at h17) <;> norm_num [beta,B,C,extra]

theorem extra_product (L : Finset ℕ) :
    ∏ q ∈ L, extra q ≤ ((659/500:ℚ)/C)*((211/200:ℚ)/C)*((1027/1000:ℚ)/C) := by
  let A : Finset ℕ := {5,23,47}
  have he : ∏ q ∈ L.filter (fun q => q ∈ A), extra q = ∏ q ∈ L, extra q := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro q hq hn
    have hna : q ∉ A := fun ha => hn (Finset.mem_filter.mpr ⟨hq,ha⟩)
    simp only [A,Finset.mem_insert,Finset.mem_singleton,not_or] at hna
    simp [extra,hna.1,hna.2.1,hna.2.2]
  rw [← he]
  have hsub : L.filter (fun q => q ∈ A) ⊆ A := fun q hq => (Finset.mem_filter.mp hq).2
  have hb := Finset.prod_le_prod_of_subset_of_one_le (f:=extra) hsub
    (fun q hq => (le_trans (by norm_num : (0:ℚ) ≤ 1) (extra_ge q)))
    (fun q hq _ => extra_ge q)
  refine hb.trans ?_
  norm_num [A,extra,C]

theorem nonmersenne_bound {L : Finset ℕ}
    (hP : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 11 ∧ q ≠ 17)
    (hL : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({3}:Finset ℕ))
    (hnm : ∀ q ∈ L, ¬ ∃ k, q+1=2^k)
    (hbud : ∑ q ∈ L, (q+1).factorization 3 ≤ 8) :
    ∏ q ∈ L, beta q ≤ C^8*((659/500:ℚ)/C)*((211/200:ℚ)/C)*((1027/1000:ℚ)/C) := by
  calc
    _ ≤ ∏ q ∈ L, C^((q+1).factorization 3)*extra q :=
      Finset.prod_le_prod (fun q hq => (beta_pos (hP q hq).1.two_le).le)
        (fun q hq => leaf_weight (hP q hq).1 (hP q hq).2.1 (hP q hq).2.2.1 (hP q hq).2.2.2 (hL q hq) (hnm q hq))
    _ = C^(∑ q ∈ L, (q+1).factorization 3)*(∏ q ∈ L, extra q) := by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    _ ≤ C^8*(((659/500:ℚ)/C)*((211/200:ℚ)/C)*((1027/1000:ℚ)/C)) := by
      apply mul_le_mul
      · exact pow_le_pow_right₀ (by norm_num [C]) hbud
      · exact extra_product L
      · exact Finset.prod_nonneg fun q _ => (le_trans (by norm_num : (0:ℚ) ≤ 1) (extra_ge q))
      · exact pow_nonneg (by norm_num [C]) _
    _ = _ := by ring

#print axioms nonmersenne_bound
end MSLAbundance
namespace MSLAbundance
open Finset

theorem stripped_budget {m : ℕ} {Q : Finset ℕ}
    (hP : ∀ p ∈ Q, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ Q)
    (E : (2^m+1)*8192*(∏ p ∈ Q,(p+1)) = 2^(m+1)*6561*(∏ p ∈ Q,p)) :
    ∑ p ∈ Q,(p+1).factorization 3 ≤ 8 := by
  have hsum : (∏ p ∈ Q,p).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    obtain ⟨p,hp,hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hd
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hpd ▸ hp)
  have hQ0 : (∏ p ∈ Q,p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hQ1 : (∏ p ∈ Q,(p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by omega
  have hseed : (2^m+1:ℕ) ≠ 0 := by positivity
  have htwo : (2^(m+1):ℕ) ≠ 0 := by positivity
  have h := congrArg (fun z : ℕ => z.factorization 3) E
  rw [Nat.factorization_mul (mul_ne_zero hseed (by decide)) hQ1,
      Nat.factorization_mul hseed (by decide),
      Nat.factorization_mul (mul_ne_zero htwo (by decide)) hQ0,
      Nat.factorization_mul htwo (by decide)] at h
  simp only [Finsupp.add_apply, hsum] at h
  rw [Nat.factorization_prod (fun p hp => by omega),Finsupp.finsetSum_apply] at h
  rw [Nat.prime_two.factorization_pow] at h
  have h8192 : (8192:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h6561 : (6561:ℕ).factorization 3 = 8 := by
    change (3^8:ℕ).factorization 3 = 8
    rw [Nat.prime_three.factorization_pow]
    simp
  rw [h8192,h6561] at h
  simp at h
  omega

theorem stripped_impossible {m : ℕ} {Q : Finset ℕ}
    (hP : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ Q) (h7 : 7 ∉ Q) (h11 : 11 ∉ Q) (h17 : 17 ∉ Q)
    (hm20 : 20 ≤ m)
    (E : (2^m+1)*8192*(∏ p ∈ Q,(p+1)) = 2^(m+1)*6561*(∏ p ∈ Q,p)) : False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 6561 → c ∈ ({3}:Finset ℕ) := by
    intro c hc hd
    exact prime_dvd_prime_pow (by decide : Nat.Prime 3) c hc (show c ∣ 3^8 from hd)
  obtain ⟨L,hL,hform,hbal⟩ := master_gen hP hK (by decide) E beta
    (fun p hp => beta_bounds (hP p hp).1.two_le)
    (fun p hp c hc hd _ hs => beta_step (hP p hp).1 (hP c hc).1 (hP p hp).2
      hd hs)
  let M := L.filter (fun q => ∃ k, q+1=2^k)
  let T := L.filter (fun q => ¬ ∃ k, q+1=2^k)
  let gamma := fun q : ℕ => if q=3 ∨ q=7 then (1:ℚ) else beta q
  have hM : ∀ q ∈ M, q ∈ Q := fun q hq => hL (Finset.mem_filter.mp hq).1
  have hT : ∀ q ∈ T, q ∈ Q := fun q hq => hL (Finset.mem_filter.mp hq).1
  have hgamma : ∀ q ∈ M, gamma q=beta q := fun q hq => by
    have hq3 : q ≠ 3 := fun h => h3 (h ▸ hM q hq)
    have hq7 : q ≠ 7 := fun h => h7 (h ▸ hM q hq)
    simp [gamma,hq3,hq7]
  have hMB := mersenne_bound gamma M
    (fun q hq => (hP q (hM q hq)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => by rw [hgamma q hq]; exact ⟨beta_pos (hP q (hM q hq)).1.two_le,(beta_bounds (hP q (hM q hq)).1.two_le).2⟩)
    (by norm_num [gamma,beta,B])
  have hMbound : ∏ q ∈ M,beta q ≤ (263/250:ℚ)*(101/100)*(2048/2047) := by
    have hprod : ∏ q ∈ M,gamma q = ∏ q ∈ M,beta q := Finset.prod_congr rfl hgamma
    rw [hprod] at hMB
    exact hMB.trans (by norm_num [gamma,beta,B])
  have hbud : ∑ q ∈ T,(q+1).factorization 3 ≤ 8 :=
    (Finset.sum_le_sum_of_subset (show T ⊆ Q from hT)).trans (stripped_budget hP h3 E)
  have hTB := nonmersenne_bound
    (fun q hq => ⟨(hP q (hT q hq)).1,(hP q (hT q hq)).2,
      fun h => h11 (h ▸ hT q hq),fun h => h17 (h ▸ hT q hq)⟩)
    (fun q hq => hform q (Finset.mem_filter.mp hq).1)
    (fun q hq => (Finset.mem_filter.mp hq).2) hbud
  have hsplit : (∏ q ∈ M,beta q)*(∏ q ∈ T,beta q) = ∏ q ∈ L,beta q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k,q+1=2^k) beta
  have hT0 : 0 ≤ ∏ q ∈ T,beta q := Finset.prod_nonneg fun q hq => (beta_pos (hP q (hT q hq)).1.two_le).le
  rw [← hsplit] at hbal
  have hpow : (2:ℚ)^20 ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm20
  have hfac : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^20 := by
    gcongr
  have hfac0 : (0:ℚ) ≤ 1+1/(2:ℚ)^m := by positivity
  have hMT := mul_le_mul hMbound hTB hT0 (by norm_num)
  have hMT0 : 0 ≤ (∏ q ∈ M,beta q)*(∏ q ∈ T,beta q) :=
    mul_nonneg (Finset.prod_nonneg fun q hq => (beta_pos (hP q (hM q hq)).1.two_le).le) hT0
  have hfinal := mul_le_mul (mul_le_mul_of_nonneg_right hfac (by norm_num : (0:ℚ) ≤ 8192/6561)) hMT hMT0 (by norm_num)
  have hh := hbal.trans hfinal
  norm_num [C] at hh

#print axioms stripped_impossible
end MSLAbundance
namespace MSLAbundance
open Finset

def fixed11 : Finset ℕ := {67,661,17,331,83,7}

theorem fixed11_subset {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^11)*(∏ p ∈ P,(p+1)) = 2^(m+1)*3^11*(∏ p ∈ P,p)) :
    fixed11 ⊆ P := by
  obtain ⟨S1,_,_,_,_,_,S7,_⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 3)) E
  have h67 : 67 ∈ P := S7 67 (by decide) (by decide) (by decide) (by decide)
  have h661 : 661 ∈ P := S7 661 (by norm_num) (by decide) (by decide) (by decide)
  have h17 : 17 ∈ P := S1 17 (by decide) (by decide) (by decide) 67 h67 (by decide)
  have h331 : 331 ∈ P := S1 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 : 83 ∈ P := S1 83 (by decide) (by decide) (by decide) 331 h331 (by decide)
  have h7 : 7 ∈ P := S1 7 (by decide) (by decide) (by decide) 83 h83 (by decide)
  intro x hx
  simp only [fixed11,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem strip11 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^11)*(∏ p ∈ P,(p+1)) = 2^(m+1)*3^11*(∏ p ∈ P,p)) :
    (2^m+1)*8192*(∏ p ∈ P \ fixed11,(p+1)) = 2^(m+1)*6561*(∏ p ∈ P \ fixed11,p) := by
  have hs := fixed11_subset hP E
  have h1 := Finset.prod_sdiff (f := fun p : ℕ => p+1) hs
  have h2 := Finset.prod_sdiff (f := fun p : ℕ => p) hs
  have hA : (∏ p ∈ fixed11,(p+1)) = 68*662*18*332*84*8 := by decide
  have hB : (∏ p ∈ fixed11,p) = 67*661*17*331*83*7 := by decide
  rw [hA] at h1
  rw [hB] at h2
  rw [← h1,← h2] at E
  have hL : (1+3^11:ℕ)*(68*662*18*332*84*8) = 8192*3909246660963 := by decide
  have hR : (3^11:ℕ)*(67*661*17*331*83*7) = 6561*3909246660963 := by decide
  calc
    _ = _ := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 3909246660963 by decide)
      calc
        _ = (2^m+1)*(1+3^11)*((∏ p ∈ P \ fixed11,(p+1))*(68*662*18*332*84*8)) := by ring
        _ = _ := E
        _ = _ := by ring

theorem support11 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (hm20 : 20 ≤ m)
    (E : (2^m+1)*(1+3^11)*(∏ p ∈ P,(p+1)) = 2^(m+1)*3^11*(∏ p ∈ P,p)) :
    11 ∈ P := by
  by_contra! h
  let Q := P \ fixed11
  have hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hQ3 : 3 ∉ Q := fun hp => h3 (Finset.mem_sdiff.mp hp).1
  have hQ7 : 7 ∉ Q := fun hp => (Finset.mem_sdiff.mp hp).2 (by decide)
  have hQ17 : 17 ∉ Q := fun hp => (Finset.mem_sdiff.mp hp).2 (by decide)
  exact stripped_impossible hQ hQ3 hQ7 (fun hp => h (Finset.mem_sdiff.mp hp).1)
    hQ17 hm20 (strip11 hP E)

#print axioms support11
end MSLAbundance
namespace MSLExactCore

open Finset

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem kernel_balance {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1) :
    (2 ^ n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z)) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) =
      2 ^ (n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  have hself := prod_primeFactors_pow_self hn0
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  rw [← Finset.mul_prod_erase _ _ h2mem,
    ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun r => r ∈ N)] at hprod hself
  have hPs : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), n.factorization p = 1 :=
    fun p hp => by
      obtain ⟨h1, hpN⟩ := Finset.mem_filter.mp hp
      exact hs p (Finset.mem_of_mem_erase h1) (Finset.ne_of_mem_erase h1) hpN
  have e1 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (1 + p ^ n.factorization p) =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one, add_comm]
  have e2 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p ^ n.factorization p =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one]
  rw [e1] at hprod
  rw [e2] at hself
  rw [pow_succ]
  linarith

theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

theorem filter_mem_singleton {n z : ℕ} (hz : z ∈ n.primeFactors) (hz2 : z ≠ 2) :
    (n.primeFactors.erase 2).filter (fun r => r ∈ ({z} : Finset ℕ)) = {z} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨-, rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨hz2, hz⟩, rfl⟩

theorem kernel_balance_one {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (hz2 : z ≠ 2) (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), (p + 1) =
      2 ^ (n.factorization 2 + 1) * z ^ n.factorization z *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p := by
  have h2 := two_dvd_of_isUnitaryPerfect h
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hs r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  rw [filter_mem_singleton hz hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  refine ⟨fun p hp => ?_, E⟩
  have h1 := (Finset.mem_filter.mp hp).1
  exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩



end MSLExactCore

namespace MSLExactCore
open Finset
theorem exact_support11 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha20 : 20 ≤ n.factorization 2)
    (he : n.factorization 3 = 11) : 11 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h3sq := ((hiff 3).mpr rfl).2.2
  have h3n : 3 ∣ n := (by norm_num : 3 ∣ 3 ^ 2).trans h3sq
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h3n, hn0⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun he => hr3 ((hiff r).mp
      ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  obtain ⟨hP,E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [he] at E
  have hno : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  have h11 := MSLAbundance.support11 hP hno ha20 E
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h11).1)


#print axioms exact_support11
end MSLExactCore
