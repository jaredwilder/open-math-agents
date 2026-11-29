import Mathlib
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Finset

private theorem no3_seed {m : ℕ} (hm : Even m) : ¬ 3 ∣ (2^m + 1) := by
  obtain ⟨k,rfl⟩ := hm
  have h : Nat.ModEq 3 (2^2) 1 := by decide
  have hp := h.pow k
  have hp' : 2^(k*2) % 3 = 1 := by
    change ((2^2)^k)%3 = (1^k)%3 at hp
    simpa only [←pow_mul, one_pow, Nat.one_mod, mul_comm] using hp
  have hex : 2^(k+k) = 2^(k*2) := by congr 1; omega
  rw [hex]
  intro hd
  have hf := Nat.mod_eq_zero_of_dvd hd
  omega

private theorem no3_other : ¬ 3 ∣ 1 + 3^764 := by
  intro h
  have h3 : 3 ∣ 3^764 := dvd_pow_self 3 (by norm_num)
  omega

private theorem sum_factorization {P : Finset ℕ} {q : ℕ}
    (h : ∀ p ∈ P, p ≠ 0) :
    (∏ p ∈ P, p).factorization q = ∑ p ∈ P, p.factorization q := by
  exact Nat.factorization_prod_apply h

private theorem sum_plus_factorization {P : Finset ℕ} {q : ℕ} :
    (∏ p ∈ P, (p + 1)).factorization q = ∑ p ∈ P, (p + 1).factorization q := by
  exact Nat.factorization_prod_apply (fun p hp => by omega)

private theorem no3_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 3) :
    (∏ p ∈ P, p).factorization 3 = 0 := by
  rw [sum_factorization (fun p hp => (hP p hp).1.ne_zero)]
  apply Finset.sum_eq_zero
  intro p hp
  exact Nat.factorization_eq_zero_of_not_dvd (fun hd => (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hd).symm)

theorem three_budget (m : ℕ) (P : Finset ℕ)
    (hm : Even m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m + 1) * (1 + 3^764) * (∏ p ∈ P, (p+1)) =
        2^(m+1) * 3^764 * (∏ p ∈ P, p)) :
    (∑ p ∈ P, (p+1).factorization 3) = 764 := by
  have hL1 : (2^m + 1).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (no3_seed hm)
  have hL2 : (1 + 3^764).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd no3_other
  have hR1 : (2^(m+1)).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hdiv : 3 ∣ 2 := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h
    norm_num at hdiv
  have hR2 : (3^764).factorization 3 = 764 := by
    rw [(by norm_num : Nat.Prime 3).factorization_pow]
    simp
  have hRP : (∏ p ∈ P, p).factorization 3 = 0 :=
    no3_prod (fun p hp => ⟨(hP p hp).1,(hP p hp).2.2⟩)
  have hNL : 2^m+1 ≠ 0 := by positivity
  have hN3 : 1+3^764 ≠ 0 := by positivity
  have hNP : ∏ p ∈ P, (p+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => by omega)
  have hNR : 2^(m+1) ≠ 0 := by positivity
  have hN3R : 3^764 ≠ 0 := by positivity
  have hNRP : ∏ p ∈ P, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have hFac := congrArg (fun z : ℕ => z.factorization 3) E
  rw [Nat.factorization_mul (mul_ne_zero hNL hN3) hNP,
      Nat.factorization_mul hNL hN3,
      Nat.factorization_mul (mul_ne_zero hNR hN3R) hNRP,
      Nat.factorization_mul hNR hN3R,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      sum_plus_factorization, hL1, hL2, hR1, hR2, hRP] at hFac
  omega
#print axioms three_budget

theorem at_most_764_three_donors (m : ℕ) (P : Finset ℕ)
    (hm : Even m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m + 1) * (1 + 3^764) * (∏ p ∈ P, (p+1)) =
        2^(m+1) * 3^764 * (∏ p ∈ P, p)) :
    (P.filter (fun p => 3 ∣ p+1)).card ≤ 764 := by
  let F := P.filter (fun p => 3 ∣ p+1)
  have hmono : F ⊆ P := Finset.filter_subset _ _
  have hpoint : ∀ p ∈ F, 1 ≤ (p+1).factorization 3 := by
    intro p hp
    have hd : 3 ∣ p+1 := (Finset.mem_filter.mp hp).2
    exact ((by norm_num : Nat.Prime 3).dvd_iff_one_le_factorization (by omega)).mp hd
  calc
    F.card = ∑ p ∈ F, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ F, (p+1).factorization 3 := by
      exact Finset.sum_le_sum (fun p hp => hpoint p hp)
    _ ≤ ∑ p ∈ P, (p+1).factorization 3 :=
      Finset.sum_le_sum_of_subset hmono
    _ = 764 := three_budget m P hm hP E
#print axioms at_most_764_three_donors

private theorem two_val_3_764 : (1 + 3^764).factorization 2 = 1 := by
  have h : Nat.ModEq 4 (3^2) 1 := by decide
  have hp := h.pow 382
  have hm : 3^764 % 4 = 1 := by
    change ((3^2)^382)%4 = (1^382)%4 at hp
    simpa only [←pow_mul, one_pow, Nat.one_mod] using hp
  have hmod : (1+3^764)%4=2 := by omega
  have h2 : 2 ∣ 1+3^764 := by omega
  have h4 : ¬4 ∣ 1+3^764 := by omega
  have hge := ((by norm_num : Nat.Prime 2).dvd_iff_one_le_factorization (by positivity)).mp h2
  have hlt : ¬ 2 ≤ (1+3^764).factorization 2 := by
    intro hbig
    exact h4 ((by norm_num : Nat.Prime 2).pow_dvd_iff_le_factorization (by positivity) |>.mpr hbig)
  omega

private theorem no2_seed {m : ℕ} (hm : 0 < m) : ¬ 2 ∣ 2^m + 1 := by
  have hd : 2 ∣ 2^m := dvd_pow_self 2 hm.ne'
  omega

private theorem no2_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ P, p).factorization 2 = 0 := by
  rw [sum_factorization (fun p hp => (hP p hp).1.ne_zero)]
  apply Finset.sum_eq_zero
  intro p hp
  exact Nat.factorization_eq_zero_of_not_dvd
    (fun hd => (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hd).symm)

theorem two_budget (m : ℕ) (P : Finset ℕ)
    (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m + 1) * (1 + 3^764) * (∏ p ∈ P, (p+1)) =
        2^(m+1) * 3^764 * (∏ p ∈ P, p)) :
    (∑ p ∈ P, (p+1).factorization 2) = m := by
  have hL1 : (2^m + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (no2_seed hm)
  have hL2 := two_val_3_764
  have hR1 : (2^(m+1)).factorization 2 = m+1 := by
    rw [(by norm_num : Nat.Prime 2).factorization_pow]
    simp
  have hR2 : (3^764).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hbad : 2 ∣ 3 := (by norm_num : Nat.Prime 2).dvd_of_dvd_pow hd
    norm_num at hbad
  have hRP : (∏ p ∈ P, p).factorization 2 = 0 :=
    no2_prod (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)
  have hNL : 2^m+1 ≠ 0 := by positivity
  have hN3 : 1+3^764 ≠ 0 := by positivity
  have hNP : ∏ p ∈ P, (p+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => by omega)
  have hNR : 2^(m+1) ≠ 0 := by positivity
  have hN3R : 3^764 ≠ 0 := by positivity
  have hNRP : ∏ p ∈ P, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have hFac := congrArg (fun z : ℕ => z.factorization 2) E
  rw [Nat.factorization_mul (mul_ne_zero hNL hN3) hNP,
      Nat.factorization_mul hNL hN3,
      Nat.factorization_mul (mul_ne_zero hNR hN3R) hNRP,
      Nat.factorization_mul hNR hN3R,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      sum_plus_factorization, hL1, hL2, hR1, hR2, hRP] at hFac
  omega
#print axioms two_budget

theorem at_most_m_odd_primes (m : ℕ) (P : Finset ℕ)
    (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m + 1) * (1 + 3^764) * (∏ p ∈ P, (p+1)) =
        2^(m+1) * 3^764 * (∏ p ∈ P, p)) :
    P.card ≤ m := by
  calc
    P.card = ∑ p ∈ P, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ P, (p+1).factorization 2 := by
      apply Finset.sum_le_sum
      intro p hp
      have hEven : Even (p+1) := ((hP p hp).1.odd_of_ne_two (hP p hp).2.1).add_one
      exact ((by norm_num : Nat.Prime 2).dvd_iff_one_le_factorization (by omega)).mp hEven.two_dvd
    _ = m := two_budget m P hm hP E
#print axioms at_most_m_odd_primes
