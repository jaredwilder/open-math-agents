import Mathlib
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem factor_three764_fortyone : (3^764+1).factorization 41 = 1 := by
  letI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have h := padicValNat.pow_add_pow (p:=41) (x:=81) (y:=1)
    (by decide : Odd 41) (by norm_num :41 ∣ 81+1)
    (by norm_num : ¬41 ∣ 81) (by decide : Odd 191)
  have hp : 3^764+1 = 81^191+1^191 := by
    rw [show (764:ℕ)=4*191 by decide, pow_mul]
    norm_num only [show (3:ℕ)^4=81 by decide, one_pow]
  rw [Nat.factorization_def _ (by norm_num : Nat.Prime 41), hp, h]
  have hh : padicValNat 41 82 = 1 := by
    change padicValNat 41 (41*2) = 1
    rw [padicValNat.mul (by norm_num : 41 ≠ 0) (by norm_num : 2 ≠ 0),
      padicValNat.self (by norm_num : 1 < 41),
      padicValNat.eq_zero_of_not_dvd (by norm_num : ¬41 ∣ 2)]
  have hhh : padicValNat 41 191 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  simpa [hh, hhh]

#print axioms factor_three764_fortyone

private theorem fortyonediv_2pow_m_of_residue (m : ℕ) (hm : m % 20 = 10) :
    41 ∣ 2^m+1 := by
  have h20 : 2^20 % 41 = 1 := by decide
  have h10 : 2^10 % 41 = 40 := by decide
  have he : m = 20 * (m / 20) + 10 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [he, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod,
      Nat.pow_mod, h20, h10]
  norm_num
#print axioms fortyonediv_2pow_m_of_residue

private theorem prime_prod_41 {P : Finset ℕ} (hP : ∀p∈P, p.Prime) (h41: 41∈P) :
    (∏p∈P, p).factorization 41 = 1 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hP p hp).ne_zero)]
  have hfact (p : ℕ) (hp : p.Prime) : p.factorization 41 = if p=41 then 1 else 0 := by
    have h : (p^1).factorization 41 = if p=41 then 1 else 0 := by
      rw [hp.factorization_pow, Finsupp.single_apply]
    simpa only [pow_one] using h
  calc
    ∑p∈P, p.factorization 41 = ∑p∈P, if p=41 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      exact hfact p (hP p hp)
    _ = 1 := by simp [Finset.sum_ite_eq',h41]
#print axioms prime_prod_41

private theorem no_seed41_under_product (m : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (h41 : 41 ∈ P)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) :
    ¬41∣2^m+1 := by
  have h41prime : Nat.Prime 41 := by norm_num
  have hvfixed : (1+3^764).factorization 41 = 1 := by
    simpa only [add_comm] using factor_three764_fortyone
  have hpow2 : (2^(m+1)).factorization 41 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hd : 41∣2 := h41prime.dvd_of_dvd_pow h
    norm_num at hd
  have hpow3 : (3^764).factorization 41 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hd : 41∣3 := h41prime.dvd_of_dvd_pow h
    norm_num at hd
  have hPP : (∏p∈P,p).factorization 41 = 1 :=
    prime_prod_41 (fun p hp => (hP p hp).1) h41
  have hn2 : 2^m+1 ≠ 0 := by positivity
  have hn3 : 1+3^764 ≠ 0 := by positivity
  have hnP : ∏p∈P,(p+1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by omega)
  have hr2 : 2^(m+1)≠0 := by positivity
  have hr3 : 3^764≠0 := by positivity
  have hrP : ∏p∈P,p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have hf := congrArg (fun z : ℕ => z.factorization 41) E
  rw [Nat.factorization_mul (mul_ne_zero hn2 hn3) hnP,
    Nat.factorization_mul hn2 hn3,
    Nat.factorization_mul (mul_ne_zero hr2 hr3) hrP,
    Nat.factorization_mul hr2 hr3,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    hvfixed, hpow2, hpow3, hPP] at hf
  have hvseed : (2^m+1).factorization 41 = 0 := by omega
  intro hd
  have hgt := (h41prime.dvd_iff_one_le_factorization hn2).mp hd
  omega

private theorem no_m_10mod20 (m : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (h41 : 41 ∈ P)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) :
    m%20 ≠ 10 := by
  intro hm
  exact no_seed41_under_product m P hP h41 E
    (fortyonediv_2pow_m_of_residue m hm)

#print axioms no_m_10mod20

private theorem prime_dvd_finset_prod_nat {P : Finset ℕ} {q : ℕ} (hq : q.Prime)
    (hd : q ∣ ∏p∈P,p) : ∃p∈P, q∣p := by
  induction P using Finset.induction_on with
  | empty =>
    simp at hd
    have : q ≠ 1 := hq.ne_one
    omega
  | @insert p P hnot ih =>
    rw [Finset.prod_insert hnot] at hd
    rcases (hq.dvd_mul).mp hd with h | h
    · exact ⟨p, Finset.mem_insert_self p P, h⟩
    · obtain ⟨r,hr,hd⟩ := ih h
      exact ⟨r, Finset.mem_insert_of_mem hr, hd⟩

private theorem forced_41_in_P (m : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : 41∈P := by
  have h41prime : Nat.Prime 41 := by norm_num
  have hfixed : 41∣1+3^764 := by
    have hv : 1 ≤ (3^764+1).factorization 41 := by
      rw [factor_three764_fortyone]
    have hn : 3^764+1 ≠ 0 := by positivity
    simpa only [add_comm] using (h41prime.dvd_iff_one_le_factorization hn).mpr hv
  have hL : 41∣(2^m+1)*(1+3^764)*∏p∈P,(p+1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hfixed _) _
  have hR : 41 ∣ 2^(m+1)*3^764*(∏p∈P,p) :=
    (congrArg (fun x : ℕ => 41 ∣ x) E).mp hL
  have hnot2 : ¬41∣2^(m+1) := by
    intro h
    have hd :41∣2 := h41prime.dvd_of_dvd_pow h
    norm_num at hd
  have hnot3 : ¬41∣3^764 := by
    intro h
    have hd :41∣3 := h41prime.dvd_of_dvd_pow h
    norm_num at hd
  have hPprod :41∣∏p∈P,p := by
    rcases (h41prime.dvd_mul).mp hR with h | h
    · rcases (h41prime.dvd_mul).mp h with ha | hb
      · exact False.elim (hnot2 ha)
      · exact False.elim (hnot3 hb)
    · exact h
  obtain ⟨p,hp,hd⟩ := prime_dvd_finset_prod_nat h41prime hPprod
  have heq : 41=p := (Nat.prime_dvd_prime_iff_eq h41prime (hP p hp).1).mp hd
  simpa [heq] using hp

private theorem unconditionally_forbidden_m10 (m : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%20 ≠ 10 := by
  exact no_m_10mod20 m P hP (forced_41_in_P m P hP E) E
#print axioms unconditionally_forbidden_m10

private theorem no7_binary_seed (m : ℕ) : ¬ 7 ∣ 2^m+1 := by
  have h3 : 2^3%7=1 := by decide
  have hmod : (2^m+1)%7 ≠ 0 := by
    have he : m = 3*(m/3)+m%3 := by omega
    rw [he,pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,h3]
    have hlt : m%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases hr : m%3 <;> norm_num [hr]
  exact fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)

private theorem no7_ternary_seed : ¬ 7 ∣ 1+3^764 := by
  have h6 : 3^6%7=1 := by decide
  have hmod : (1+3^764)%7 ≠ 0 := by
    rw [show 764 = 6*127+2 by decide,pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,h6]
    norm_num
  exact fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)

private theorem forced_7_in_P (m : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : 7∈P := by
  have h41 : 41∈P := forced_41_in_P m P hP E
  have hprime : Nat.Prime 7 := by norm_num
  have hprod : 7∣∏p∈P,(p+1) :=
    (by norm_num : 7∣41+1).trans (Finset.dvd_prod_of_mem (fun p => p+1) h41)
  have hL : 7∣(2^m+1)*(1+3^764)*∏p∈P,(p+1) :=
    dvd_mul_of_dvd_right hprod _
  have hR : 7∣2^(m+1)*3^764*(∏p∈P,p) :=
    (congrArg (fun x : ℕ => 7∣x) E).mp hL
  have hPprod :7∣∏p∈P,p := by
    rcases (hprime.dvd_mul).mp hR with h | h
    · rcases (hprime.dvd_mul).mp h with ha | hb
      · have hd :7∣2 := hprime.dvd_of_dvd_pow ha
        norm_num at hd
      · have hd :7∣3 := hprime.dvd_of_dvd_pow hb
        norm_num at hd
    · exact h
  obtain ⟨p,hp,hd⟩ := prime_dvd_finset_prod_nat hprime hPprod
  have heq : 7=p := (Nat.prime_dvd_prime_iff_eq hprime (hP p hp).1).mp hd
  simpa [heq] using hp

#print axioms forced_7_in_P

private theorem prime_prod_q {P : Finset ℕ} {q : ℕ}
    (hP : ∀p∈P, p.Prime) (hq : q.Prime) (hqP : q∈P) :
    (∏p∈P,p).factorization q=1 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hP p hp).ne_zero)]
  have hfact (p : ℕ) (hp : p.Prime) : p.factorization q = if p=q then 1 else 0 := by
    have h : (p^1).factorization q = if p=q then 1 else 0 := by
      rw [hp.factorization_pow, Finsupp.single_apply]
    simpa only [pow_one] using h
  calc
    ∑p∈P, p.factorization q = ∑p∈P, if p=q then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      exact hfact p (hP p hp)
    _ = 1 := by simp [Finset.sum_ite_eq',hqP]

private theorem seven_budget (m : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) :
    (∑p∈P,(p+1).factorization 7)=1 := by
  have h7P := forced_7_in_P m P hP E
  have h7prime : Nat.Prime 7 := by norm_num
  have hL1 : (2^m+1).factorization 7=0 :=
    Nat.factorization_eq_zero_of_not_dvd (no7_binary_seed m)
  have hL2 : (1+3^764).factorization 7=0 :=
    Nat.factorization_eq_zero_of_not_dvd no7_ternary_seed
  have hR1 : (2^(m+1)).factorization 7=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hd :7∣2 := h7prime.dvd_of_dvd_pow h
    norm_num at hd
  have hR2 : (3^764).factorization 7=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hd :7∣3 := h7prime.dvd_of_dvd_pow h
    norm_num at hd
  have hRP : (∏p∈P,p).factorization 7=1 :=
    prime_prod_q (fun p hp => (hP p hp).1) h7prime h7P
  have hn2 : 2^m+1≠0 := by positivity
  have hn3 : 1+3^764≠0 := by positivity
  have hnP : ∏p∈P,(p+1)≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by omega)
  have hr2 : 2^(m+1)≠0 := by positivity
  have hr3 : 3^764≠0 := by positivity
  have hrP : ∏p∈P,p≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have hf := congrArg (fun z : ℕ => z.factorization 7) E
  rw [Nat.factorization_mul (mul_ne_zero hn2 hn3) hnP,
      Nat.factorization_mul hn2 hn3,
      Nat.factorization_mul (mul_ne_zero hr2 hr3) hrP,
      Nat.factorization_mul hr2 hr3,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply (fun p hp => by omega),
      hL1,hL2,hR1,hR2,hRP] at hf
  omega
#print axioms seven_budget

private theorem val7_42 : (41+1).factorization 7 = 1 := by
  have hp : Nat.Prime 7 := by norm_num
  letI : Fact (Nat.Prime 7) := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  change padicValNat 7 (7*6)=1
  rw [padicValNat.mul (by norm_num : 7≠0) (by norm_num : 6≠0),
    padicValNat.self (by norm_num :1<7),
    padicValNat.eq_zero_of_not_dvd (by norm_num :¬7∣6)]

private theorem seven_unique_donor (m : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) :
    ∀ p∈P, 7∣p+1 → p=41 := by
  intro p hp hdiv
  have h41 : 41∈P := forced_41_in_P m P hP E
  by_contra hne
  have hpval : 1 ≤ (p+1).factorization 7 := by
    exact ((by norm_num : Nat.Prime 7).dvd_iff_one_le_factorization (by omega)).mp hdiv
  have hsubset : ({p,41}:Finset ℕ) ⊆ P := by
    simp [Finset.insert_subset_iff, hp, h41]
  have hpne : p ∉ ({41}:Finset ℕ) := by simpa using hne
  have htwo : 2 ≤ (∑q∈({p,41}:Finset ℕ),(q+1).factorization 7) := by
    rw [Finset.sum_insert hpne, Finset.sum_singleton, val7_42]
    omega
  have hmono : (∑q∈({p,41}:Finset ℕ),(q+1).factorization 7) ≤
      (∑q∈P,(q+1).factorization 7) := Finset.sum_le_sum_of_subset hsubset
  have hbudget := seven_budget m P hP E
  omega
#print axioms seven_unique_donor


private theorem sum_plus_factorization {P : Finset ℕ} {q : ℕ} :
    (∏ p ∈ P, (p + 1)).factorization q = ∑ p ∈ P, (p + 1).factorization q := by
  exact Nat.factorization_prod_apply (fun p hp => by omega)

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

private theorem sum_factorization {P : Finset ℕ} {q : ℕ}
    (h : ∀ p ∈ P, p ≠ 0) :
    (∏ p ∈ P, p).factorization q = ∑ p ∈ P, p.factorization q := by
  exact Nat.factorization_prod_apply h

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



theorem two_budget_surplus (m : ℕ) (P : Finset ℕ)
    (hm : 0 < m)
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) :
    P.card + 2 ≤ m := by
  have h7 : 7∈P := forced_7_in_P m P hP E
  have h7v : (7+1).factorization 2 = 3 := by
    rw [show (7+1:ℕ)=2^3 by decide, (by norm_num : Nat.Prime 2).factorization_pow,
      Finsupp.single_apply]
    simp
  have hrest : (P.erase 7).card ≤ ∑p∈P.erase 7, (p+1).factorization 2 := by
    calc
      _ = ∑p∈P.erase 7, (1:ℕ) := by simp
      _ ≤ ∑p∈P.erase 7, (p+1).factorization 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hpP : p∈P := Finset.mem_of_mem_erase hp
        have hodd : Odd p := ((hP p hpP).1).odd_of_ne_two (hP p hpP).2.1
        have hdiv : 2∣p+1 := hodd.add_one.two_dvd
        exact ((by norm_num : Nat.Prime 2).dvd_iff_one_le_factorization (by omega)).mp hdiv
  have hcard := Finset.card_erase_add_one h7
  have hsum := Finset.sum_erase_add P (fun p => (p+1).factorization 2) h7
  have hbudget := two_budget m P hm hP E
  omega
#print axioms two_budget_surplus

private theorem prime_seed_forces_P (m : ℕ) (P : Finset ℕ) (q : ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (hq : q.Prime) (hq2 : q≠2) (hq3 : q≠3)
    (hseed : q∣2^m+1)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : q∈P := by
  have hL : q ∣ (2^m+1)*(1+3^764)*∏p∈P,(p+1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hseed _) _
  have hR : q ∣ 2^(m+1)*3^764*(∏p∈P,p) :=
    (congrArg (fun x :ℕ => q∣x) E).mp hL
  have hpP : q∣∏p∈P,p := by
    rcases (hq.dvd_mul).mp hR with h | h
    · rcases (hq.dvd_mul).mp h with ha | hb
      · have hd :q∣2 := hq.dvd_of_dvd_pow ha
        have he : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hd
        exact False.elim (hq2 he)
      · have hd :q∣3 := hq.dvd_of_dvd_pow hb
        have he : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
        exact False.elim (hq3 he)
    · exact h
  obtain ⟨p,hp,hd⟩ := prime_dvd_finset_prod_nat hq hpP
  have heq : q=p := (Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hd
  simpa [heq] using hp

private theorem thirteen_div_seed (m : ℕ) (hmod :m%12=6) :13∣2^m+1 := by
  have h12 : 2^12%13=1 := by decide
  have h6 : 2^6%13=12 := by decide
  have he :m=12*(m/12)+6 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [he,pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,h12,h6]
  norm_num

private theorem no_m_6mod12 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%12≠6 := by
  intro hm
  have h13P : 13∈P := prime_seed_forces_P m P 13 hP
    (by norm_num) (by norm_num) (by norm_num) (thirteen_div_seed m hm) E
  have h := seven_unique_donor m P hP E 13 h13P (by norm_num)
  norm_num at h
#print axioms no_m_6mod12

private theorem forbidden_binary_residue (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p))
    (q t : ℕ) (hq : q.Prime) (hq2 : q≠2) (hq3 : q≠3)
    (hne : q≠41) (hseven :7∣q+1)
    (ht :0<t) (hperiod :2^(2*t)%q=1) (hhalf :2^t%q=q-1) :
    m%(2*t)≠t := by
  intro hm
  have he : m=(2*t)*(m/(2*t))+t := by
    have hsum := Nat.mod_add_div m (2*t)
    omega
  have hdiv :q∣2^m+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [he,pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hperiod,hhalf]
    have hq2le :2≤q := hq.two_le
    simp [Nat.mod_eq_of_lt (by omega : 1 < q),
      Nat.mod_eq_of_lt (by omega : q - 1 < q),
      Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have hqP :q∈P := prime_seed_forces_P m P q hP hq hq2 hq3 hdiv E
  have heq :q=41 := seven_unique_donor m P hP E q hqP hseven
  exact hne heq
#print axioms forbidden_binary_residue

private theorem no_m_22mod44 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%44≠22 := by
  exact forbidden_binary_residue m P hP E 2113 22
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)
#print axioms no_m_22mod44

private theorem no_m_24mod48 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%48≠24 := by
  exact forbidden_binary_residue m P hP E 97 24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_36mod72 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%72≠36 := by
  exact forbidden_binary_residue m P hP E 433 36
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_76mod152 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%152≠76 := by
  exact forbidden_binary_residue m P hP E 1217 76
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_78mod156 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%156≠78 := by
  exact forbidden_binary_residue m P hP E 3121 78
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_90mod180 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%180≠90 := by
  exact forbidden_binary_residue m P hP E 181 90
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_118mod236 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%236≠118 := by
  exact forbidden_binary_residue m P hP E 3541 118
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_146mod292 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%292≠146 := by
  exact forbidden_binary_residue m P hP E 293 146
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_170mod340 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%340≠170 := by
  exact forbidden_binary_residue m P hP E 1021 170
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_174mod348 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%348≠174 := by
  exact forbidden_binary_residue m P hP E 349 174
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_192mod384 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%384≠192 := by
  exact forbidden_binary_residue m P hP E 769 192
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_204mod408 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%408≠204 := by
  exact forbidden_binary_residue m P hP E 8161 204
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_218mod436 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%436≠218 := by
  exact forbidden_binary_residue m P hP E 5669 218
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_230mod460 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%460≠230 := by
  exact forbidden_binary_residue m P hP E 461 230
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_234mod468 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%468≠234 := by
  exact forbidden_binary_residue m P hP E 7489 234
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_236mod472 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%472≠236 := by
  exact forbidden_binary_residue m P hP E 1889 236
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_246mod492 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%492≠246 := by
  exact forbidden_binary_residue m P hP E 2953 246
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_282mod564 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%564≠282 := by
  exact forbidden_binary_residue m P hP E 5641 282
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_288mod576 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%576≠288 := by
  exact forbidden_binary_residue m P hP E 3457 288
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_330mod660 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%660≠330 := by
  exact forbidden_binary_residue m P hP E 8581 330
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)


private theorem no_m_398mod796 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%796≠398 := by
  exact forbidden_binary_residue m P hP E 797 398
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_426mod852 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%852≠426 := by
  exact forbidden_binary_residue m P hP E 853 426
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_650mod1300 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1300≠650 := by
  exact forbidden_binary_residue m P hP E 1301 650
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_818mod1636 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1636≠818 := by
  exact forbidden_binary_residue m P hP E 1637 818
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_846mod1692 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1692≠846 := by
  exact forbidden_binary_residue m P hP E 1693 846
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_930mod1860 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1860≠930 := by
  exact forbidden_binary_residue m P hP E 1861 930
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_986mod1972 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1972≠986 := by
  exact forbidden_binary_residue m P hP E 1973 986
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1014mod2028 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2028≠1014 := by
  exact forbidden_binary_residue m P hP E 2029 1014
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1070mod2140 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2140≠1070 := by
  exact forbidden_binary_residue m P hP E 2141 1070
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1154mod2308 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2308≠1154 := by
  exact forbidden_binary_residue m P hP E 2309 1154
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1238mod2476 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2476≠1238 := by
  exact forbidden_binary_residue m P hP E 2477 1238
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_654mod1308 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1308≠654 := by
  exact forbidden_binary_residue m P hP E 2617 654
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_682mod1364 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1364≠682 := by
  exact forbidden_binary_residue m P hP E 2729 682
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_724mod1448 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1448≠724 := by
  exact forbidden_binary_residue m P hP E 2897 724
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1518mod3036 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%3036≠1518 := by
  exact forbidden_binary_residue m P hP E 3037 1518
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_562mod1124 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1124≠562 := by
  exact forbidden_binary_residue m P hP E 3373 562
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1854mod3708 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%3708≠1854 := by
  exact forbidden_binary_residue m P hP E 3709 1854
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_948mod1896 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1896≠948 := by
  exact forbidden_binary_residue m P hP E 3793 948
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_382mod764 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%764≠382 := by
  exact forbidden_binary_residue m P hP E 3821 382
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1938mod3876 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%3876≠1938 := by
  exact forbidden_binary_residue m P hP E 3877 1938
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1994mod3988 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%3988≠1994 := by
  exact forbidden_binary_residue m P hP E 3989 1994
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1018mod2036 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2036≠1018 := by
  exact forbidden_binary_residue m P hP E 4073 1018
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_344mod688 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%688≠344 := by
  exact forbidden_binary_residue m P hP E 4129 344
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_2078mod4156 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%4156≠2078 := by
  exact forbidden_binary_residue m P hP E 4157 2078
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1060mod2120 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2120≠1060 := by
  exact forbidden_binary_residue m P hP E 4241 1060
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_2246mod4492 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%4492≠2246 := by
  exact forbidden_binary_residue m P hP E 4493 2246
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_758mod1516 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1516≠758 := by
  exact forbidden_binary_residue m P hP E 4549 758
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_600mod1200 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1200≠600 := by
  exact forbidden_binary_residue m P hP E 4801 600
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1242mod2484 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2484≠1242 := by
  exact forbidden_binary_residue m P hP E 4969 1242
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_2666mod5332 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%5332≠2666 := by
  exact forbidden_binary_residue m P hP E 5333 2666
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1354mod2708 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2708≠1354 := by
  exact forbidden_binary_residue m P hP E 5417 1354
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_2750mod5500 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%5500≠2750 := by
  exact forbidden_binary_residue m P hP E 5501 2750
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_2778mod5556 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%5556≠2778 := by
  exact forbidden_binary_residue m P hP E 5557 2778
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3086mod6172 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%6172≠3086 := by
  exact forbidden_binary_residue m P hP E 6173 3086
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3114mod6228 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%6228≠3114 := by
  exact forbidden_binary_residue m P hP E 6229 3114
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1564mod3128 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%3128≠1564 := by
  exact forbidden_binary_residue m P hP E 6257 1564
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3198mod6396 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%6396≠3198 := by
  exact forbidden_binary_residue m P hP E 6397 3198
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3366mod6732 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%6732≠3366 := by
  exact forbidden_binary_residue m P hP E 6733 3366
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3506mod7012 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%7012≠3506 := by
  exact forbidden_binary_residue m P hP E 7013 3506
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3534mod7068 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%7068≠3534 := by
  exact forbidden_binary_residue m P hP E 7069 3534
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3618mod7236 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%7236≠3618 := by
  exact forbidden_binary_residue m P hP E 7237 3618
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_610mod1220 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1220≠610 := by
  exact forbidden_binary_residue m P hP E 7321 610
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3674mod7348 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%7348≠3674 := by
  exact forbidden_binary_residue m P hP E 7349 3674
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1858mod3716 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%3716≠1858 := by
  exact forbidden_binary_residue m P hP E 7433 1858
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3758mod7516 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%7516≠3758 := by
  exact forbidden_binary_residue m P hP E 7517 3758
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3786mod7572 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%7572≠3786 := by
  exact forbidden_binary_residue m P hP E 7573 3786
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1290mod2580 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2580≠1290 := by
  exact forbidden_binary_residue m P hP E 7741 1290
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3926mod7852 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%7852≠3926 := by
  exact forbidden_binary_residue m P hP E 7853 3926
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1984mod3968 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%3968≠1984 := by
  exact forbidden_binary_residue m P hP E 7937 1984
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1034mod2068 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2068≠1034 := by
  exact forbidden_binary_residue m P hP E 8273 1034
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_2082mod4164 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%4164≠2082 := by
  exact forbidden_binary_residue m P hP E 8329 2082
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_538mod1076 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1076≠538 := by
  exact forbidden_binary_residue m P hP E 8609 538
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_4346mod8692 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%8692≠4346 := by
  exact forbidden_binary_residue m P hP E 8693 4346
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_4430mod8860 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%8860≠4430 := by
  exact forbidden_binary_residue m P hP E 8861 4430
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_4514mod9028 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%9028≠4514 := by
  exact forbidden_binary_residue m P hP E 9029 4514
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_580mod1160 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1160≠580 := by
  exact forbidden_binary_residue m P hP E 9281 580
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_4710mod9420 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%9420≠4710 := by
  exact forbidden_binary_residue m P hP E 9421 4710
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_4766mod9532 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%9532≠4766 := by
  exact forbidden_binary_residue m P hP E 9533 4766
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

#print axioms no_m_4766mod9532

private theorem fortyone_budget_zero (m : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) :
    (∑p∈P,(p+1).factorization 41)=0 := by
  have h41P := forced_41_in_P m P hP E
  have h41prime : Nat.Prime 41 := by norm_num
  have hL1 : (2^m+1).factorization 41=0 :=
    Nat.factorization_eq_zero_of_not_dvd (no_seed41_under_product m P hP h41P E)
  have hL2 : (1+3^764).factorization 41=1 := by
    simpa only [add_comm] using factor_three764_fortyone
  have hR1 : (2^(m+1)).factorization 41=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hd :41∣2 := h41prime.dvd_of_dvd_pow h
    norm_num at hd
  have hR2 : (3^764).factorization 41=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hd :41∣3 := h41prime.dvd_of_dvd_pow h
    norm_num at hd
  have hRP : (∏p∈P,p).factorization 41=1 :=
    prime_prod_q (fun p hp => (hP p hp).1) h41prime h41P
  have hn2 : 2^m+1≠0 := by positivity
  have hn3 : 1+3^764≠0 := by positivity
  have hnP : ∏p∈P,(p+1)≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by omega)
  have hr2 : 2^(m+1)≠0 := by positivity
  have hr3 : 3^764≠0 := by positivity
  have hrP : ∏p∈P,p≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have hf := congrArg (fun z : ℕ => z.factorization 41) E
  rw [Nat.factorization_mul (mul_ne_zero hn2 hn3) hnP,
      Nat.factorization_mul hn2 hn3,
      Nat.factorization_mul (mul_ne_zero hr2 hr3) hrP,
      Nat.factorization_mul hr2 hr3,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply (fun p hp => by omega),
      hL1,hL2,hR1,hR2,hRP] at hf
  omega

private theorem fortyone_no_supplier (m : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) :
    ∀ p∈P, ¬41∣p+1 := by
  intro p hp hdiv
  have hval : 1 ≤ (p+1).factorization 41 :=
    ((by norm_num : Nat.Prime 41).dvd_iff_one_le_factorization (by omega)).mp hdiv
  have hsup : (p+1).factorization 41 ≤ ∑q∈P,(q+1).factorization 41 :=
    Finset.single_le_sum (f:=fun q => (q+1).factorization 41) (fun q _ => Nat.zero_le _) hp
  have h0 := fortyone_budget_zero m P hP E
  omega
#print axioms fortyone_no_supplier

private theorem forbidden_fortyone_residue (m : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p))
    (q t : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (h41 : 41∣q+1) (ht : 0<t)
    (hperiod : 2^(2*t)%q=1) (hhalf : 2^t%q=q-1) :
    m%(2*t)≠t := by
  intro hm
  have he : m=(2*t)*(m/(2*t))+t := by
    have hsum := Nat.mod_add_div m (2*t)
    omega
  have hdiv : q∣2^m+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [he,pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hperiod,hhalf]
    have hq2le : 2≤q := hq.two_le
    simp [Nat.mod_eq_of_lt (by omega : 1 < q),
      Nat.mod_eq_of_lt (by omega : q - 1 < q),
      Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have hqP : q∈P := prime_seed_forces_P m P q hP hq hq2 hq3 hdiv E
  exact fortyone_no_supplier m P hP E q hqP h41
#print axioms forbidden_fortyone_residue

private theorem no_m_102mod204 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%204≠102 := by
  exact forbidden_fortyone_residue m P hP E 409 102
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_614mod1228 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1228≠614 := by
  exact forbidden_fortyone_residue m P hP E 1229 614
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1106mod2212 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2212≠1106 := by
  exact forbidden_fortyone_residue m P hP E 2213 1106
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_594mod1188 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%1188≠594 := by
  exact forbidden_fortyone_residue m P hP E 2377 594
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_84mod168 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%168≠84 := by
  exact forbidden_fortyone_residue m P hP E 3361 84
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1926mod3852 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%3852≠1926 := by
  exact forbidden_fortyone_residue m P hP E 3853 1926
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1168mod2336 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2336≠1168 := by
  exact forbidden_fortyone_residue m P hP E 4673 1168
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1414mod2828 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%2828≠1414 := by
  exact forbidden_fortyone_residue m P hP E 5657 1414
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_194mod388 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%388≠194 := by
  exact forbidden_fortyone_residue m P hP E 5821 194
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_1824mod3648 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%3648≠1824 := by
  exact forbidden_fortyone_residue m P hP E 7297 1824
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_3894mod7788 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%7788≠3894 := by
  exact forbidden_fortyone_residue m P hP E 7789 3894
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

private theorem no_m_4058mod8116 (m : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^m+1)*(1+3^764)*(∏p∈P,(p+1)) =
      2^(m+1)*3^764*(∏p∈P,p)) : m%8116≠4058 := by
  exact forbidden_fortyone_residue m P hP E 8117 4058
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide)

#print axioms no_m_4058mod8116
