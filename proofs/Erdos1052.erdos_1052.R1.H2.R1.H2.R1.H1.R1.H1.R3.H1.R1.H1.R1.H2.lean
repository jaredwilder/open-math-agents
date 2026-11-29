import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! Independent follow-on to the kernel-accepted 65537 reduction.
Its helper proofs come from our PR #48352. No reliance on unproved hypotheses. -/
namespace OMA.Low65537
open OMA.R_Erdos1052_erdos_1052_R1
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 12000 in
theorem prime14379237889 : Nat.Prime 14379237889 := by
  apply prime_of_cert 14379237889 29 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 191, 2131] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

set_option maxRecDepth 12000 in
theorem prime2478250459649 : Nat.Prime 2478250459649 := by
  apply prime_of_cert 2478250459649 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 47, 241, 427327] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

theorem component {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : Nat.Coprime q 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  apply hq.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  apply hd.trans
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩)

theorem force_square {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : Nat.Coprime q 2)
    (hd : q ∣ 1+p) (he : ¬q ∣ n) : p^2 ∣ n := by
  by_contra hs
  have he1 := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp
    (show p^1 ∣ n by simpa using hpn)
  have he2 := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hs
  have h1 : n.factorization p = 1 := by omega
  exact he (component hn hp hpn hq (by simpa [h1] using hd))

theorem unique_source {n l x y : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (odd : Odd l)
    (cap : ¬ l^2 ∣ n) (xm : x ∈ n.primeFactors) (ym : y ∈ n.primeFactors)
    (fromX : l ∣ x^n.factorization x+1) (fromY : l ∣ y^n.factorization y+1) : x = y := by
  by_contra diff
  let f := fun p : ℕ => 1+p^n.factorization p
  have sub : ({x,y} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset xm (Finset.singleton_subset_iff.mpr ym)
  have pair := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [Finset.prod_insert (by simpa using diff), Finset.prod_singleton] at pair
  have two : l^2 ∣ 2*n := by
    rw [← prod_eq_two_mul h]
    apply dvd_trans _ pair
    simpa only [f,pow_two,Nat.add_comm 1] using Nat.mul_dvd_mul fromX fromY
  exact cap ((Nat.coprime_two_right.mpr (odd.pow)).dvd_of_dvd_mul_left two)

theorem repeats {n p l b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (odd : Odd l)
    (cap : ¬ l^2 ∣ n) (bm : b ∈ n.primeFactors) (fromB : l ∣ b^n.factorization b+1)
    (hp : p.Prime) (pn : p ∣ n) (diff : p ≠ b) (forbidden : l ∣ p+1) : p^2 ∣ n := by
  by_contra none
  have pos := hp.factorization_pos_of_dvd h.2.ne' pn
  have hi : ¬ 2 ≤ n.factorization p := fun e => none ((hp.pow_dvd_iff_le_factorization h.2.ne').mpr e)
  have one : n.factorization p = 1 := by omega
  exact diff (unique_source h odd cap (Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩) bm
    (by simpa only [one,pow_one] using forbidden) fromB)

theorem lift_residue {p b d e : ℕ} (seed : p ∣ b^d+1) (res : e % (2*d) = d) :
    p ∣ b^e+1 := by
  let t := e / (2*d)
  have decomp := Nat.mod_add_div e (2*d)
  rw [res] at decomp
  have det : e = d*(2*t+1) := by
    dsimp [t]
    nlinarith only [decomp]
  rw [det, pow_mul]
  have odd : Odd (2*t+1) := ⟨t, by ring⟩
  exact seed.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (b^d) 1)


theorem even_of_missing {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (hpd : d ∣ p+1) (hmiss : ¬ d ∣ n) :
    Even (n.factorization p) := by
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  exact hmiss (component hn hp hpn hd
    (by simpa only [one_pow, Nat.add_comm] using hpd.trans (ho.nat_add_dvd_pow_add_pow p 1)))

theorem even_of_collision {n p d b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hodd : Odd d) (hcap : ¬ d^2 ∣ n)
    (hbm : b ∈ n.primeFactors) (hfrom : d ∣ b^n.factorization b+1)
    (hdiff : p ≠ b) (hd : d ∣ p+1) : Even (n.factorization p) := by
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have hpd : d ∣ p^n.factorization p+1 := by
    simpa only [one_pow] using hd.trans (ho.nat_add_dvd_pow_add_pow p 1)
  exact hdiff (unique_source hn hodd hcap
    (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩) hbm hpd hfrom)

theorem square_of_positive_even {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (he : Even (n.factorization p)) : p^2 ∣ n := by
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpn
  rw [Nat.even_iff] at he
  exact (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)

theorem lower_kernel {S : Finset ℕ}
    (hN : ∀ z ∈ S, S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    {z : ℕ} (hz : z ∈ S) : 2100 ≤ z := by
  let f (q : ℕ) := ((q : ℚ)+1)/((q : ℚ)-2-(S.card : ℚ))
  have hNq (q : ℕ) (hq : q ∈ S) : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hN q hq
  have h1 (q : ℕ) (hq : q ∈ S) : 1 ≤ f q := by
    dsimp [f]
    have hh := hNq q hq
    rw [le_div_iff₀ (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hsg := Finset.prod_le_prod_of_subset_of_one_le (f := f)
    (Finset.singleton_subset_iff.mpr hz)
    (fun q hm => le_trans zero_le_one (h1 q ((Finset.singleton_subset_iff.mpr hz) hm)))
    (fun q hm _ => h1 q hm)
  rw [Finset.prod_singleton] at hsg
  have hb := hsg.trans hX
  dsimp [f] at hb
  have hbz := hNq z hz
  have hc : (1 : ℚ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨z,hz⟩
  rw [div_le_iff₀ (by linarith)] at hb
  have hrat : (2100 : ℚ) ≤ z := by
    by_contra! h
    -- z is integral; the rational lower bound is 2100 exactly.
    linarith
  exact_mod_cast hrat

theorem modfactor {p b d : ℕ} (h : (b : ZMod p)^d+1 = 0) : p ∣ b^d+1 :=
  (ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using h)


/-- Exact linear budget, stronger than the uniform lower bound 2100. -/
theorem linear_budget {S : Finset ℕ}
    (hN : ∀ z ∈ S, S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    {z : ℕ} (hz : z ∈ S) : 2101*S.card+6299 ≤ 4*z := by
  let f (q : ℕ) := ((q : ℚ)+1)/((q : ℚ)-2-(S.card : ℚ))
  have hNq (q : ℕ) (hq : q ∈ S) : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hN q hq
  have h1 (q : ℕ) (hq : q ∈ S) : 1 ≤ f q := by
    dsimp [f]
    have hh := hNq q hq
    rw [le_div_iff₀ (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hsg := Finset.prod_le_prod_of_subset_of_one_le (f := f)
    (Finset.singleton_subset_iff.mpr hz)
    (fun q hm => le_trans zero_le_one (h1 q ((Finset.singleton_subset_iff.mpr hz) hm)))
    (fun q hm _ => h1 q hm)
  rw [Finset.prod_singleton] at hsg
  have hb := hsg.trans hX
  dsimp [f] at hb
  have hbz := hNq z hz
  rw [div_le_iff₀ (by linarith)] at hb
  have hrat : (2101 : ℚ)*(S.card : ℚ)+6299 ≤ 4*(z : ℚ) := by linarith
  exact_mod_cast hrat

/-- The product cost of any known subset at a lower bound on total cardinality. -/
theorem subset_budget {S T : Finset ℕ}
    (hN : ∀ z ∈ S, S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hTS : T ⊆ S) {t : ℕ} (ht : t ≤ S.card) :
    ∏ z ∈ T, (((z : ℚ)+1)/((z : ℚ)-2-(t : ℚ))) ≤ 2101/2097 := by
  let f (q : ℕ) := ((q : ℚ)+1)/((q : ℚ)-2-(S.card : ℚ))
  let g (q : ℕ) := ((q : ℚ)+1)/((q : ℚ)-2-(t : ℚ))
  have hNq (q : ℕ) (hq : q ∈ S) : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hN q hq
  have htq : (t : ℚ) ≤ S.card := by exact_mod_cast ht
  have h1 (q : ℕ) (hq : q ∈ S) : 1 ≤ f q := by
    dsimp [f]
    have hh := hNq q hq
    rw [le_div_iff₀ (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hfg : ∏ q ∈ T, g q ≤ ∏ q ∈ T, f q := by
    apply Finset.prod_le_prod
    · intro q hq
      dsimp [g]
      have hh := hNq q (hTS hq)
      exact div_nonneg (by positivity) (by linarith)
    · intro q hq
      dsimp [f,g]
      have hh := hNq q (hTS hq)
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  exact hfg.trans ((Finset.prod_le_prod_of_subset_of_one_le hTS
    (fun q hq => zero_le_one.trans (h1 q (hTS hq))) (fun q hq _ => h1 q hq)).trans hX)

theorem cap121 {S : Finset ℕ} (hN : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hF : 65537 ∈ S) : S.card ≤ 121 := by
  have h := linear_budget hN hX hF
  omega

theorem cap61 {S : Finset ℕ} (hN : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hF : 65537 ∈ S) (hG : 70657 ∈ S) : S.card ≤ 61 := by
  by_contra! h
  have hh := subset_budget hN hX (T := {65537,70657})
    (Finset.insert_subset hF (Finset.singleton_subset_iff.mpr hG)) (t := 62) h
  norm_num [Finset.prod_insert,Finset.prod_singleton] at hh

theorem simple_of_budget {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hN : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpl : p < 2100) (hpn : p ∣ n) :
    n.factorization p = 1 := by
  have hlo := hp.factorization_pos_of_dvd hn.2.ne' hpn
  have hhi : ¬ 2 ≤ n.factorization p := fun h => (Nat.not_le_of_lt hpl)
    (lower_kernel hN hX ((hS p).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩))
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hhi)) hlo

theorem no_square_small {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hN : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 2100) : ¬ p^2 ∣ n :=
  fun hs => (Nat.not_le_of_lt hlt) (lower_kernel hN hX ((hS p).mpr ⟨hp,hp2,hs⟩))

theorem absent_small {n : ℕ}
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    {p : ℕ} (hp : p.Prime) (hlt : p < 152)
    (hnot : p ∉ ([2,3,5,7,19,31] : List ℕ)) : ¬ p ∣ n := by
  intro hd
  exact hnot (by simpa using hsmall p hp hd hlt)

theorem kernel_donor {n b p k : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hb : b ∈ S) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdiv : p ∣ b^k+1) (he : n.factorization b % (2*k)=k) : p ∣ n :=
  component hn ((hS _).mp hb).1 (dvd_trans (dvd_pow_self b (by decide : (2:ℕ) ≠ 0)) ((hS _).mp hb).2.2)
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
    (by simpa only [Nat.add_comm] using lift_residue hdiv he)

theorem kernel_force {n b p k d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hb : b ∈ S) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdiv : p ∣ b^k+1) (he : n.factorization b % (2*k)=k)
    (hd2 : d.Coprime 2) (hpd : d ∣ p+1) (hmiss : ¬ d ∣ n) :
    p ∈ S ∧ Even (n.factorization p) := by
  have hpn := kernel_donor hn hS hb hp hp2 hdiv he
  have hev := even_of_missing hn hp hpn hd2 hpd hmiss
  exact ⟨(hS p).mpr ⟨hp,hp2,square_of_positive_even hn hp hpn hev⟩,hev⟩

/-- If a donor leads to a prime whose odd divisor is forbidden, one of the two
successive primes must be a repeated prime. No assumption on parity is needed. -/
theorem two_step_kernel {n p q d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ∣ p+1)
    (hd2 : d.Coprime 2) (hdq : d ∣ q+1) (hmiss : ¬ d ∣ n) :
    p ∈ S ∨ q ∈ S := by
  by_cases hps : p ∈ S
  · exact Or.inl hps
  · right
    have hns : ¬ p^2 ∣ n := fun h => hps ((hS p).mpr ⟨hp,hp2,h⟩)
    have hlo := hp.factorization_pos_of_dvd hn.2.ne' hpn
    have hhi := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hns
    have hpe : n.factorization p=1 := Nat.le_antisymm
      (Nat.le_of_lt_succ (Nat.lt_of_not_ge hhi)) hlo
    have hqn := component hn hp hpn ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
      (by simpa [hpe,Nat.add_comm] using hqp)
    exact (hS q).mpr ⟨hq,hq2,square_of_positive_even hn hq hqn
      (even_of_missing hn hq hqn hd2 hdq hmiss)⟩


def base6 : Finset ℕ := {65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}

theorem base_card : base6.card = 6 := by decide

theorem new_card {S : Finset ℕ} (hbase : base6 ⊆ S) {p : ℕ}
    (hp : p ∉ base6) (hps : p ∈ S) : 7 ≤ S.card := by
  have hh := Finset.card_le_card (Finset.insert_subset hps hbase)
  rw [Finset.card_insert_of_notMem hp,base_card] at hh
  exact hh

theorem no_new_small {S : Finset ℕ} (hbase : base6 ⊆ S)
    (hN : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    {p : ℕ} (hp : p ∉ base6) (hlt : p < 5252) : p ∉ S := by
  intro hps
  have hc := new_card hbase hp hps
  have hb := linear_budget hN hX hps
  omega


theorem cap_base {S : Finset ℕ} (hbase : base6 ⊆ S)
    (hN : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) :
    S.card ≤ 119 := by
  by_contra! h
  have hF : 65537 ∈ S := hbase (by decide)
  have hG : 4365089 ∈ S := hbase (by decide)
  have hsub : ({65537,4365089} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hF,hG⟩
  have hh := subset_budget hN hX hsub (t := 120) h
  norm_num [Finset.prod_insert,Finset.prod_singleton] at hh

theorem cap_base_84589 {S : Finset ℕ} (hbase : base6 ⊆ S)
    (hN : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hp : 84589 ∈ S) : S.card ≤ 66 := by
  by_contra! h
  have hF : 65537 ∈ S := hbase (by decide)
  have hG : 4365089 ∈ S := hbase (by decide)
  have hsub : ({65537,4365089,84589} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hF,hG,hp⟩
  have hh := subset_budget hN hX hsub (t := 67) h
  norm_num [Finset.prod_insert,Finset.prod_singleton] at hh

theorem cap_base_87121 {S : Finset ℕ} (hbase : base6 ⊆ S)
    (hN : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hp : 87121 ∈ S) : S.card ≤ 67 := by
  by_contra! h
  have hF : 65537 ∈ S := hbase (by decide)
  have hG : 4365089 ∈ S := hbase (by decide)
  have hsub : ({65537,4365089,87121} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hF,hG,hp⟩
  have hh := subset_budget hN hX hsub (t := 68) h
  norm_num [Finset.prod_insert,Finset.prod_singleton] at hh
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem low16_constraints {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hN : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hbase : base6 ⊆ S)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) :
    S.card ≤ 119 ∧
    Even (n.factorization 4365089) ∧
    n.factorization 4365089 % 16 ≠ 8 ∧
    n.factorization 4365089 % 32 ≠ 16 ∧
    n.factorization 4365089 % 64 ≠ 32 ∧
    n.factorization 4365089 % 256 ≠ 128 ∧
    (n.factorization 4365089 % 4 = 2 → S.card ≤ 66) ∧
    (n.factorization 4365089 % 8 = 4 → S.card ≤ 67) ∧
    8 ∣ n.factorization 58689313 ∧
    n.factorization 58689313 % 32 ≠ 16 ∧
    n.factorization 58689313 % 64 ≠ 32 ∧
    16 ∣ n.factorization 38899171806337 ∧
    n.factorization 38899171806337 % 64 ≠ 32 ∧
    n.factorization 38899171806337 % 256 ≠ 128 ∧
    4 ∣ n.factorization 731762088686190817 ∧
    n.factorization 731762088686190817 % 16 ≠ 8 ∧
    n.factorization 731762088686190817 % 32 ≠ 16 ∧
    n.factorization 731762088686190817 % 128 ≠ 64 ∧
    16 ∣ n.factorization 7941317009635833532183463618657 ∧
    n.factorization 7941317009635833532183463618657 % 128 ≠ 64 ∧
    n.factorization 7941317009635833532183463618657 % 256 ≠ 128 := by
  have h5e := simple_of_budget hn hS hN hX (by decide : Nat.Prime 5) (by decide) (by decide) h5
  have h19e := simple_of_budget hn hS hN hX (by decide : Nat.Prime 19) (by decide) (by decide) h19
  have h5m := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,hn.2.ne'⟩
  have h19m := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,hn.2.ne'⟩
  have h3from : 3 ∣ 5^n.factorization 5+1 := by rw [h5e]; decide
  have h5from : 5 ∣ 19^n.factorization 19+1 := by rw [h19e]; decide
  have direct {b p k : ℕ} (hb : b ∈ base6) (hp : p.Prime) (hp2 : p ≠ 2)
      (hd : p ∣ b^k+1) (hpSmall : p < 152) (hpBad : p ∉ ([2,3,5,7,19,31] : List ℕ)) :
      n.factorization b % (2*k) ≠ k := fun he =>
    absent_small hsmall hp hpSmall hpBad (kernel_donor hn hS (hbase hb) hp hp2 hd he)
  have drop {b p k d : ℕ} (hb : b ∈ base6) (hp : p.Prime) (hp2 : p ≠ 2)
      (hd : p ∣ b^k+1) (hd2 : d.Coprime 2) (hpd : d ∣ p+1) (hmiss : ¬ d ∣ n)
      (hpNew : p ∉ base6) (hpSmall : p < 5252) :
      n.factorization b % (2*k) ≠ k := fun he =>
    no_new_small hbase hN hX hpNew hpSmall
      (kernel_force hn hS (hbase hb) hp hp2 hd he hd2 hpd hmiss).1
  have coll {b p k d c : ℕ} (hb : b ∈ base6) (hp : p.Prime) (hp2 : p ≠ 2)
      (hd : p ∣ b^k+1) (hdodd : Odd d) (hdcap : ¬ d^2 ∣ n)
      (hcm : c ∈ n.primeFactors) (hcfrom : d ∣ c^n.factorization c+1)
      (hpc : p ≠ c) (hpd : d ∣ p+1) (hpNew : p ∉ base6) (hpSmall : p < 5252) :
      n.factorization b % (2*k) ≠ k := by
    intro he
    have hpn := kernel_donor hn hS (hbase hb) hp hp2 hd he
    have hev := even_of_collision hn hp hpn hdodd hdcap hcm hcfrom hpc hpd
    exact no_new_small hbase hN hX hpNew hpSmall
      ((hS p).mpr ⟨hp,hp2,square_of_positive_even hn hp hpn hev⟩)
  have a1 : n.factorization 4365089 % 2 ≠ 1 := direct (b:=4365089) (p:=17) (k:=1) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have a8 : n.factorization 4365089 % 16 ≠ 8 := direct (b:=4365089) (p:=97) (k:=8) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have a16 : n.factorization 4365089 % 32 ≠ 16 := drop (b:=4365089) (p:=193) (k:=16) (d:=97) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_small hsmall (by decide) (by decide) (by decide)) (by decide) (by decide)
  have a32 : n.factorization 4365089 % 64 ≠ 32 := drop (b:=4365089) (p:=769) (k:=32) (d:=11) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_small hsmall (by decide) (by decide) (by decide)) (by decide) (by decide)
  have a128 : n.factorization 4365089 % 256 ≠ 128 := drop (b:=4365089) (p:=257) (k:=128) (d:=43) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_small hsmall (by decide) (by decide) (by decide)) (by decide) (by decide)
  have b1 : n.factorization 58689313 % 2 ≠ 1 := coll (d:=5) (c:=19) (b:=58689313) (p:=4339) (k:=1) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide)
    (no_square_small hS hN hX (by decide : Nat.Prime 5) (by decide) (by decide)) h19m h5from (by decide) (by decide) (by decide) (by decide)
  have b2 : n.factorization 58689313 % 4 ≠ 2 := direct (b:=58689313) (p:=29) (k:=2) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have b4 : n.factorization 58689313 % 8 ≠ 4 := direct (b:=58689313) (p:=17) (k:=4) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have b16 : n.factorization 58689313 % 32 ≠ 16 := direct (b:=58689313) (p:=97) (k:=16) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have b32 : n.factorization 58689313 % 64 ≠ 32 := drop (b:=58689313) (p:=257) (k:=32) (d:=43) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_small hsmall (by decide) (by decide) (by decide)) (by decide) (by decide)
  have c1 : n.factorization 38899171806337 % 2 ≠ 1 := direct (b:=38899171806337) (p:=23) (k:=1) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have c2 : n.factorization 38899171806337 % 4 ≠ 2 := direct (b:=38899171806337) (p:=37) (k:=2) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have c4 : n.factorization 38899171806337 % 8 ≠ 4 := direct (b:=38899171806337) (p:=113) (k:=4) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have c8 : n.factorization 38899171806337 % 16 ≠ 8 := direct (b:=38899171806337) (p:=17) (k:=8) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have c32 : n.factorization 38899171806337 % 64 ≠ 32 := drop (b:=38899171806337) (p:=193) (k:=32) (d:=97) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_small hsmall (by decide) (by decide) (by decide)) (by decide) (by decide)
  have c128 : n.factorization 38899171806337 % 256 ≠ 128 := drop (b:=38899171806337) (p:=257) (k:=128) (d:=43) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_small hsmall (by decide) (by decide) (by decide)) (by decide) (by decide)
  have d1 : n.factorization 731762088686190817 % 2 ≠ 1 := direct (b:=731762088686190817) (p:=131) (k:=1) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have d2 : n.factorization 731762088686190817 % 4 ≠ 2 := direct (b:=731762088686190817) (p:=13) (k:=2) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have d8 : n.factorization 731762088686190817 % 16 ≠ 8 := direct (b:=731762088686190817) (p:=17) (k:=8) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have d16 : n.factorization 731762088686190817 % 32 ≠ 16 := drop (b:=731762088686190817) (p:=769) (k:=16) (d:=11) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_small hsmall (by decide) (by decide) (by decide)) (by decide) (by decide)
  have d64 : n.factorization 731762088686190817 % 128 ≠ 64 := drop (b:=731762088686190817) (p:=257) (k:=64) (d:=43) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_small hsmall (by decide) (by decide) (by decide)) (by decide) (by decide)
  have f2 : n.factorization 7941317009635833532183463618657 % 4 ≠ 2 := direct (b:=7941317009635833532183463618657) (p:=29) (k:=2) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have f4 : n.factorization 7941317009635833532183463618657 % 8 ≠ 4 := direct (b:=7941317009635833532183463618657) (p:=97) (k:=4) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
  have f8 : n.factorization 7941317009635833532183463618657 % 16 ≠ 8 := drop (b:=7941317009635833532183463618657) (p:=593) (k:=8) (d:=11) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_small hsmall (by decide) (by decide) (by decide)) (by decide) (by decide)
  have f64 : n.factorization 7941317009635833532183463618657 % 128 ≠ 64 := drop (b:=7941317009635833532183463618657) (p:=257) (k:=64) (d:=43) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_small hsmall (by decide) (by decide) (by decide)) (by decide) (by decide)
  have f128 : n.factorization 7941317009635833532183463618657 % 256 ≠ 128 := drop (b:=7941317009635833532183463618657) (p:=769) (k:=128) (d:=11) (by decide) (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_small hsmall (by decide) (by decide) (by decide)) (by decide) (by decide)

  have hFmem : 7941317009635833532183463618657 ∈ S := hbase (by decide)
  have hFp := ((hS _).mp hFmem).1
  have hFdiv : 7941317009635833532183463618657 ∣ n := dvd_trans (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)) ((hS _).mp hFmem).2.2
  have f1 := even_of_collision hn hFp hFdiv (by decide : Odd 3)
    (no_square_small hS hN hX (by decide : Nat.Prime 3) (by decide) (by decide))
    h5m h3from (by decide) (by decide)

  have capA2 (he : n.factorization 4365089 % 4 = 2) : S.card ≤ 66 :=
    cap_base_84589 hbase hN hX
      (kernel_force hn hS (hbase (by decide : 4365089 ∈ base6)) (p:=84589) (k:=2) (d:=11)
        (by norm_num) (by decide) (modfactor (by reduce_mod_char)) he (by decide) (by decide)
        (absent_small hsmall (by decide) (by decide) (by decide))).1
  have capA4 (he : n.factorization 4365089 % 8 = 4) : S.card ≤ 67 :=
    cap_base_87121 hbase hN hX
      (kernel_force hn hS (hbase (by decide : 4365089 ∈ base6)) (p:=87121) (k:=4) (d:=127)
        (by norm_num) (by decide) (modfactor (by reduce_mod_char)) he (by decide) (by decide)
        (absent_small hsmall (by decide) (by decide) (by decide))).1
  have aeven : Even (n.factorization 4365089) := Nat.even_iff.mpr (by
    clear * - a1
    omega)
  have b8 : 8 ∣ n.factorization 58689313 := by
    clear * - b1 b2 b4
    omega
  have c16 : 16 ∣ n.factorization 38899171806337 := by
    clear * - c1 c2 c4 c8
    omega
  have d4 : 4 ∣ n.factorization 731762088686190817 := by
    clear * - d1 d2
    omega
  have f16 : 16 ∣ n.factorization 7941317009635833532183463618657 := by
    have feven := Nat.even_iff.mp f1
    clear * - feven f2 f4 f8
    omega
  exact ⟨cap_base hbase hN hX,aeven,a8,a16,a32,a128,capA2,capA4,b8,b16,b32,c16,c32,c128,d4,d8,d16,d64,f16,f64,f128⟩

end OMA.Low65537


-- 26 verified modular obstructions, quantitative six-prime budget and gap.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R1.H2 := by
  intro n S hn hS hN hX hbase hsmall h5 h19
  have hB : OMA.Low65537.base6 ⊆ S := by
    simpa [OMA.Low65537.base6] using hbase
  have hfacts := OMA.Low65537.low16_constraints hn hS hN hX hB hsmall h5 h19
  have hnew : ∀ p ∈ S, p ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) → 5252 ≤ p := by
    intro p hp hnot
    apply Nat.le_of_not_lt
    intro hp_lt
    have hb : p ∉ OMA.Low65537.base6 := by simpa [OMA.Low65537.base6] using hnot
    exact OMA.Low65537.no_new_small hB hN hX hb hp_lt hp
  rcases hfacts with ⟨hcard, _, _, _, _, _, h66, h67, h8, _, _, h16, _, _, h4, _, _, _, h16b, _, _⟩
  exact ⟨hcard,hnew,h66,h67,h8,h16,h4,h16b⟩
