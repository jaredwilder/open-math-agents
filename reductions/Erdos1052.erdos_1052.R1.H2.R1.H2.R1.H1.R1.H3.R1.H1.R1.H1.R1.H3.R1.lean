import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Fermat-F6 branch. The 274177 factor either has even multiplicity or its successor 137089 must have even multiplicity, since an odd power of 137089 would duplicate the supply of 5 from the simple prime 19. The two resulting repeated-prime budgets and modular certificates narrow the remaining uniform estimates. Modular certificate construction and 274177 primality are from the parent reduction. -/

open Finset
namespace OMA.FermatSix
-- Modular power routine and 274177 certificate from parent reduction #45731.
theorem zmod_pow_foldl {m a : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (a : ZMod m) ^ e = (acc : ZMod m) →
    (a : ZMod m) ^ (bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x b => if b then (x * x % m) * a % m else x * x % m) acc : ℕ) : ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * a % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

theorem zmod_pow_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = 1) :
    (a : ZMod p) ^ e = 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he, hr, Nat.cast_one] at h
  exact h

theorem zmod_pow_ne_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 % p ≠ 1 % p) :
    (a : ZMod p) ^ e ≠ 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he] at h
  rw [h]
  exact zmod_ne_one hr

theorem prime_274177 : Nat.Prime 274177 := by
  refine lucas_primality 274177 (5 : ZMod 274177) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 274177) (a := 5) (e := 274176)
      [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false]
      (by decide) (by decide)
  · have e : 274177 - 1 = 2 ^ 8 * (3 ^ 2 * (7 * 17)) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 137088)
        [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)]
        exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 91392)
          [true, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 39168)
            [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false]
            (by decide) (by decide)
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 16128)
            [true, true, true, true, true, true, false, false, false, false, false, false, false, false]
            (by decide) (by decide)


theorem prime_137089 : Nat.Prime 137089 := by
  refine lucas_primality 137089 (11 : ZMod 137089) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 137089) (a := 11) (e := 137088) [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false] (by decide) (by decide)
  · have e : 137089 - 1 = 2 ^ 7 * (3 ^ 2 * (7 * 17)) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 68544) [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false] (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)]
        exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 45696) [true, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false] (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 19584) [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false] (by decide) (by decide)
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 8064) [true, true, true, true, true, true, false, false, false, false, false, false, false] (by decide) (by decide)


end OMA.FermatSix

open Finset
namespace OMA.FermatSix
lemma factor_positive {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hd : p∣n) : 0<n.factorization p :=
  hp.factorization_pos_of_dvd hn hd

lemma supplier {n p q : ℕ} (hn : n ≠ 0) (E : (∏ r∈n.primeFactors, (1+r^n.factorization r))=2*n)
    (hp : p.Prime) (hpn : p∣n) (hq : q.Prime) (hq2 : q≠2)
    (hd : q∣1+p^n.factorization p) : q∣n := by
  have hpF := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩
  have h := hd.trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) hpF)
  rw [E] at h
  exact (hq.dvd_mul.mp h).resolve_left (fun hh => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hh))

lemma two_suppliers {n p r q : ℕ} (hn : n ≠ 0) (E : (∏ r∈n.primeFactors, (1+r^n.factorization r))=2*n)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hq2 : q≠2)
    (hpn : p∣n) (hrn : r∣n) (hne : p≠r)
    (h1 : q∣1+p^n.factorization p) (h2 : q∣1+r^n.factorization r) :
    q^2∣n := by
  have hpF := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩
  have hrF := Nat.mem_primeFactors.mpr ⟨hr,hrn,hn⟩
  have hsub : ({p,r}:Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1+r^n.factorization r) hsub
  rw [Finset.prod_pair hne,E] at hprod
  have hdiv : q^2∣2*n := by
    rw [pow_two]
    exact (mul_dvd_mul h1 h2).trans hprod
  have hc : (q^2).Coprime 2 := Nat.Coprime.pow_left _ ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
  exact hc.dvd_of_dvd_mul_left hdiv

lemma odd_supply {b q e : ℕ} (h : b%q=(q-1)) (hq : 1<q) (he : Odd e) :
    q∣1+b^e := by
  have hb : (b:ZMod q) = -1 := by
    have hd : q∣b+1 := by
      have hm := Nat.mod_add_div b q
      refine ⟨b/q+1,?_⟩
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hh
    linear_combination hh
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hb,he.neg_one_pow]
  norm_num


end OMA.FermatSix

open Finset
namespace OMA.FermatSix
lemma five_simple {n : ℕ} (hn : n ≠ 0)
    {S : Finset ℕ} (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,2100≤z ∧ S.card+3≤z) (h5 : 5∣n) :
    n.factorization 5=1 := by
  have hp := (by decide : Nat.Prime 5).factorization_pos_of_dvd hn h5
  by_contra! hne
  have h5sq : 5^2∣n :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hn).mpr (by omega)
  have h := (hadm 5 ((hS 5).mpr ⟨by decide,by decide,h5sq⟩)).1
  omega

lemma nineteen_simple {n : ℕ} (hn : n ≠ 0)
    {S : Finset ℕ} (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,2100≤z ∧ S.card+3≤z) (h19 : 19∣n) :
    n.factorization 19=1 := by
  have hp := (by decide : Nat.Prime 19).factorization_pos_of_dvd hn h19
  by_contra! hne
  have h19sq : 19^2∣n :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 19) hn).mpr (by omega)
  have h := (hadm 19 ((hS 19).mpr ⟨by decide,by decide,h19sq⟩)).1
  omega


end OMA.FermatSix

open Finset
namespace OMA.FermatSix

lemma force_even_seed {n p q : ℕ} (hn : n ≠ 0)
    (E : (∏ r∈n.primeFactors, (1+r^n.factorization r))=2*n)
    {S : Finset ℕ} (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,2100≤z ∧ S.card+3≤z) (h19 : 19∣n)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p≠2) (hq2 : q≠2)
    (hq19 : q≠19) (hpn : p∣n) (hpq : p%q=q-1) (hq5 : q%5=4) :
    (p∈S ∧ Even (n.factorization p)) ∨
      (q∈S ∧ Even (n.factorization q)) := by
  rcases Nat.even_or_odd (n.factorization p) with he|ho
  · have hpos := factor_positive hn hp hpn
    have hge : 2≤n.factorization p := by obtain ⟨k,hk⟩ := he; omega
    exact Or.inl ⟨(hS _).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn).mpr hge⟩,he⟩
  · have hdiv : q∣1+p^n.factorization p := odd_supply hpq hq.one_lt ho
    have hqn := supplier hn E hp hpn hq hq2 hdiv
    have hpos := factor_positive hn hq hqn
    have he' : Even (n.factorization q) := by
      rcases Nat.even_or_odd (n.factorization q) with he'|ho'
      · exact he'
      · have h5q : 5∣1+q^n.factorization q := odd_supply (q:=5) hq5 (by decide) ho'
        have h519 : 5∣1+19^n.factorization 19 := by
          rw [nineteen_simple hn hS hadm h19]
          decide
        have h5sq := two_suppliers hn E hq (by decide : Nat.Prime 19) (by decide : Nat.Prime 5)
          (by decide) hqn h19 hq19 h5q h519
        have hbad := (hadm 5 ((hS 5).mpr ⟨by decide,by decide,h5sq⟩)).1
        omega
    have hge : 2≤n.factorization q := by obtain ⟨k,hk⟩ := he'; omega
    exact Or.inr ⟨(hS _).mpr ⟨hq,hq2,(hq.pow_dvd_iff_le_factorization hn).mpr hge⟩,he'⟩

end OMA.FermatSix

open Finset
namespace OMA.FermatSix
lemma cap_one {S : Finset ℕ}
    (hadm : ∀ z∈S,2100≤z ∧ S.card+3≤z)
    (hprod : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    {z : ℕ} (hz : z∈S) : 2101*S.card+6299≤4*z := by
  have h1 : ∀ w∈S, (1:ℚ) ≤ ((w:ℚ)+1)/((w:ℚ)-2-(S.card:ℚ)) := by
    intro w hw
    have hw' : (S.card:ℚ)+3≤w := by exact_mod_cast (hadm w hw).2
    rw [one_le_div (by linarith)]
    linarith
  have hsingle : ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)) ≤
      ∏ w∈S,(((w:ℚ)+1)/((w:ℚ)-2-(S.card:ℚ))) := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (s:={z}) (t:=S)
      (Finset.singleton_subset_iff.mpr hz)
      (fun w hw => zero_le_one.trans (h1 w (Finset.singleton_subset_iff.mpr hz hw)))
      (fun w hw _ => h1 w hw)
    simpa using h
  have hle := hsingle.trans hprod
  have hzc : (S.card:ℚ)+3≤z := by exact_mod_cast (hadm z hz).2
  have hden : (0:ℚ)<(z:ℚ)-2-(S.card:ℚ) := by linarith
  rw [div_le_div_iff₀ hden (by norm_num)] at hle
  have hh : (2101:ℚ)*S.card+6299≤4*z := by linarith
  exact_mod_cast hh

lemma cap_seed {n : ℕ} (hn : n ≠ 0) (E : (∏ r∈n.primeFactors, (1+r^n.factorization r))=2*n)
    {S : Finset ℕ} (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,2100≤z ∧ S.card+3≤z)
    (hprod : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (h19 : 19∣n) (h274 : 274177∣n) :
    S.card≤518 ∧ (Odd (n.factorization 274177) → S.card≤257) := by
  have hs : (274177∈S ∧ Even (n.factorization 274177)) ∨ (137089∈S ∧ Even (n.factorization 137089)) := force_even_seed (p:=274177) (q:=137089) hn E hS hadm h19
    prime_274177 prime_137089 (by norm_num) (by norm_num) (by norm_num) h274 (by norm_num) (by norm_num)
  rcases hs with h|h
  · have hc := cap_one hadm hprod h.1
    refine ⟨by omega,?_⟩
    intro ho
    exact False.elim (Nat.not_even_iff_odd.mpr ho h.2)
  · have hc := cap_one hadm hprod h.1
    exact ⟨by omega,fun _ => by omega⟩

end OMA.FermatSix

open Finset
namespace OMA.FermatSix

lemma odd_mul_supply {b d e : ℕ} (hmod : e % (2 * d) = d) :
    1 + b ^ d ∣ 1 + b ^ e := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hmod] at hh
    nlinarith only [hh]
  have ht := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (n := 2 * (e / (2 * d)) + 1) ⟨_, rfl⟩
  rw [one_pow, ← pow_mul, ← he, add_comm, add_comm (b ^ e)] at ht
  exact ht

lemma forbidden_supply {n p q d : ℕ} (hn : n≠0)
    (E : (∏ r∈n.primeFactors, (1+r^n.factorization r))=2*n)
    (hp : p.Prime) (hpn : p∣n) (hq : q.Prime) (hq2 : q≠2)
    (hnq : ¬q∣n) (hd : q∣1+p^d) :
    n.factorization p % (2*d) ≠ d := by
  intro he
  exact hnq (supplier hn E hp hpn hq hq2 (hd.trans (odd_mul_supply he)))

lemma used_five_supply {n p d : ℕ} (hn : n≠0)
    (E : (∏ r∈n.primeFactors, (1+r^n.factorization r))=2*n)
    {S : Finset ℕ} (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,2100≤z ∧ S.card+3≤z)
    (hp : p.Prime) (hpn : p∣n) (hp19 : p≠19) (h19 : 19∣n)
    (hd : 5∣1+p^d) :
    n.factorization p % (2*d) ≠ d := by
  intro he
  have h519 : 5∣1+19^n.factorization 19 := by
    rw [nineteen_simple hn hS hadm h19]
    decide
  have h5 := two_suppliers hn E hp (by decide : Nat.Prime 19) (by decide : Nat.Prime 5)
    (by decide) hpn h19 hp19 (hd.trans (odd_mul_supply he)) h519
  have hf := (hadm 5 ((hS 5).mpr ⟨by decide,by decide,h5⟩)).1
  omega

lemma dvd_pow_add_one_bits {q b d : ℕ} (hq : 1<q) (bits : List Bool)
    (he : bits.foldl (fun x v => if v then 2*x+1 else 2*x) 0 = d)
    (hr : bits.foldl (fun x v => if v then (x*x%q)*b%q else x*x%q) 1 = q-1) :
    q ∣ 1+b^d := by
  have h := zmod_pow_foldl (m:=q) (a:=b) bits 1 0 (by simp)
  rw [he,hr] at h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [h]
  have h1 : (1:ZMod q) + ((q-1:ℕ):ZMod q) = ((q:ℕ):ZMod q) := by
    have he : 1+(q-1)=q := by omega
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod q) he
  rw [h1,ZMod.natCast_self]

end OMA.FermatSix

open Finset
namespace OMA.FermatSix

lemma cert_274177_2 : 5 ∣ 1+274177^2 :=
  dvd_pow_add_one_bits (q:=5) (b:=274177) (d:=2) (by decide) [true, false] (by decide) (by decide)

lemma cert_274177_16 : 97 ∣ 1+274177^16 :=
  dvd_pow_add_one_bits (q:=97) (b:=274177) (d:=16) (by decide) [true, false, false, false, false] (by decide) (by decide)

lemma cert_274177_32 : 193 ∣ 1+274177^32 :=
  dvd_pow_add_one_bits (q:=193) (b:=274177) (d:=32) (by decide) [true, false, false, false, false, false] (by decide) (by decide)

lemma cert_274177_64 : 257 ∣ 1+274177^64 :=
  dvd_pow_add_one_bits (q:=257) (b:=274177) (d:=64) (by decide) [true, false, false, false, false, false, false] (by decide) (by decide)

lemma residue_274177 {n : ℕ} (hn : n≠0)
    (E : (∏ r∈n.primeFactors, (1+r^n.factorization r))=2*n)
    {S : Finset ℕ} (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,2100≤z ∧ S.card+3≤z)
    (hcut : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h19 : 19∣n) (hp : 274177∈S) :
    ∀ d∈({2,16,32,64}:Finset ℕ), n.factorization 274177 % (2*d) ≠ d := by
  obtain ⟨hpr,hp2,hpsq⟩ := (hS _).mp hp
  have hpn : 274177∣n := (dvd_pow_self _ (by decide : 2≠0)).trans hpsq
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact used_five_supply hn E hS hadm hpr hpn (by norm_num) h19 cert_274177_2
  · have hq : ¬ 97∣n := by
      intro hdv
      have hh := hcut 97 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 97) (by norm_num) hq cert_274177_16
  · have hq : ¬ 193∣n := by
      intro hdv
      have hh := hcut 193 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 193) (by norm_num) hq cert_274177_32
  · have hq : ¬ 257∣n := by
      intro hdv
      have hh := hcut 257 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 257) (by norm_num) hq cert_274177_64

lemma cert_137089_1 : 5 ∣ 1+137089^1 :=
  dvd_pow_add_one_bits (q:=5) (b:=137089) (d:=1) (by decide) [true] (by decide) (by decide)

lemma cert_137089_2 : 109 ∣ 1+137089^2 :=
  dvd_pow_add_one_bits (q:=109) (b:=137089) (d:=2) (by decide) [true, false] (by decide) (by decide)

lemma cert_137089_4 : 313 ∣ 1+137089^4 :=
  dvd_pow_add_one_bits (q:=313) (b:=137089) (d:=4) (by decide) [true, false, false] (by decide) (by decide)

lemma cert_137089_16 : 97 ∣ 1+137089^16 :=
  dvd_pow_add_one_bits (q:=97) (b:=137089) (d:=16) (by decide) [true, false, false, false, false] (by decide) (by decide)

lemma cert_137089_128 : 257 ∣ 1+137089^128 :=
  dvd_pow_add_one_bits (q:=257) (b:=137089) (d:=128) (by decide) [true, false, false, false, false, false, false, false] (by decide) (by decide)

lemma residue_137089 {n : ℕ} (hn : n≠0)
    (E : (∏ r∈n.primeFactors, (1+r^n.factorization r))=2*n)
    {S : Finset ℕ} (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,2100≤z ∧ S.card+3≤z)
    (hcut : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h19 : 19∣n) (hp : 137089∈S) :
    ∀ d∈({1,2,4,16,128}:Finset ℕ), n.factorization 137089 % (2*d) ≠ d := by
  obtain ⟨hpr,hp2,hpsq⟩ := (hS _).mp hp
  have hpn : 137089∣n := (dvd_pow_self _ (by decide : 2≠0)).trans hpsq
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · exact used_five_supply hn E hS hadm hpr hpn (by norm_num) h19 cert_137089_1
  · have hq : ¬ 109∣n := by
      intro hdv
      have hh := hcut 109 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 109) (by norm_num) hq cert_137089_2
  · have hq : ¬ 313∣n := by
      intro hdv
      have hh := hcut 313 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 313) (by norm_num) hq cert_137089_4
  · have hq : ¬ 97∣n := by
      intro hdv
      have hh := hcut 97 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 97) (by norm_num) hq cert_137089_16
  · have hq : ¬ 257∣n := by
      intro hdv
      have hh := hcut 257 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 257) (by norm_num) hq cert_137089_128

lemma cert_67280421310721_1 : 109 ∣ 1+67280421310721^1 :=
  dvd_pow_add_one_bits (q:=109) (b:=67280421310721) (d:=1) (by decide) [true] (by decide) (by decide)

lemma cert_67280421310721_2 : 13 ∣ 1+67280421310721^2 :=
  dvd_pow_add_one_bits (q:=13) (b:=67280421310721) (d:=2) (by decide) [true, false] (by decide) (by decide)

lemma cert_67280421310721_4 : 17 ∣ 1+67280421310721^4 :=
  dvd_pow_add_one_bits (q:=17) (b:=67280421310721) (d:=4) (by decide) [true, false, false] (by decide) (by decide)

lemma cert_67280421310721_16 : 449 ∣ 1+67280421310721^16 :=
  dvd_pow_add_one_bits (q:=449) (b:=67280421310721) (d:=16) (by decide) [true, false, false, false, false] (by decide) (by decide)

lemma cert_67280421310721_64 : 257 ∣ 1+67280421310721^64 :=
  dvd_pow_add_one_bits (q:=257) (b:=67280421310721) (d:=64) (by decide) [true, false, false, false, false, false, false] (by decide) (by decide)

lemma residue_67280421310721 {n : ℕ} (hn : n≠0)
    (E : (∏ r∈n.primeFactors, (1+r^n.factorization r))=2*n)
    {S : Finset ℕ} (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,2100≤z ∧ S.card+3≤z)
    (hcut : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h19 : 19∣n) (hp : 67280421310721∈S) :
    ∀ d∈({1,2,4,16,64}:Finset ℕ), n.factorization 67280421310721 % (2*d) ≠ d := by
  obtain ⟨hpr,hp2,hpsq⟩ := (hS _).mp hp
  have hpn : 67280421310721∣n := (dvd_pow_self _ (by decide : 2≠0)).trans hpsq
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · have hq : ¬ 109∣n := by
      intro hdv
      have hh := hcut 109 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 109) (by norm_num) hq cert_67280421310721_1
  · have hq : ¬ 13∣n := by
      intro hdv
      have hh := hcut 13 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 13) (by norm_num) hq cert_67280421310721_2
  · have hq : ¬ 17∣n := by
      intro hdv
      have hh := hcut 17 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 17) (by norm_num) hq cert_67280421310721_4
  · have hq : ¬ 449∣n := by
      intro hdv
      have hh := hcut 449 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 449) (by norm_num) hq cert_67280421310721_16
  · have hq : ¬ 257∣n := by
      intro hdv
      have hh := hcut 257 (by norm_num) hdv (by norm_num)
      norm_num at hh
    exact forbidden_supply hn E hpr hpn (by norm_num : Nat.Prime 257) (by norm_num) hq cert_67280421310721_64

end OMA.FermatSix

open Finset
namespace OMA.FermatSix

lemma seed_cases {n : ℕ} (hn : n≠0)
    (E : (∏ r∈n.primeFactors, (1+r^n.factorization r))=2*n)
    {S : Finset ℕ} (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,2100≤z ∧ S.card+3≤z)
    (hprod : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hcut : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h19 : 19∣n) (h274 : 274177∣n) :
    (274177∈S ∧ Even (n.factorization 274177) ∧ S.card≤518 ∧
      (∀ d∈({2,16,32,64}:Finset ℕ), n.factorization 274177 % (2*d) ≠ d)) ∨
    (137089∈S ∧ Even (n.factorization 137089) ∧ S.card≤257 ∧
      (∀ d∈({1,2,4,16,128}:Finset ℕ), n.factorization 137089 % (2*d) ≠ d)) := by
  have hs := force_even_seed (p:=274177) (q:=137089) hn E hS hadm h19
    prime_274177 prime_137089 (by norm_num) (by norm_num) (by norm_num) h274 (by norm_num) (by norm_num)
  rcases hs with ⟨hp,he⟩|⟨hq,he⟩
  · have hc := cap_one hadm hprod hp
    exact Or.inl ⟨hp,he,by omega,residue_274177 hn E hS hadm hcut h19 hp⟩
  · have hc := cap_one hadm hprod hq
    exact Or.inr ⟨hq,he,by omega,residue_137089 hn E hS hadm hcut h19 hq⟩

end OMA.FermatSix

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
open Finset OMA.FermatSix

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q)) →
    padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n →
    274177 ∣ n → 67280421310721 ∈ S → Even (n.factorization 67280421310721) →
    274177 ∈ S → Even (n.factorization 274177) → S.card ≤ 518 →
    (∀ d∈({2,16,32,64}:Finset ℕ), n.factorization 274177 % (2*d) ≠ d) →
    (∀ d∈({1,2,4,16,64}:Finset ℕ), n.factorization 67280421310721 % (2*d) ≠ d) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q)) →
    padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n →
    274177 ∣ n → 67280421310721 ∈ S → Even (n.factorization 67280421310721) →
    137089 ∈ S → Even (n.factorization 137089) → S.card ≤ 257 →
    (∀ d∈({1,2,4,16,128}:Finset ℕ), n.factorization 137089 % (2*d) ≠ d) →
    (∀ d∈({1,2,4,16,64}:Finset ℕ), n.factorization 67280421310721 % (2*d) ≠ d) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hsq S hS hadm hprod h3 h5 h7 h19 h31 h223 h607 h3967 h3967one hcut hcut2 hmod ha hna h274 hbig hbe
  have hn0 : n≠0 := hn.2.ne'
  have E : (∏ r∈n.primeFactors, (1+r^n.factorization r))=2*n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have hbigmod := residue_67280421310721 hn0 E hS hadm hcut h19 hbig
  rcases seed_cases hn0 E hS hadm hprod hcut h19 h274 with
    ⟨hp,hpe,hcap,hpm⟩|⟨hq,hqe,hcap,hqm⟩
  · exact (hA n hn hsq S hS hadm hprod h3 h5 h7 h19 h31 h223 h607 h3967 h3967one hcut hcut2 hmod ha hna h274 hbig hbe hp hpe hcap hpm hbigmod).trans (le_max_left _ _)
  · exact (hB n hn hsq S hS hadm hprod h3 h5 h7 h19 h31 h223 h607 h3967 h3967one hcut hcut2 hmod ha hna h274 hbig hbe hq hqe hcap hqm hbigmod).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
