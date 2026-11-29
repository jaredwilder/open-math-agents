import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality

namespace UPNCompact

lemma lift_root {q b d e : ℕ} (h : (b : ZMod q)^d = -1)
    (he : e % (2*d) = d) : q ∣ b^e+1 := by
  have he' : e = d * (2 * (e / (2*d)) + 1) := by
    have hdiv := Nat.mod_add_div e (2*d)
    rw [he] at hdiv
    calc
      e = d + (2*d)*(e/(2*d)) := hdiv.symm
      _ = _ := by ring
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [he', pow_mul, h]
  have ho : Odd (2 * (e / (2*d)) + 1) := ⟨e/(2*d), rfl⟩
  rw [ho.neg_one_pow]
  exact neg_add_cancel 1

def Allowed (p : ℕ) : Prop :=
  p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨ p % 3 = 1

def GoodRoot (p : ℕ) : Prop :=
  p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨
    (p % 3 = 1 ∧ ∀ q : ℕ, Nat.Prime q → q ∣ p+1 → Allowed q)

lemma goodRoot_allowed {p : ℕ} (h : GoodRoot p) : Allowed p := by
  unfold GoodRoot at h
  unfold Allowed
  tauto


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem prime_1209139201 : Nat.Prime 1209139201 := by norm_num

private theorem root_19_32768 : (19 : ZMod 1209139201)^32768 = -1 := by
  reduce_mod_char

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem prime_29616504833 : Nat.Prime 29616504833 := by norm_num

private theorem root_19_65536 : (19 : ZMod 29616504833)^65536 = -1 := by
  reduce_mod_char

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem prime_52166657 : Nat.Prime 52166657 := by norm_num

private theorem root_19_131072 : (19 : ZMod 52166657)^131072 = -1 := by
  reduce_mod_char

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem prime1671522942977_short : Nat.Prime 1671522942977 := by
  apply lucas_primality 1671522942977 (3 : ZMod 1671522942977)
  · reduce_mod_char
  · intro q hq hd
    have hf : (1671522942977 : ℕ) - 1 = 2^19 * 3188177 := by norm_num
    rw [hf] at hd
    rcases (hq.dvd_mul).mp hd with hd2|hdL
    · have heq : q=2 :=
        (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd2)
      subst q
      change (3 : ZMod 1671522942977)^835761471488 ≠ 1
      reduce_mod_char
      decide +kernel
    · have heq : q=3188177 :=
        (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3188177)).mp hdL
      subst q
      change (3 : ZMod 1671522942977)^524288 ≠ 1
      reduce_mod_char
      decide +kernel


private theorem prime_1671522942977 : Nat.Prime 1671522942977 := prime1671522942977_short

private theorem root_19_262144 : (19 : ZMod 1671522942977)^262144 = -1 := by
  reduce_mod_char

private theorem exponent_19_bound {e : ℕ} (he : 32768 ∣ e)
    (h : ∀ p : ℕ, p.Prime → p ∣ 19^e+1 → GoodRoot p) :
    524288 ∣ e := by
  have h65536 : 65536 ∣ e := by
    by_contra hn
    have hm : e % 65536 = 32768 := by omega
    have hh := h 1209139201 prime_1209139201
      (lift_root root_19_32768 hm)
    have hs : ∀ r : ℕ, r.Prime → r ∣ 1209139201+1 → Allowed r := by
      simpa [GoodRoot] using hh
    have hv := hs 47 (by norm_num) (by norm_num)
    norm_num [Allowed] at hv
  have h131072 : 131072 ∣ e := by
    by_contra hn
    have hm : e % 131072 = 65536 := by omega
    have hh := h 29616504833 prime_29616504833
      (lift_root root_19_65536 hm)
    have hv := goodRoot_allowed hh
    norm_num [Allowed] at hv
  have h262144 : 262144 ∣ e := by
    by_contra hn
    have hm : e % 262144 = 131072 := by omega
    have hh := h 52166657 prime_52166657
      (lift_root root_19_131072 hm)
    have hv := goodRoot_allowed hh
    norm_num [Allowed] at hv
  by_contra hn
  have hm : e % 524288 = 262144 := by omega
  have hh := h 1671522942977 prime_1671522942977
    (lift_root root_19_262144 hm)
  have hv := goodRoot_allowed hh
  norm_num [Allowed] at hv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem prime_1021793 : Nat.Prime 1021793 := by norm_num

private theorem root_79_16 : (79 : ZMod 1021793)^16 = -1 := by
  reduce_mod_char

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem prime_449 : Nat.Prime 449 := by norm_num

private theorem root_79_32 : (79 : ZMod 449)^32 = -1 := by
  reduce_mod_char

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem prime_257 : Nat.Prime 257 := by norm_num

private theorem root_79_64 : (79 : ZMod 257)^64 = -1 := by
  reduce_mod_char

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem prime_17921 : Nat.Prime 17921 := by norm_num

private theorem root_79_128 : (79 : ZMod 17921)^128 = -1 := by
  reduce_mod_char

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem prime_2021377 : Nat.Prime 2021377 := by norm_num

private theorem root_79_256 : (79 : ZMod 2021377)^256 = -1 := by
  reduce_mod_char

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem prime_3259445249 : Nat.Prime 3259445249 := by norm_num

private theorem root_79_512 : (79 : ZMod 3259445249)^512 = -1 := by
  reduce_mod_char

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem prime_1652737 : Nat.Prime 1652737 := by norm_num

private theorem root_79_1024 : (79 : ZMod 1652737)^1024 = -1 := by
  reduce_mod_char

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem prime_4476929 : Nat.Prime 4476929 := by norm_num

private theorem root_79_2048 : (79 : ZMod 4476929)^2048 = -1 := by
  reduce_mod_char

private theorem exponent_79_bound {e : ℕ} (he : 16 ∣ e)
    (h : ∀ p : ℕ, p.Prime → p ∣ 79^e+1 → GoodRoot p) :
    4096 ∣ e := by
  have h32 : 32 ∣ e := by
    by_contra hn
    have hm : e % 32 = 16 := by omega
    have hh := h 1021793 prime_1021793
      (lift_root root_79_16 hm)
    have hv := goodRoot_allowed hh
    norm_num [Allowed] at hv
  have h64 : 64 ∣ e := by
    by_contra hn
    have hm : e % 64 = 32 := by omega
    have hh := h 449 prime_449
      (lift_root root_79_32 hm)
    have hv := goodRoot_allowed hh
    norm_num [Allowed] at hv
  have h128 : 128 ∣ e := by
    by_contra hn
    have hm : e % 128 = 64 := by omega
    have hh := h 257 prime_257
      (lift_root root_79_64 hm)
    have hv := goodRoot_allowed hh
    norm_num [Allowed] at hv
  have h256 : 256 ∣ e := by
    by_contra hn
    have hm : e % 256 = 128 := by omega
    have hh := h 17921 prime_17921
      (lift_root root_79_128 hm)
    have hs : ∀ r : ℕ, r.Prime → r ∣ 17921+1 → Allowed r := by
      simpa [GoodRoot] using hh
    have hv := hs 29 (by norm_num) (by norm_num)
    norm_num [Allowed] at hv
  have h512 : 512 ∣ e := by
    by_contra hn
    have hm : e % 512 = 256 := by omega
    have hh := h 2021377 prime_2021377
      (lift_root root_79_256 hm)
    have hs : ∀ r : ℕ, r.Prime → r ∣ 2021377+1 → Allowed r := by
      simpa [GoodRoot] using hh
    have hv := hs 23 (by norm_num) (by norm_num)
    norm_num [Allowed] at hv
  have h1024 : 1024 ∣ e := by
    by_contra hn
    have hm : e % 1024 = 512 := by omega
    have hh := h 3259445249 prime_3259445249
      (lift_root root_79_512 hm)
    have hv := goodRoot_allowed hh
    norm_num [Allowed] at hv
  have h2048 : 2048 ∣ e := by
    by_contra hn
    have hm : e % 2048 = 1024 := by omega
    have hh := h 1652737 prime_1652737
      (lift_root root_79_1024 hm)
    have hs : ∀ r : ℕ, r.Prime → r ∣ 1652737+1 → Allowed r := by
      simpa [GoodRoot] using hh
    have hv := hs 71 (by norm_num) (by norm_num)
    norm_num [Allowed] at hv
  by_contra hn
  have hm : e % 4096 = 2048 := by omega
  have hh := h 4476929 prime_4476929
    (lift_root root_79_2048 hm)
  have hv := goodRoot_allowed hh
  norm_num [Allowed] at hv

lemma source_upn {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q.Prime)
    (hd : q ∣ 1+p^n.factorization p) : q = 2 ∨ q ∈ n.primeFactors := by
  have hdprod : 1+p^n.factorization p ∣ ∏ r ∈ n.primeFactors, (1+r^n.factorization r) :=
    Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) hp
  have hdL : q ∣ ∏ r ∈ n.primeFactors, (1+r^n.factorization r) := hd.trans hdprod
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hdL
  rcases (hq.dvd_mul).mp hdL with h2|hqn
  · left
    exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp h2
  · right
    exact Nat.mem_primeFactors.mpr ⟨hq,hqn, by exact hn.2.ne'⟩

lemma supported_allowed {n : ℕ}
    (hclass : ∀ p ∈ n.primeFactors,
      p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨
      (n.factorization p = 1 ∧ p % 3 = 1))
    {p : ℕ} (hp : p ∈ n.primeFactors) : Allowed p := by
  rcases hclass p hp with h2|h11|h17|h19|h41|h53|h79|⟨_,hm⟩
  all_goals simp [Allowed, *]


private lemma good_of_upn {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hclass : ∀ p ∈ n.primeFactors,
      p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨
      (n.factorization p = 1 ∧ p % 3 = 1))
    (hb : b ∈ n.primeFactors) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ b^n.factorization b + 1) : GoodRoot q := by
  have hqd : q ∣ 1+b^n.factorization b := by simpa [Nat.add_comm] using hd
  rcases source_upn hn hb hq hqd with h2|hqP
  · unfold GoodRoot; tauto
  rcases hclass q hqP with h2|h11|h17|h19|h41|h53|h79|⟨heq,hmod⟩
  · unfold GoodRoot; tauto
  · unfold GoodRoot; tauto
  · unfold GoodRoot; tauto
  · unfold GoodRoot; tauto
  · unfold GoodRoot; tauto
  · unfold GoodRoot; tauto
  · unfold GoodRoot; tauto
  have hsucc : ∀ r : ℕ, Nat.Prime r → r ∣ q+1 → Allowed r := by
    intro r hr hrd
    have hd' : r ∣ 1+q^n.factorization q := by simpa [heq, Nat.add_comm] using hrd
    rcases source_upn hn hqP hr hd' with h2|hrP
    · simp [Allowed, h2]
    · exact supported_allowed hclass hrP
  unfold GoodRoot
  tauto

theorem exponent_19_of_upn {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hclass : ∀ p ∈ n.primeFactors,
      p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨
      (n.factorization p = 1 ∧ p % 3 = 1))
    (hb : 19 ∈ n.primeFactors) (he : 32768 ∣ n.factorization 19) :
    524288 ∣ n.factorization 19 := by
  exact exponent_19_bound he (fun q hq hd => good_of_upn hn hclass hb hq hd)

theorem exponent_79_of_upn {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hclass : ∀ p ∈ n.primeFactors,
      p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨
      (n.factorization p = 1 ∧ p % 3 = 1))
    (hb : 79 ∈ n.primeFactors) (he : 16 ∣ n.factorization 79) :
    4096 ∣ n.factorization 79 := by
  exact exponent_79_bound he (fun q hq hd => good_of_upn hn hclass hb hq hd)

end UPNCompact
