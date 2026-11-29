import FormalConjectures.ErdosProblems.«1052»
import Mathlib.Tactic
import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.NumberTheory.LucasPrimality

namespace UPNDyadic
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

set_option maxHeartbeats 3000000 in
theorem root79 (e : ℕ) (h : e % 32 = 16) :
    1021793 ∣ 79^e+1 := by
  apply lift_root (d := 16) _ h
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem root11 (e : ℕ) (h : e % 512 = 256) :
    15190529 ∣ 11^e+1 := by
  apply lift_root (d := 256) _ h
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem root19 (e : ℕ) (h : e % 262144 = 131072) :
    52166657 ∣ 19^e+1 := by
  apply lift_root (d := 131072) _ h

  have h0 : (19 : ZMod 52166657)^1 = 19 := by
    decide +kernel
  have h1 : (19 : ZMod 52166657)^2 = 361 := by
    rw [show (2 : ℕ) = 1 * 2 by norm_num, pow_mul, h0]
    decide +kernel
  have h2 : (19 : ZMod 52166657)^4 = 130321 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h1]
    decide +kernel
  have h3 : (19 : ZMod 52166657)^8 = 29399516 := by
    rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, h2]
    decide +kernel
  have h4 : (19 : ZMod 52166657)^16 = 42197950 := by
    rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, h3]
    decide +kernel
  have h5 : (19 : ZMod 52166657)^32 = 37333071 := by
    rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, h4]
    decide +kernel
  have h6 : (19 : ZMod 52166657)^64 = 18226043 := by
    rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, h5]
    decide +kernel
  have h7 : (19 : ZMod 52166657)^128 = 31326911 := by
    rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, h6]
    decide +kernel
  have h8 : (19 : ZMod 52166657)^256 = 29654251 := by
    rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, h7]
    decide +kernel
  have h9 : (19 : ZMod 52166657)^512 = 13322233 := by
    rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul, h8]
    decide +kernel
  have h10 : (19 : ZMod 52166657)^1024 = 22160976 := by
    rw [show (1024 : ℕ) = 512 * 2 by norm_num, pow_mul, h9]
    decide +kernel
  have h11 : (19 : ZMod 52166657)^2048 = 2110123 := by
    rw [show (2048 : ℕ) = 1024 * 2 by norm_num, pow_mul, h10]
    decide +kernel
  have h12 : (19 : ZMod 52166657)^4096 = 38400208 := by
    rw [show (4096 : ℕ) = 2048 * 2 by norm_num, pow_mul, h11]
    decide +kernel
  have h13 : (19 : ZMod 52166657)^8192 = 17520755 := by
    rw [show (8192 : ℕ) = 4096 * 2 by norm_num, pow_mul, h12]
    decide +kernel
  have h14 : (19 : ZMod 52166657)^16384 = 23820588 := by
    rw [show (16384 : ℕ) = 8192 * 2 by norm_num, pow_mul, h13]
    decide +kernel
  have h15 : (19 : ZMod 52166657)^32768 = 32810754 := by
    rw [show (32768 : ℕ) = 16384 * 2 by norm_num, pow_mul, h14]
    decide +kernel
  have h16 : (19 : ZMod 52166657)^65536 = 14202896 := by
    rw [show (65536 : ℕ) = 32768 * 2 by norm_num, pow_mul, h15]
    decide +kernel
  have h17 : (19 : ZMod 52166657)^131072 = 52166656 := by
    rw [show (131072 : ℕ) = 65536 * 2 by norm_num, pow_mul, h16]
    decide +kernel
  change (19 : ZMod 52166657)^131072 = -1
  rw [h17]
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem prime79 : Nat.Prime 1021793 := by norm_num

set_option maxHeartbeats 3000000 in
theorem prime11 : Nat.Prime 15190529 := by norm_num

set_option maxHeartbeats 3000000 in
theorem prime19 : Nat.Prime 52166657 := by norm_num

theorem exponent79 {e : ℕ} (he : 16 ∣ e)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ 79^e+1 →
      p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨ p % 3 = 1) :
    256 ∣ e := by
  have h32 : 32 ∣ e := by
    by_contra hn
    have hm : e % 32 = 16 := by omega
    have hh := h 1021793 prime79 (root79 e hm)
    norm_num at hh
  have h64 : 64 ∣ e := by
    by_contra hn
    have hm : e % 64 = 32 := by omega
    have hd : 449 ∣ 79^e+1 := by
      apply lift_root (d := 32) _ hm
      decide +kernel
    have hp : Nat.Prime 449 := by norm_num
    have hh := h 449 hp hd
    norm_num at hh
  have h128 : 128 ∣ e := by
    by_contra hn
    have hm : e % 128 = 64 := by omega
    have hd : 257 ∣ 79^e+1 := by
      apply lift_root (d := 64) _ hm
      decide +kernel
    have hp : Nat.Prime 257 := by norm_num
    have hh := h 257 hp hd
    norm_num at hh
  by_contra hn
  have hm : e % 256 = 128 := by omega
  have hd : 17921 ∣ 79^e+1 := by
    apply lift_root (d := 128) _ hm
    decide +kernel
  have hp : Nat.Prime 17921 := by norm_num
  have hh := h 17921 hp hd
  norm_num at hh



set_option maxHeartbeats 3000000 in
theorem root79a (e : ℕ) (h : e % 512 = 256) :
    2021377 ∣ 79^e+1 := by
  apply lift_root (d := 256) _ h
  change (79 : ZMod 2021377)^256 = -1
  have hh0 : (79 : ZMod 2021377)^1 = 79 := by
    decide +kernel
  have hh1 : (79 : ZMod 2021377)^2 = 6241 := by
    rw [show (2 : ℕ) = 1 * 2 by norm_num, pow_mul, hh0]
    decide +kernel
  have hh2 : (79 : ZMod 2021377)^4 = 543918 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hh1]
    decide +kernel
  have hh3 : (79 : ZMod 2021377)^8 = 74381 := by
    rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, hh2]
    decide +kernel
  have hh4 : (79 : ZMod 2021377)^16 = 24312 := by
    rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, hh3]
    decide +kernel
  have hh5 : (79 : ZMod 2021377)^32 = 831260 := by
    rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, hh4]
    decide +kernel
  have hh6 : (79 : ZMod 2021377)^64 = 1631166 := by
    rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, hh5]
    decide +kernel
  have hh7 : (79 : ZMod 2021377)^128 = 359242 := by
    rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, hh6]
    decide +kernel
  have hh8 : (79 : ZMod 2021377)^256 = 2021376 := by
    rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, hh7]
    decide +kernel
  rw [hh8]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem root79aPrime : Nat.Prime 2021377 := by norm_num

def Allowed (p : ℕ) : Prop :=
  p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨ p % 3 = 1

def GoodRoot (p : ℕ) : Prop :=
  p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨
    (p % 3 = 1 ∧ ∀ q : ℕ, Nat.Prime q → q ∣ p+1 → Allowed q)

lemma goodRoot_allowed {p : ℕ} (h : GoodRoot p) : Allowed p := by
  unfold GoodRoot at h
  unfold Allowed
  tauto

theorem exponent79_strong {e : ℕ} (he : 16 ∣ e)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ 79^e+1 → GoodRoot p) :
    512 ∣ e := by
  have h256 := exponent79 he (fun p hp hd => goodRoot_allowed (h p hp hd))
  by_contra hn
  have hm : e % 512 = 256 := by omega
  have hh := h 2021377 root79aPrime (root79a e hm)
  have hh' : ∀ q : ℕ, Nat.Prime q → q ∣ 2021377+1 → Allowed q := by
    simpa [GoodRoot] using hh
  have bad := hh' 23 (by norm_num) (by norm_num)
  norm_num [Allowed] at bad

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem root79_512 (e : ℕ) (hm : e % 1024 = 512) :
    3259445249 ∣ 79^e+1 := by
  apply lift_root (d := 512) _ hm
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem prime3259445249 : Nat.Prime 3259445249 := by
  norm_num

theorem exponent79_1024 {e : ℕ} (he : 16 ∣ e)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ 79^e+1 → GoodRoot p) :
    1024 ∣ e := by
  have he512 := exponent79_strong he h
  by_contra hn
  have hm : e % 1024 = 512 := by omega
  have hh := goodRoot_allowed (h 3259445249 prime3259445249 (root79_512 e hm))
  norm_num [Allowed] at hh

theorem obstruct512 (e : ℕ) (hm : e % 1024 = 512) :
    ∃ q : ℕ, Nat.Prime q ∧ q % 3 = 2 ∧ q ∣ 79^e+1 := by
  exact ⟨3259445249, prime3259445249, by norm_num, root79_512 e hm⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem root79_1024 (e : ℕ) (hm : e % 2048 = 1024) :
    1652737 ∣ 79^e+1 := by
  apply lift_root (d := 1024) _ hm
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem prime1652737 : Nat.Prime 1652737 := by norm_num

theorem exponent79_2048 {e : ℕ} (he : 16 ∣ e)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ 79^e+1 → GoodRoot p) :
    2048 ∣ e := by
  have he1024 := exponent79_1024 he h
  by_contra hn
  have hm : e % 2048 = 1024 := by omega
  have hh := h 1652737 prime1652737 (root79_1024 e hm)
  have hh' : ∀ q : ℕ, Nat.Prime q → q ∣ 1652737 + 1 → Allowed q := by
    simpa [GoodRoot] using hh
  have bad := hh' 71 (by norm_num) (by norm_num)
  norm_num [Allowed] at bad

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem root79_2048 (e : ℕ) (hm : e % 4096 = 2048) :
    4476929 ∣ 79^e+1 := by
  apply lift_root (d := 2048) _ hm
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem prime4476929 : Nat.Prime 4476929 := by norm_num

theorem exponent79_4096 {e : ℕ} (he : 16 ∣ e)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ 79^e+1 → GoodRoot p) :
    4096 ∣ e := by
  have he2048 := exponent79_2048 he h
  by_contra hn
  have hm : e % 4096 = 2048 := by omega
  have hh := goodRoot_allowed (h 4476929 prime4476929 (root79_2048 e hm))
  norm_num [Allowed] at hh

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem root79_8192 (e : ℕ) (hm : e % 16384 = 8192) :
    65537 ∣ 79^e+1 := by
  apply lift_root (d := 8192) _ hm
  decide +kernel

theorem high_residue_excluded {e : ℕ}
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ 79^e+1 → GoodRoot p) :
    e % 16384 ≠ 8192 := by
  intro hm
  have hh := goodRoot_allowed (h 65537 (by norm_num) (root79_8192 e hm))
  norm_num [Allowed] at hh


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

lemma good_of_upn {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hclass : ∀ p ∈ n.primeFactors,
      p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨
      (n.factorization p = 1 ∧ p % 3 = 1))
    (h79 : 79 ∈ n.primeFactors) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ 79^n.factorization 79 + 1) : GoodRoot q := by
  have hqd : q ∣ 1+79^n.factorization 79 := by simpa [Nat.add_comm] using hd
  rcases source_upn hn h79 hq hqd with h2|hqP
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

theorem exponent79_of_upn {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hclass : ∀ p ∈ n.primeFactors,
      p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨
      (n.factorization p = 1 ∧ p % 3 = 1))
    (h79 : 79 ∈ n.primeFactors) (he : 16 ∣ n.factorization 79) :
    4096 ∣ n.factorization 79 := by
  exact exponent79_4096 he (fun q hq hd => good_of_upn hn hclass h79 hq hd)

end UPNDyadic
