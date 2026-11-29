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
theorem root19a (e : ℕ) (h : e % 65536 = 32768) :
    1209139201 ∣ 19^e+1 := by
  apply lift_root (d := 32768) _ h
  change (19 : ZMod 1209139201)^32768 = -1
  have hh0 : (19 : ZMod 1209139201)^1 = 19 := by
    decide +kernel
  have hh1 : (19 : ZMod 1209139201)^2 = 361 := by
    rw [show (2 : ℕ) = 1 * 2 by norm_num, pow_mul, hh0]
    decide +kernel
  have hh2 : (19 : ZMod 1209139201)^4 = 130321 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hh1]
    decide +kernel
  have hh3 : (19 : ZMod 1209139201)^8 = 55614227 := by
    rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, hh2]
    decide +kernel
  have hh4 : (19 : ZMod 1209139201)^16 = 442825559 := by
    rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, hh3]
    decide +kernel
  have hh5 : (19 : ZMod 1209139201)^32 = 606803958 := by
    rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, hh4]
    decide +kernel
  have hh6 : (19 : ZMod 1209139201)^64 = 724531278 := by
    rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, hh5]
    decide +kernel
  have hh7 : (19 : ZMod 1209139201)^128 = 201761913 := by
    rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, hh6]
    decide +kernel
  have hh8 : (19 : ZMod 1209139201)^256 = 120687151 := by
    rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, hh7]
    decide +kernel
  have hh9 : (19 : ZMod 1209139201)^512 = 870114721 := by
    rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul, hh8]
    decide +kernel
  have hh10 : (19 : ZMod 1209139201)^1024 = 791752226 := by
    rw [show (1024 : ℕ) = 512 * 2 by norm_num, pow_mul, hh9]
    decide +kernel
  have hh11 : (19 : ZMod 1209139201)^2048 = 746022561 := by
    rw [show (2048 : ℕ) = 1024 * 2 by norm_num, pow_mul, hh10]
    decide +kernel
  have hh12 : (19 : ZMod 1209139201)^4096 = 247810474 := by
    rw [show (4096 : ℕ) = 2048 * 2 by norm_num, pow_mul, hh11]
    decide +kernel
  have hh13 : (19 : ZMod 1209139201)^8192 = 854814054 := by
    rw [show (8192 : ℕ) = 4096 * 2 by norm_num, pow_mul, hh12]
    decide +kernel
  have hh14 : (19 : ZMod 1209139201)^16384 = 883217263 := by
    rw [show (16384 : ℕ) = 8192 * 2 by norm_num, pow_mul, hh13]
    decide +kernel
  have hh15 : (19 : ZMod 1209139201)^32768 = 1209139200 := by
    rw [show (32768 : ℕ) = 16384 * 2 by norm_num, pow_mul, hh14]
    decide +kernel
  rw [hh15]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem root19aPrime : Nat.Prime 1209139201 := by
  apply lucas_primality 1209139201 (31 : ZMod 1209139201)
  · change (31 : ZMod 1209139201)^1209139200 = 1
    have l0 : (31 : ZMod 1209139201)^1 = 31 := by decide +kernel
    have l1 : (31 : ZMod 1209139201)^2 = 961 := by
      calc
        (31 : ZMod 1209139201)^2 = (31 : ZMod 1209139201)^(1*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l0]
          try decide +kernel
    have l2 : (31 : ZMod 1209139201)^4 = 923521 := by
      calc
        (31 : ZMod 1209139201)^4 = (31 : ZMod 1209139201)^(2*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l1]
          try decide +kernel
    have l3 : (31 : ZMod 1209139201)^9 = 584391605 := by
      calc
        (31 : ZMod 1209139201)^9 = (31 : ZMod 1209139201)^(4*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l2]
          try decide +kernel
    have l4 : (31 : ZMod 1209139201)^18 = 175238892 := by
      calc
        (31 : ZMod 1209139201)^18 = (31 : ZMod 1209139201)^(9*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l3]
          try decide +kernel
    have l5 : (31 : ZMod 1209139201)^36 = 166076931 := by
      calc
        (31 : ZMod 1209139201)^36 = (31 : ZMod 1209139201)^(18*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l4]
          try decide +kernel
    have l6 : (31 : ZMod 1209139201)^72 = 865123067 := by
      calc
        (31 : ZMod 1209139201)^72 = (31 : ZMod 1209139201)^(36*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l5]
          try decide +kernel
    have l7 : (31 : ZMod 1209139201)^144 = 296009605 := by
      calc
        (31 : ZMod 1209139201)^144 = (31 : ZMod 1209139201)^(72*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l6]
          try decide +kernel
    have l8 : (31 : ZMod 1209139201)^288 = 568065056 := by
      calc
        (31 : ZMod 1209139201)^288 = (31 : ZMod 1209139201)^(144*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l7]
          try decide +kernel
    have l9 : (31 : ZMod 1209139201)^576 = 35698389 := by
      calc
        (31 : ZMod 1209139201)^576 = (31 : ZMod 1209139201)^(288*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l8]
          try decide +kernel
    have l10 : (31 : ZMod 1209139201)^1153 = 774737632 := by
      calc
        (31 : ZMod 1209139201)^1153 = (31 : ZMod 1209139201)^(576*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l9]
          try decide +kernel
    have l11 : (31 : ZMod 1209139201)^2306 = 219990019 := by
      calc
        (31 : ZMod 1209139201)^2306 = (31 : ZMod 1209139201)^(1153*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l10]
          try decide +kernel
    have l12 : (31 : ZMod 1209139201)^4612 = 565310717 := by
      calc
        (31 : ZMod 1209139201)^4612 = (31 : ZMod 1209139201)^(2306*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l11]
          try decide +kernel
    have l13 : (31 : ZMod 1209139201)^9225 = 103342404 := by
      calc
        (31 : ZMod 1209139201)^9225 = (31 : ZMod 1209139201)^(4612*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l12]
          try decide +kernel
    have l14 : (31 : ZMod 1209139201)^18450 = 601740374 := by
      calc
        (31 : ZMod 1209139201)^18450 = (31 : ZMod 1209139201)^(9225*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l13]
          try decide +kernel
    have l15 : (31 : ZMod 1209139201)^36900 = 927932083 := by
      calc
        (31 : ZMod 1209139201)^36900 = (31 : ZMod 1209139201)^(18450*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l14]
          try decide +kernel
    have l16 : (31 : ZMod 1209139201)^73800 = 642533340 := by
      calc
        (31 : ZMod 1209139201)^73800 = (31 : ZMod 1209139201)^(36900*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l15]
          try decide +kernel
    have l17 : (31 : ZMod 1209139201)^147600 = 861654301 := by
      calc
        (31 : ZMod 1209139201)^147600 = (31 : ZMod 1209139201)^(73800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l16]
          try decide +kernel
    have l18 : (31 : ZMod 1209139201)^295200 = 289806678 := by
      calc
        (31 : ZMod 1209139201)^295200 = (31 : ZMod 1209139201)^(147600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l17]
          try decide +kernel
    have l19 : (31 : ZMod 1209139201)^590400 = 186123573 := by
      calc
        (31 : ZMod 1209139201)^590400 = (31 : ZMod 1209139201)^(295200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l18]
          try decide +kernel
    have l20 : (31 : ZMod 1209139201)^1180800 = 11793008 := by
      calc
        (31 : ZMod 1209139201)^1180800 = (31 : ZMod 1209139201)^(590400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l19]
          try decide +kernel
    have l21 : (31 : ZMod 1209139201)^2361600 = 1055928245 := by
      calc
        (31 : ZMod 1209139201)^2361600 = (31 : ZMod 1209139201)^(1180800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l20]
          try decide +kernel
    have l22 : (31 : ZMod 1209139201)^4723200 = 970022059 := by
      calc
        (31 : ZMod 1209139201)^4723200 = (31 : ZMod 1209139201)^(2361600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l21]
          try decide +kernel
    have l23 : (31 : ZMod 1209139201)^9446400 = 864752799 := by
      calc
        (31 : ZMod 1209139201)^9446400 = (31 : ZMod 1209139201)^(4723200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l22]
          try decide +kernel
    have l24 : (31 : ZMod 1209139201)^18892800 = 1136942448 := by
      calc
        (31 : ZMod 1209139201)^18892800 = (31 : ZMod 1209139201)^(9446400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l23]
          try decide +kernel
    have l25 : (31 : ZMod 1209139201)^37785600 = 575540998 := by
      calc
        (31 : ZMod 1209139201)^37785600 = (31 : ZMod 1209139201)^(18892800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l24]
          try decide +kernel
    have l26 : (31 : ZMod 1209139201)^75571200 = 678527698 := by
      calc
        (31 : ZMod 1209139201)^75571200 = (31 : ZMod 1209139201)^(37785600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l25]
          try decide +kernel
    have l27 : (31 : ZMod 1209139201)^151142400 = 1161161393 := by
      calc
        (31 : ZMod 1209139201)^151142400 = (31 : ZMod 1209139201)^(75571200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l26]
          try decide +kernel
    have l28 : (31 : ZMod 1209139201)^302284800 = 325921938 := by
      calc
        (31 : ZMod 1209139201)^302284800 = (31 : ZMod 1209139201)^(151142400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l27]
          try decide +kernel
    have l29 : (31 : ZMod 1209139201)^604569600 = 1209139200 := by
      calc
        (31 : ZMod 1209139201)^604569600 = (31 : ZMod 1209139201)^(302284800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l28]
          try decide +kernel
    have l30 : (31 : ZMod 1209139201)^1209139200 = 1 := by
      calc
        (31 : ZMod 1209139201)^1209139200 = (31 : ZMod 1209139201)^(604569600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l29]
          try decide +kernel
    rw [l30]
    try decide +kernel
  · intro q hq hd
    rw [show (1209139201 : ℕ) - 1 = (2^17) * (3^2) * (5^2) * (41^1) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with ((hd | hd) | hd) | hd
    · have hq' : q ∣ 2 := hq.dvd_of_dvd_pow hd
      have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hq'
      subst q
      change (31 : ZMod 1209139201)^604569600 ≠ 1
      have l0 : (31 : ZMod 1209139201)^1 = 31 := by decide +kernel
      have l1 : (31 : ZMod 1209139201)^2 = 961 := by
        calc
          (31 : ZMod 1209139201)^2 = (31 : ZMod 1209139201)^(1*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l0]
            try decide +kernel
      have l2 : (31 : ZMod 1209139201)^4 = 923521 := by
        calc
          (31 : ZMod 1209139201)^4 = (31 : ZMod 1209139201)^(2*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l1]
            try decide +kernel
      have l3 : (31 : ZMod 1209139201)^9 = 584391605 := by
        calc
          (31 : ZMod 1209139201)^9 = (31 : ZMod 1209139201)^(4*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l2]
            try decide +kernel
      have l4 : (31 : ZMod 1209139201)^18 = 175238892 := by
        calc
          (31 : ZMod 1209139201)^18 = (31 : ZMod 1209139201)^(9*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l3]
            try decide +kernel
      have l5 : (31 : ZMod 1209139201)^36 = 166076931 := by
        calc
          (31 : ZMod 1209139201)^36 = (31 : ZMod 1209139201)^(18*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l4]
            try decide +kernel
      have l6 : (31 : ZMod 1209139201)^72 = 865123067 := by
        calc
          (31 : ZMod 1209139201)^72 = (31 : ZMod 1209139201)^(36*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l5]
            try decide +kernel
      have l7 : (31 : ZMod 1209139201)^144 = 296009605 := by
        calc
          (31 : ZMod 1209139201)^144 = (31 : ZMod 1209139201)^(72*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l6]
            try decide +kernel
      have l8 : (31 : ZMod 1209139201)^288 = 568065056 := by
        calc
          (31 : ZMod 1209139201)^288 = (31 : ZMod 1209139201)^(144*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l7]
            try decide +kernel
      have l9 : (31 : ZMod 1209139201)^576 = 35698389 := by
        calc
          (31 : ZMod 1209139201)^576 = (31 : ZMod 1209139201)^(288*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l8]
            try decide +kernel
      have l10 : (31 : ZMod 1209139201)^1153 = 774737632 := by
        calc
          (31 : ZMod 1209139201)^1153 = (31 : ZMod 1209139201)^(576*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l9]
            try decide +kernel
      have l11 : (31 : ZMod 1209139201)^2306 = 219990019 := by
        calc
          (31 : ZMod 1209139201)^2306 = (31 : ZMod 1209139201)^(1153*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l10]
            try decide +kernel
      have l12 : (31 : ZMod 1209139201)^4612 = 565310717 := by
        calc
          (31 : ZMod 1209139201)^4612 = (31 : ZMod 1209139201)^(2306*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l11]
            try decide +kernel
      have l13 : (31 : ZMod 1209139201)^9225 = 103342404 := by
        calc
          (31 : ZMod 1209139201)^9225 = (31 : ZMod 1209139201)^(4612*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l12]
            try decide +kernel
      have l14 : (31 : ZMod 1209139201)^18450 = 601740374 := by
        calc
          (31 : ZMod 1209139201)^18450 = (31 : ZMod 1209139201)^(9225*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l13]
            try decide +kernel
      have l15 : (31 : ZMod 1209139201)^36900 = 927932083 := by
        calc
          (31 : ZMod 1209139201)^36900 = (31 : ZMod 1209139201)^(18450*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l14]
            try decide +kernel
      have l16 : (31 : ZMod 1209139201)^73800 = 642533340 := by
        calc
          (31 : ZMod 1209139201)^73800 = (31 : ZMod 1209139201)^(36900*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l15]
            try decide +kernel
      have l17 : (31 : ZMod 1209139201)^147600 = 861654301 := by
        calc
          (31 : ZMod 1209139201)^147600 = (31 : ZMod 1209139201)^(73800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l16]
            try decide +kernel
      have l18 : (31 : ZMod 1209139201)^295200 = 289806678 := by
        calc
          (31 : ZMod 1209139201)^295200 = (31 : ZMod 1209139201)^(147600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l17]
            try decide +kernel
      have l19 : (31 : ZMod 1209139201)^590400 = 186123573 := by
        calc
          (31 : ZMod 1209139201)^590400 = (31 : ZMod 1209139201)^(295200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l18]
            try decide +kernel
      have l20 : (31 : ZMod 1209139201)^1180800 = 11793008 := by
        calc
          (31 : ZMod 1209139201)^1180800 = (31 : ZMod 1209139201)^(590400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l19]
            try decide +kernel
      have l21 : (31 : ZMod 1209139201)^2361600 = 1055928245 := by
        calc
          (31 : ZMod 1209139201)^2361600 = (31 : ZMod 1209139201)^(1180800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l20]
            try decide +kernel
      have l22 : (31 : ZMod 1209139201)^4723200 = 970022059 := by
        calc
          (31 : ZMod 1209139201)^4723200 = (31 : ZMod 1209139201)^(2361600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l21]
            try decide +kernel
      have l23 : (31 : ZMod 1209139201)^9446400 = 864752799 := by
        calc
          (31 : ZMod 1209139201)^9446400 = (31 : ZMod 1209139201)^(4723200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l22]
            try decide +kernel
      have l24 : (31 : ZMod 1209139201)^18892800 = 1136942448 := by
        calc
          (31 : ZMod 1209139201)^18892800 = (31 : ZMod 1209139201)^(9446400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l23]
            try decide +kernel
      have l25 : (31 : ZMod 1209139201)^37785600 = 575540998 := by
        calc
          (31 : ZMod 1209139201)^37785600 = (31 : ZMod 1209139201)^(18892800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l24]
            try decide +kernel
      have l26 : (31 : ZMod 1209139201)^75571200 = 678527698 := by
        calc
          (31 : ZMod 1209139201)^75571200 = (31 : ZMod 1209139201)^(37785600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l25]
            try decide +kernel
      have l27 : (31 : ZMod 1209139201)^151142400 = 1161161393 := by
        calc
          (31 : ZMod 1209139201)^151142400 = (31 : ZMod 1209139201)^(75571200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l26]
            try decide +kernel
      have l28 : (31 : ZMod 1209139201)^302284800 = 325921938 := by
        calc
          (31 : ZMod 1209139201)^302284800 = (31 : ZMod 1209139201)^(151142400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l27]
            try decide +kernel
      have l29 : (31 : ZMod 1209139201)^604569600 = 1209139200 := by
        calc
          (31 : ZMod 1209139201)^604569600 = (31 : ZMod 1209139201)^(302284800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l28]
            try decide +kernel
      rw [l29]
      try decide +kernel
    · have hq' : q ∣ 3 := hq.dvd_of_dvd_pow hd
      have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hq'
      subst q
      change (31 : ZMod 1209139201)^403046400 ≠ 1
      have l0 : (31 : ZMod 1209139201)^1 = 31 := by decide +kernel
      have l1 : (31 : ZMod 1209139201)^3 = 29791 := by
        calc
          (31 : ZMod 1209139201)^3 = (31 : ZMod 1209139201)^(1*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l0]
            try decide +kernel
      have l2 : (31 : ZMod 1209139201)^6 = 887503681 := by
        calc
          (31 : ZMod 1209139201)^6 = (31 : ZMod 1209139201)^(3*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l1]
            try decide +kernel
      have l3 : (31 : ZMod 1209139201)^12 = 424088557 := by
        calc
          (31 : ZMod 1209139201)^12 = (31 : ZMod 1209139201)^(6*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l2]
            try decide +kernel
      have l4 : (31 : ZMod 1209139201)^24 = 763192757 := by
        calc
          (31 : ZMod 1209139201)^24 = (31 : ZMod 1209139201)^(12*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l3]
            try decide +kernel
      have l5 : (31 : ZMod 1209139201)^48 = 165406221 := by
        calc
          (31 : ZMod 1209139201)^48 = (31 : ZMod 1209139201)^(24*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l4]
            try decide +kernel
      have l6 : (31 : ZMod 1209139201)^96 = 1061689821 := by
        calc
          (31 : ZMod 1209139201)^96 = (31 : ZMod 1209139201)^(48*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l5]
            try decide +kernel
      have l7 : (31 : ZMod 1209139201)^192 = 497702776 := by
        calc
          (31 : ZMod 1209139201)^192 = (31 : ZMod 1209139201)^(96*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l6]
            try decide +kernel
      have l8 : (31 : ZMod 1209139201)^384 = 1033294237 := by
        calc
          (31 : ZMod 1209139201)^384 = (31 : ZMod 1209139201)^(192*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l7]
            try decide +kernel
      have l9 : (31 : ZMod 1209139201)^768 = 362536985 := by
        calc
          (31 : ZMod 1209139201)^768 = (31 : ZMod 1209139201)^(384*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l8]
            try decide +kernel
      have l10 : (31 : ZMod 1209139201)^1537 = 349906350 := by
        calc
          (31 : ZMod 1209139201)^1537 = (31 : ZMod 1209139201)^(768*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l9]
            try decide +kernel
      have l11 : (31 : ZMod 1209139201)^3075 = 444297146 := by
        calc
          (31 : ZMod 1209139201)^3075 = (31 : ZMod 1209139201)^(1537*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l10]
            try decide +kernel
      have l12 : (31 : ZMod 1209139201)^6150 = 270907917 := by
        calc
          (31 : ZMod 1209139201)^6150 = (31 : ZMod 1209139201)^(3075*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l11]
            try decide +kernel
      have l13 : (31 : ZMod 1209139201)^12300 = 383826708 := by
        calc
          (31 : ZMod 1209139201)^12300 = (31 : ZMod 1209139201)^(6150*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) ( _ = _ := by
            rw [pow_add, pow_mul, l11]
            try decide +kernel
      have l13 : (31 : ZMod 1209139201)^12300 = 383826708 := by
        calc
          (31 : ZMod 1209139201)^12300 = (31 : ZMod 1209139201)^(6150*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l12]
            try decide +kernel
      have l14 : (31 : ZMod 1209139201)^24600 = 785716089 := by
        calc
          (31 : ZMod 1209139201)^24600 = (31 : ZMod 1209139201)^(12300*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l13]
            try decide +kernel
      have l15 : (31 : ZMod 1209139201)^49200 = 1112441477 := by
        calc
          (31 : ZMod 1209139201)^49200 = (31 : ZMod 1209139201)^(24600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l14]
            try decide +kernel
      have l16 : (31 : ZMod 1209139201)^98400 = 1060263031 := by
        calc
          (31 : ZMod 1209139201)^98400 = (31 : ZMod 1209139201)^(49200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l15]
            try decide +kernel
      have l17 : (31 : ZMod 1209139201)^196800 = 1170469611 := by
        calc
          (31 : ZMod 1209139201)^196800 = (31 : ZMod 1209139201)^(98400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l16]
            try decide +kernel
      have l18 : (31 : ZMod 1209139201)^393600 = 786587405 := by
        calc
          (31 : ZMod 1209139201)^393600 = (31 : ZMod 1209139201)^(196800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l17]
            try decide +kernel
      have l19 : (31 : ZMod 1209139201)^787200 = 242659365 := by
        calc
          (31 : ZMod 1209139201)^787200 = (31 : ZMod 1209139201)^(393600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l18]
            try decide +kernel
      have l20 : (31 : ZMod 1209139201)^1574400 = 966643676 := by
        calc
          (31 : ZMod 1209139201)^1574400 = (31 : ZMod 1209139201)^(787200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l19]
            try decide +kernel
      have l21 : (31 : ZMod 1209139201)^3148800 = 791400615 := by
        calc
          (31 : ZMod 1209139201)^3148800 = (31 : ZMod 1209139201)^(1574400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l20]
            try decide +kernel
      have l22 : (31 : ZMod 1209139201)^6297600 = 624688482 := by
        calc
          (31 : ZMod 1209139201)^6297600 = (31 : ZMod 1209139201)^(3148800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l21]
            try decide +kernel
      have l23 : (31 : ZMod 1209139201)^12595200 = 69877884 := by
        calc
          (31 : ZMod 1209139201)^12595200 = (31 : ZMod 1209139201)^(6297600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l22]
            try decide +kernel
      have l24 : (31 : ZMod 1209139201)^25190400 = 1053072714 := by
        calc
          (31 : ZMod 1209139201)^25190400 = (31 : ZMod 1209139201)^(12595200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l23]
            try decide +kernel
      have l25 : (31 : ZMod 1209139201)^50380800 = 651116495 := by
        calc
          (31 : ZMod 1209139201)^50380800 = (31 : ZMod 1209139201)^(25190400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l24]
            try decide +kernel
      have l26 : (31 : ZMod 1209139201)^100761600 = 80048666 := by
        calc
          (31 : ZMod 1209139201)^100761600 = (31 : ZMod 1209139201)^(50380800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l25]
            try decide +kernel
      have l27 : (31 : ZMod 1209139201)^201523200 = 470830493 := by
        calc
          (31 : ZMod 1209139201)^201523200 = (31 : ZMod 1209139201)^(100761600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l26]
            try decide +kernel
      have l28 : (31 : ZMod 1209139201)^403046400 = 470830492 := by
        calc
          (31 : ZMod 1209139201)^403046400 = (31 : ZMod 1209139201)^(201523200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l27]
            try decide +kernel
      rw [l28]
      try decide +kernel
    · have hq' : q ∣ 5 := hq.dvd_of_dvd_pow hd
      have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp hq'
      subst q
      change (31 : ZMod 1209139201)^241827840 ≠ 1
      have l0 : (31 : ZMod 1209139201)^1 = 31 := by decide +kernel
      have l1 : (31 : ZMod 1209139201)^3 = 29791 := by
        calc
          (31 : ZMod 1209139201)^3 = (31 : ZMod 1209139201)^(1*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l0]
            try decide +kernel
      have l2 : (31 : ZMod 1209139201)^7 = 911551689 := by
        calc
          (31 : ZMod 1209139201)^7 = (31 : ZMod 1209139201)^(3*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l1]
            try decide +kernel
      have l3 : (31 : ZMod 1209139201)^14 = 69192540 := by
        calc
          (31 : ZMod 1209139201)^14 = (31 : ZMod 1209139201)^(7*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l2]
            try decide +kernel
      have l4 : (31 : ZMod 1209139201)^28 = 369925683 := by
        calc
          (31 : ZMod 1209139201)^28 = (31 : ZMod 1209139201)^(14*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l3]
            try decide +kernel
      have l5 : (31 : ZMod 1209139201)^57 = 1002713478 := by
        calc
          (31 : ZMod 1209139201)^57 = (31 : ZMod 1209139201)^(28*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l4]
            try decide +kernel
      have l6 : (31 : ZMod 1209139201)^115 = 792841392 := by
        calc
          (31 : ZMod 1209139201)^115 = (31 : ZMod 1209139201)^(57*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l5]
            try decide +kernel
      have l7 : (31 : ZMod 1209139201)^230 = 844651382 := by
        calc
          (31 : ZMod 1209139201)^230 = (31 : ZMod 1209139201)^(115*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l6]
            try decide +kernel
      have l8 : (31 : ZMod 1209139201)^461 = 1140706366 := by
        calc
          (31 : ZMod 1209139201)^461 = (31 : ZMod 1209139201)^(230*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l7]
            try decide +kernel
      have l9 : (31 : ZMod 1209139201)^922 = 1160260979 := by
        calc
          (31 : ZMod 1209139201)^922 = (31 : ZMod 1209139201)^(461*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l8]
            try decide +kernel
      have l10 : (31 : ZMod 1209139201)^1845 = 286847580 := by
        calc
          (31 : ZMod 1209139201)^1845 = (31 : ZMod 1209139201)^(922*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l9]
            try decide +kernel
      have l11 : (31 : ZMod 1209139201)^3690 = 866629122 := by
        calc
          (31 : ZMod 1209139201)^3690 = (31 : ZMod 1209139201)^(1845*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l10]
            try decide +kernel
      have l12 : (31 : ZMod 1209139201)^7380 = 1082457000 := by
        calc
          (31 : ZMod 1209139201)^7380 = (31 : ZMod 1209139201)^(3690*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l11]
            try decide +kernel
      have l13 : (31 : ZMod 1209139201)^14760 = 201744635 := by
        calc
          (31 : ZMod 1209139201)^14760 = (31 : ZMod 1209139201)^(7380*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l12]
            try decide +kernel
      have l14 : (31 : ZMod 1209139201)^29520 = 231183773 := by
        calc
          (31 : ZMod 1209139201)^29520 = (31 : ZMod 1209139201)^(14760*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l13]
            try decide +kernel
      have l15 : (31 : ZMod 1209139201)^59040 = 16886688 := by
        calc
          (31 : ZMod 1209139201)^59040 = (31 : ZMod 1209139201)^(29520*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l14]
            try decide +kernel
      have l16 : (31 : ZMod 1209139201)^118080 = 469863107 := by
        calc
          (31 : ZMod 1209139201)^118080 = (31 : ZMod 1209139201)^(59040*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l15]
            try decide +kernel
      have l17 : (31 : ZMod 1209139201)^236160 = 533383105 := by
        calc
          (31 : ZMod 1209139201)^236160 = (31 : ZMod 1209139201)^(118080*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l16]
            try decide +kernel
      have l18 : (31 : ZMod 1209139201)^472320 = 1147364509 := by
        calc
          (31 : ZMod 1209139201)^472320 = (31 : ZMod 1209139201)^(236160*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l17]
            try decide +kernel
      have l19 : (31 : ZMod 1209139201)^944640 = 332404407 := by
        calc
          (31 : ZMod 1209139201)^944640 = (31 : ZMod 1209139201)^(472320*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l18]
            try decide +kernel
      have l20 : (31 : ZMod 1209139201)^1889280 = 698325168 := by
        calc
          (31 : ZMod 1209139201)^1889280 = (31 : ZMod 1209139201)^(944640*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l19]
            try decide +kernel
      have l21 : (31 : ZMod 1209139201)^3778560 = 284390134 := by
        calc
          (31 : ZMod 1209139201)^3778560 = (31 : ZMod 1209139201)^(1889280*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l20]
            try decide +kernel
      have l22 : (31 : ZMod 1209139201)^7557120 = 251748457 := by
        calc
          (31 : ZMod 1209139201)^7557120 = (31 : ZMod 1209139201)^(3778560*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l21]
            try decide +kernel
      have l23 : (31 : ZMod 1209139201)^15114240 = 462233639 := by
        calc
          (31 : ZMod 1209139201)^15114240 = (31 : ZMod 1209139201)^(7557120*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l22]
            try decide +kernel
      have l24 : (31 : ZMod 1209139201)^30228480 = 514292553 := by
        calc
          (31 : ZMod 1209139201)^30228480 = (31 : ZMod 1209139201)^(15114240*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l23]
            try decide +kernel
      have l25 : (31 : ZMod 1209139201)^60456960 = 974480970 := by
        calc
          (31 : ZMod 1209139201)^60456960 = (31 : ZMod 1209139201)^(30228480*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l24]
            try decide +kernel
      have l26 : (31 : ZMod 1209139201)^120913920 = 805657925 := by
        calc
          (31 : ZMod 1209139201)^120913920 = (31 : ZMod 1209139201)^(60456960*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l25]
            try decide +kernel
      have l27 : (31 : ZMod 1209139201)^241827840 = 759827703 := by
        calc
          (31 : ZMod 1209139201)^241827840 = (31 : ZMod 1209139201)^(120913920*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l26]
            try decide +kernel
      rw [l27]
      try decide +kernel
    · have hq' : q ∣ 41 := hq.dvd_of_dvd_pow hd
      have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)).mp hq'
      subst q
      change (31 : ZMod 1209139201)^29491200 ≠ 1
      have l0 : (31 : ZMod 1209139201)^1 = 31 := by decide +kernel
      have l1 : (31 : ZMod 1209139201)^3 = 29791 := by
        calc
          (31 : ZMod 1209139201)^3 = (31 : ZMod 1209139201)^(1*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l0]
            try decide +kernel
      have l2 : (31 : ZMod 1209139201)^7 = 911551689 := by
        calc
          (31 : ZMod 1209139201)^7 = (31 : ZMod 1209139201)^(3*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l1]
            try decide +kernel
      have l3 : (31 : ZMod 1209139201)^14 = 69192540 := by
        calc
          (31 : ZMod 1209139201)^14 = (31 : ZMod 1209139201)^(7*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l2]
            try decide +kernel
      have l4 : (31 : ZMod 1209139201)^28 = 369925683 := by
        calc
          (31 : ZMod 1209139201)^28 = (31 : ZMod 1209139201)^(14*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l3]
            try decide +kernel
      have l5 : (31 : ZMod 1209139201)^56 = 1124471326 := by
        calc
          (31 : ZMod 1209139201)^56 = (31 : ZMod 1209139201)^(28*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l4]
            try decide +kernel
      have l6 : (31 : ZMod 1209139201)^112 = 84123704 := by
        calc
          (31 : ZMod 1209139201)^112 = (31 : ZMod 1209139201)^(56*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l5]
            try decide +kernel
      have l7 : (31 : ZMod 1209139201)^225 = 95879038 := by
        calc
          (31 : ZMod 1209139201)^225 = (31 : ZMod 1209139201)^(112*2+1) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l6]
            try decide +kernel
      have l8 : (31 : ZMod 1209139201)^450 = 821706689 := by
        calc
          (31 : ZMod 1209139201)^450 = (31 : ZMod 1209139201)^(225*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l7]
            try decide +kernel
      have l9 : (31 : ZMod 1209139201)^900 = 1086181778 := by
        calc
          (31 : ZMod 1209139201)^900 = (31 : ZMod 1209139201)^(450*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l8]
            try decide +kernel
      have l10 : (31 : ZMod 1209139201)^1800 = 250694183 := by
        calc
          (31 : ZMod 1209139201)^1800 = (31 : ZMod 1209139201)^(900*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l9]
            try decide +kernel
      have l11 : (31 : ZMod 1209139201)^3600 = 42956369 := by
        calc
          (31 : ZMod 1209139201)^3600 = (31 : ZMod 1209139201)^(1800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l10]
            try decide +kernel
      have l12 : (31 : ZMod 1209139201)^7200 = 440106076 := by
        calc
          (31 : ZMod 1209139201)^7200 = (31 : ZMod 1209139201)^(3600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l11]
            try decide +kernel
      have l13 : (31 : ZMod 1209139201)^14400 = 124579460 := by
        calc
          (31 : ZMod 1209139201)^14400 = (31 : ZMod 1209139201)^(7200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l12]
            try decide +kernel
      have l14 : (31 : ZMod 1209139201)^28800 = 215865588 := by
        calc
          (31 : ZMod 1209139201)^28800 = (31 : ZMod 1209139201)^(14400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l13]
            try decide +kernel
      have l15 : (31 : ZMod 1209139201)^57600 = 457743624 := by
        calc
          (31 : ZMod 1209139201)^57600 = (31 : ZMod 1209139201)^(28800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l14]
            try decide +kernel
      have l16 : (31 : ZMod 1209139201)^115200 = 926066250 := by
        calc
          (31 : ZMod 1209139201)^115200 = (31 : ZMod 1209139201)^(57600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l15]
            try decide +kernel
      have l17 : (31 : ZMod 1209139201)^230400 = 1102941072 := by
        calc
          (31 : ZMod 1209139201)^230400 = (31 : ZMod 1209139201)^(115200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l16]
            try decide +kernel
      have l18 : (31 : ZMod 1209139201)^460800 = 1050298110 := by
        calc
          (31 : ZMod 1209139201)^460800 = (31 : ZMod 1209139201)^(230400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l17]
            try decide +kernel
      have l19 : (31 : ZMod 1209139201)^921600 = 1143795791 := by
        calc
          (31 : ZMod 1209139201)^921600 = (31 : ZMod 1209139201)^(460800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l18]
            try decide +kernel
      have l20 : (31 : ZMod 1209139201)^1843200 = 518288860 := by
        calc
          (31 : ZMod 1209139201)^1843200 = (31 : ZMod 1209139201)^(921600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l19]
            try decide +kernel
      have l21 : (31 : ZMod 1209139201)^3686400 = 521465192 := by
        calc
          (31 : ZMod 1209139201)^3686400 = (31 : ZMod 1209139201)^(1843200*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l20]
            try decide +kernel
      have l22 : (31 : ZMod 1209139201)^7372800 = 467805488 := by
        calc
          (31 : ZMod 1209139201)^7372800 = (31 : ZMod 1209139201)^(3686400*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l21]
            try decide +kernel
      have l23 : (31 : ZMod 1209139201)^14745600 = 1200961852 := by
        calc
          (31 : ZMod 1209139201)^14745600 = (31 : ZMod 1209139201)^(7372800*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l22]
            try decide +kernel
      have l24 : (31 : ZMod 1209139201)^29491200 = 11434898 := by
        calc
          (31 : ZMod 1209139201)^29491200 = (31 : ZMod 1209139201)^(14745600*2+0) := congrArg (fun z : ℕ => (31 : ZMod 1209139201)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l23]
            try decide +kernel
      rw [l24]
      try decide +kernel


set_option maxHeartbeats 3000000 in
theorem root19b (e : ℕ) (h : e % 131072 = 65536) :
    29616504833 ∣ 19^e+1 := by
  apply lift_root (d := 65536) _ h
  change (19 : ZMod 29616504833)^65536 = -1
  have hh0 : (19 : ZMod 29616504833)^1 = 19 := by
    decide +kernel
  have hh1 : (19 : ZMod 29616504833)^2 = 361 := by
    rw [show (2 : ℕ) = 1 * 2 by norm_num, pow_mul, hh0]
    decide +kernel
  have hh2 : (19 : ZMod 29616504833)^4 = 130321 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hh1]
    decide +kernel
  have hh3 : (19 : ZMod 29616504833)^8 = 16983563041 := by
    rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, hh2]
    decide +kernel
  have hh4 : (19 : ZMod 29616504833)^16 = 15995004450 := by
    rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, hh3]
    decide +kernel
  have hh5 : (19 : ZMod 29616504833)^32 = 13201250548 := by
    rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, hh4]
    decide +kernel
  have hh6 : (19 : ZMod 29616504833)^64 = 26617777244 := by
    rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, hh5]
    decide +kernel
  have hh7 : (19 : ZMod 29616504833)^128 = 16382012883 := by
    rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, hh6]
    decide +kernel
  have hh8 : (19 : ZMod 29616504833)^256 = 22582731884 := by
    rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, hh7]
    decide +kernel
  have hh9 : (19 : ZMod 29616504833)^512 = 22736972826 := by
    rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul, hh8]
    decide +kernel
  have hh10 : (19 : ZMod 29616504833)^1024 = 8631199561 := by
    rw [show (1024 : ℕ) = 512 * 2 by norm_num, pow_mul, hh9]
    decide +kernel
  have hh11 : (19 : ZMod 29616504833)^2048 = 26592165030 := by
    rw [show (2048 : ℕ) = 1024 * 2 by norm_num, pow_mul, hh10]
    decide +kernel
  have hh12 : (19 : ZMod 29616504833)^4096 = 26308595011 := by
    rw [show (4096 : ℕ) = 2048 * 2 by norm_num, pow_mul, hh11]
    decide +kernel
  have hh13 : (19 : ZMod 29616504833)^8192 = 12539342245 := by
    rw [show (8192 : ℕ) = 4096 * 2 by norm_num, pow_mul, hh12]
    decide +kernel
  have hh14 : (19 : ZMod 29616504833)^16384 = 20311438511 := by
    rw [show (16384 : ℕ) = 8192 * 2 by norm_num, pow_mul, hh13]
    decide +kernel
  have hh15 : (19 : ZMod 29616504833)^32768 = 2519129769 := by
    rw [show (32768 : ℕ) = 16384 * 2 by norm_num, pow_mul, hh14]
    decide +kernel
  have hh16 : (19 : ZMod 29616504833)^65536 = 29616504832 := by
    rw [show (65536 : ℕ) = 32768 * 2 by norm_num, pow_mul, hh15]
    decide +kernel
  rw [hh16]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem root19bPrime : Nat.Prime 29616504833 := by
  apply lucas_primality 29616504833 (3 : ZMod 29616504833)
  · change (3 : ZMod 29616504833)^29616504832 = 1
    have l0 : (3 : ZMod 29616504833)^1 = 3 := by decide +kernel
    have l1 : (3 : ZMod 29616504833)^3 = 27 := by
      calc
        (3 : ZMod 29616504833)^3 = (3 : ZMod 29616504833)^(1*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l0]
          try decide +kernel
    have l2 : (3 : ZMod 29616504833)^6 = 729 := by
      calc
        (3 : ZMod 29616504833)^6 = (3 : ZMod 29616504833)^(3*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l1]
          try decide +kernel
    have l3 : (3 : ZMod 29616504833)^13 = 1594323 := by
      calc
        (3 : ZMod 29616504833)^13 = (3 : ZMod 29616504833)^(6*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l2]
          try decide +kernel
    have l4 : (3 : ZMod 29616504833)^27 = 14155742906 := by
      calc
        (3 : ZMod 29616504833)^27 = (3 : ZMod 29616504833)^(13*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l3]
          try decide +kernel
    have l5 : (3 : ZMod 29616504833)^55 = 10257976266 := by
      calc
        (3 : ZMod 29616504833)^55 = (3 : ZMod 29616504833)^(27*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l4]
          try decide +kernel
    have l6 : (3 : ZMod 29616504833)^110 = 12246988064 := by
      calc
        (3 : ZMod 29616504833)^110 = (3 : ZMod 29616504833)^(55*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l5]
          try decide +kernel
    have l7 : (3 : ZMod 29616504833)^220 = 4745476598 := by
      calc
        (3 : ZMod 29616504833)^220 = (3 : ZMod 29616504833)^(110*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l6]
          try decide +kernel
    have l8 : (3 : ZMod 29616504833)^441 = 7785635044 := by
      calc
        (3 : ZMod 29616504833)^441 = (3 : ZMod 29616504833)^(220*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l7]
          try decide +kernel
    have l9 : (3 : ZMod 29616504833)^882 = 9645227911 := by
      calc
        (3 : ZMod 29616504833)^882 = (3 : ZMod 29616504833)^(441*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l8]
          try decide +kernel
    have l10 : (3 : ZMod 29616504833)^1765 = 18590885738 := by
      calc
        (3 : ZMod 29616504833)^1765 = (3 : ZMod 29616504833)^(882*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l9]
          try decide +kernel
    have l11 : (3 : ZMod 29616504833)^3530 = 10322329197 := by
      calc
        (3 : ZMod 29616504833)^3530 = (3 : ZMod 29616504833)^(1765*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l10]
          try decide +kernel
    have l12 : (3 : ZMod 29616504833)^7061 = 10564833427 := by
      calc
        (3 : ZMod 29616504833)^7061 = (3 : ZMod 29616504833)^(3530*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l11]
          try decide +kernel
    have l13 : (3 : ZMod 29616504833)^14122 = 13289646644 := by
      calc
        (3 : ZMod 29616504833)^14122 = (3 : ZMod 29616504833)^(7061*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l12]
          try decide +kernel
    have l14 : (3 : ZMod 29616504833)^28244 = 28234024551 := by
      calc
        (3 : ZMod 29616504833)^28244 = (3 : ZMod 29616504833)^(14122*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l13]
          try decide +kernel
    have l15 : (3 : ZMod 29616504833)^56489 = 2770122737 := by
      calc
        (3 : ZMod 29616504833)^56489 = (3 : ZMod 29616504833)^(28244*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l14]
          try decide +kernel
    have l16 : (3 : ZMod 29616504833)^112978 = 24872282867 := by
      calc
        (3 : ZMod 29616504833)^112978 = (3 : ZMod 29616504833)^(56489*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l15]
          try decide +kernel
    have l17 : (3 : ZMod 29616504833)^225956 = 4853536175 := by
      calc
        (3 : ZMod 29616504833)^225956 = (3 : ZMod 29616504833)^(112978*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l16]
          try decide +kernel
    have l18 : (3 : ZMod 29616504833)^451912 = 26404154052 := by
      calc
        (3 : ZMod 29616504833)^451912 = (3 : ZMod 29616504833)^(225956*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l17]
          try decide +kernel
    have l19 : (3 : ZMod 29616504833)^903824 = 28918381713 := by
      calc
        (3 : ZMod 29616504833)^903824 = (3 : ZMod 29616504833)^(451912*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l18]
          try decide +kernel
    have l20 : (3 : ZMod 29616504833)^1807648 = 23)^(451912*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l18]
          try decide +kernel
    have l20 : (3 : ZMod 29616504833)^1807648 = 23433098975 := by
      calc
        (3 : ZMod 29616504833)^1807648 = (3 : ZMod 29616504833)^(903824*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l19]
          try decide +kernel
    have l21 : (3 : ZMod 29616504833)^3615296 = 28927951998 := by
      calc
        (3 : ZMod 29616504833)^3615296 = (3 : ZMod 29616504833)^(1807648*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l20]
          try decide +kernel
    have l22 : (3 : ZMod 29616504833)^7230592 = 28608225603 := by
      calc
        (3 : ZMod 29616504833)^7230592 = (3 : ZMod 29616504833)^(3615296*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l21]
          try decide +kernel
    have l23 : (3 : ZMod 29616504833)^14461184 = 21111066022 := by
      calc
        (3 : ZMod 29616504833)^14461184 = (3 : ZMod 29616504833)^(7230592*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l22]
          try decide +kernel
    have l24 : (3 : ZMod 29616504833)^28922368 = 866577892 := by
      calc
        (3 : ZMod 29616504833)^28922368 = (3 : ZMod 29616504833)^(14461184*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l23]
          try decide +kernel
    have l25 : (3 : ZMod 29616504833)^57844736 = 20930432010 := by
      calc
        (3 : ZMod 29616504833)^57844736 = (3 : ZMod 29616504833)^(28922368*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l24]
          try decide +kernel
    have l26 : (3 : ZMod 29616504833)^115689472 = 9080876247 := by
      calc
        (3 : ZMod 29616504833)^115689472 = (3 : ZMod 29616504833)^(57844736*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l25]
          try decide +kernel
    have l27 : (3 : ZMod 29616504833)^231378944 = 18302829153 := by
      calc
        (3 : ZMod 29616504833)^231378944 = (3 : ZMod 29616504833)^(115689472*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l26]
          try decide +kernel
    have l28 : (3 : ZMod 29616504833)^462757888 = 7543642023 := by
      calc
        (3 : ZMod 29616504833)^462757888 = (3 : ZMod 29616504833)^(231378944*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l27]
          try decide +kernel
    have l29 : (3 : ZMod 29616504833)^925515776 = 27366718423 := by
      calc
        (3 : ZMod 29616504833)^925515776 = (3 : ZMod 29616504833)^(462757888*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l28]
          try decide +kernel
    have l30 : (3 : ZMod 29616504833)^1851031552 = 27088228980 := by
      calc
        (3 : ZMod 29616504833)^1851031552 = (3 : ZMod 29616504833)^(925515776*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l29]
          try decide +kernel
    have l31 : (3 : ZMod 29616504833)^3702063104 = 9305066322 := by
      calc
        (3 : ZMod 29616504833)^3702063104 = (3 : ZMod 29616504833)^(1851031552*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l30]
          try decide +kernel
    have l32 : (3 : ZMod 29616504833)^7404126208 = 2519129769 := by
      calc
        (3 : ZMod 29616504833)^7404126208 = (3 : ZMod 29616504833)^(3702063104*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l31]
          try decide +kernel
    have l33 : (3 : ZMod 29616504833)^14808252416 = 29616504832 := by
      calc
        (3 : ZMod 29616504833)^14808252416 = (3 : ZMod 29616504833)^(7404126208*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l32]
          try decide +kernel
    have l34 : (3 : ZMod 29616504833)^29616504832 = 1 := by
      calc
        (3 : ZMod 29616504833)^29616504832 = (3 : ZMod 29616504833)^(14808252416*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
        _ = _ := by
          rw [pow_add, pow_mul, l33]
          try decide +kernel
    rw [l34]
    try decide +kernel
  · intro q hq hd
    rw [show (29616504833 : ℕ) - 1 = (2^19) * (56489^1) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have hq' : q ∣ 2 := hq.dvd_of_dvd_pow hd
      have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hq'
      subst q
      change (3 : ZMod 29616504833)^14808252416 ≠ 1
      have l0 : (3 : ZMod 29616504833)^1 = 3 := by decide +kernel
      have l1 : (3 : ZMod 29616504833)^3 = 27 := by
        calc
          (3 : ZMod 29616504833)^3 = (3 : ZMod 29616504833)^(1*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l0]
            try decide +kernel
      have l2 : (3 : ZMod 29616504833)^6 = 729 := by
        calc
          (3 : ZMod 29616504833)^6 = (3 : ZMod 29616504833)^(3*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l1]
            try decide +kernel
      have l3 : (3 : ZMod 29616504833)^13 = 1594323 := by
        calc
          (3 : ZMod 29616504833)^13 = (3 : ZMod 29616504833)^(6*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l2]
            try decide +kernel
      have l4 : (3 : ZMod 29616504833)^27 = 14155742906 := by
        calc
          (3 : ZMod 29616504833)^27 = (3 : ZMod 29616504833)^(13*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l3]
            try decide +kernel
      have l5 : (3 : ZMod 29616504833)^55 = 10257976266 := by
        calc
          (3 : ZMod 29616504833)^55 = (3 : ZMod 29616504833)^(27*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l4]
            try decide +kernel
      have l6 : (3 : ZMod 29616504833)^110 = 12246988064 := by
        calc
          (3 : ZMod 29616504833)^110 = (3 : ZMod 29616504833)^(55*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l5]
            try decide +kernel
      have l7 : (3 : ZMod 29616504833)^220 = 4745476598 := by
        calc
          (3 : ZMod 29616504833)^220 = (3 : ZMod 29616504833)^(110*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l6]
            try decide +kernel
      have l8 : (3 : ZMod 29616504833)^441 = 7785635044 := by
        calc
          (3 : ZMod 29616504833)^441 = (3 : ZMod 29616504833)^(220*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l7]
            try decide +kernel
      have l9 : (3 : ZMod 29616504833)^882 = 9645227911 := by
        calc
          (3 : ZMod 29616504833)^882 = (3 : ZMod 29616504833)^(441*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l8]
            try decide +kernel
      have l10 : (3 : ZMod 29616504833)^1765 = 18590885738 := by
        calc
          (3 : ZMod 29616504833)^1765 = (3 : ZMod 29616504833)^(882*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l9]
            try decide +kernel
      have l11 : (3 : ZMod 29616504833)^3530 = 10322329197 := by
        calc
          (3 : ZMod 29616504833)^3530 = (3 : ZMod 29616504833)^(1765*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l10]
            try decide +kernel
      have l12 : (3 : ZMod 29616504833)^7061 = 10564833427 := by
        calc
          (3 : ZMod 29616504833)^7061 = (3 : ZMod 29616504833)^(3530*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l11]
            try decide +kernel
      have l13 : (3 : ZMod 29616504833)^14122 = 13289646644 := by
        calc
          (3 : ZMod 29616504833)^14122 = (3 : ZMod 29616504833)^(7061*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l12]
            try decide +kernel
      have l14 : (3 : ZMod 29616504833)^28244 = 28234024551 := by
        calc
          (3 : ZMod 29616504833)^28244 = (3 : ZMod 29616504833)^(14122*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l13]
            try decide +kernel
      have l15 : (3 : ZMod 29616504833)^56489 = 2770122737 := by
        calc
          (3 : ZMod 29616504833)^56489 = (3 : ZMod 29616504833)^(28244*2+1) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l14]
            try decide +kernel
      have l16 : (3 : ZMod 29616504833)^112978 = 24872282867 := by
        calc
          (3 : ZMod 29616504833)^112978 = (3 : ZMod 29616504833)^(56489*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l15]
            try decide +kernel
      have l17 : (3 : ZMod 29616504833)^225956 = 4853536175 := by
        calc
          (3 : ZMod 29616504833)^225956 = (3 : ZMod 29616504833)^(112978*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l16]
            try decide +kernel
      have l18 : (3 : ZMod 29616504833)^451912 = 26404154052 := by
        calc
          (3 : ZMod 29616504833)^451912 = (3 : ZMod 29616504833)^(225956*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l17]
            try decide +kernel
      have l19 : (3 : ZMod 29616504833)^903824 = 28918381713 := by
        calc
          (3 : ZMod 29616504833)^903824 = (3 : ZMod 29616504833)^(451912*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l18]
            try decide +kernel
      have l20 : (3 : ZMod 29616504833)^1807648 = 23433098975 := by
        calc
          (3 : ZMod 29616504833)^1807648 = (3 : ZMod 29616504833)^(903824*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l19]
            try decide +kernel
      have l21 : (3 : ZMod 29616504833)^3615296 = 28927951998 := by
        calc
          (3 : ZMod 29616504833)^3615296 = (3 : ZMod 29616504833)^(1807648*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l20]
            try decide +kernel
      have l22 : (3 : ZMod 29616504833)^7230592 = 28608225603 := by
        calc
          (3 : ZMod 29616504833)^7230592 = (3 : ZMod 29616504833)^(3615296*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l21]
            try decide +kernel
      have l23 : (3 : ZMod 29616504833)^14461184 = 21111066022 := by
        calc
          (3 : ZMod 29616504833)^14461184 = (3 : ZMod 29616504833)^(7230592*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l22]
            try decide +kernel
      have l24 : (3 : ZMod 29616504833)^28922368 = 866577892 := by
        calc
          (3 : ZMod 29616504833)^28922368 = (3 : ZMod 29616504833)^(14461184*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l23]
            try decide +kernel
      have l25 : (3 : ZMod 29616504833)^57844736 = 20930432010 := by
        calc
          (3 : ZMod 29616504833)^57844736 = (3 : ZMod 29616504833)^(28922368*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l24]
            try decide +kernel
      have l26 : (3 : ZMod 29616504833)^115689472 = 9080876247 := by
        calc
          (3 : ZMod 29616504833)^115689472 = (3 : ZMod 29616504833)^(57844736*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l25]
            try decide +kernel
      have l27 : (3 : ZMod 29616504833)^231378944 = 18302829153 := by
        calc
          (3 : ZMod 29616504833)^231378944 = (3 : ZMod 29616504833)^(115689472*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l26]
            try decide +kernel
      have l28 : (3 : ZMod 29616504833)^462757888 = 7543642023 := by
        calc
          (3 : ZMod 29616504833)^462757888 = (3 : ZMod 29616504833)^(231378944*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l27]
            try decide +kernel
      have l29 : (3 : ZMod 29616504833)^925515776 = 27366718423 := by
        calc
          (3 : ZMod 29616504833)^925515776 = (3 : ZMod 29616504833)^(462757888*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l28]
            try decide +kernel
      have l30 : (3 : ZMod 29616504833)^1851031552 = 27088228980 := by
        calc
          (3 : ZMod 29616504833)^1851031552 = (3 : ZMod 29616504833)^(925515776*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l29]
            try decide +kernel
      have l31 : (3 : ZMod 29616504833)^3702063104 = 9305066322 := by
        calc
          (3 : ZMod 29616504833)^3702063104 = (3 : ZMod 29616504833)^(1851031552*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l30]
            try decide +kernel
      have l32 : (3 : ZMod 29616504833)^7404126208 = 2519129769 := by
        calc
          (3 : ZMod 29616504833)^7404126208 = (3 : ZMod 29616504833)^(3702063104*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l31]
            try decide +kernel
      have l33 : (3 : ZMod 29616504833)^14808252416 = 29616504832 := by
        calc
          (3 : ZMod 29616504833)^14808252416 = (3 : ZMod 29616504833)^(7404126208*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l32]
            try decide +kernel
      rw [l33]
      try decide +kernel
    · have hq' : q ∣ 56489 := hq.dvd_of_dvd_pow hd
      have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 56489)).mp hq'
      subst q
      change (3 : ZMod 29616504833)^524288 ≠ 1
      have l0 : (3 : ZMod 29616504833)^1 = 3 := by decide +kernel
      have l1 : (3 : ZMod 29616504833)^2 = 9 := by
        calc
          (3 : ZMod 29616504833)^2 = (3 : ZMod 29616504833)^(1*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l0]
            try decide +kernel
      have l2 : (3 : ZMod 29616504833)^4 = 81 := by
        calc
          (3 : ZMod 29616504833)^4 = (3 : ZMod 29616504833)^(2*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l1]
            try decide +kernel
      have l3 : (3 : ZMod 29616504833)^8 = 6561 := by
        calc
          (3 : ZMod 29616504833)^8 = (3 : ZMod 29616504833)^(4*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l2]
            try decide +kernel
      have l4 : (3 : ZMod 29616504833)^16 = 43046721 := by
        calc
          (3 : ZMod 29616504833)^16 = (3 : ZMod 29616504833)^(8*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l3]
            try decide +kernel
      have l5 : (3 : ZMod 29616504833)^32 = 4330965530 := by
        calc
          (3 : ZMod 29616504833)^32 = (3 : ZMod 29616504833)^(16*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l4]
            try decide +kernel
      have l6 : (3 : ZMod 29616504833)^64 = 12033397117 := by
        calc
          (3 : ZMod 29616504833)^64 = (3 : ZMod 29616504833)^(32*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l5]
            try decide +kernel
      have l7 : (3 : ZMod 29616504833)^128 = 1931197043 := by
        calc
          (3 : ZMod 29616504833)^128 = (3 : ZMod 29616504833)^(64*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l6]
            try decide +kernel
      have l8 : (3 : ZMod 29616504833)^256 = 1927532732 := by
        calc
          (3 : ZMod 29616504833)^256 = (3 : ZMod 29616504833)^(128*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l7]
            try decide +kernel
      have l9 : (3 : ZMod 29616504833)^512 = 16553858066 := by
        calc
          (3 : ZMod 29616504833)^512 = (3 : ZMod 29616504833)^(256*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l8]
            try decide +kernel
      have l10 : (3 : ZMod 29616504833)^1024 = 18564649148 := by
        calc
          (3 : ZMod 29616504833)^1024 = (3 : ZMod 29616504833)^(512*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l9]
            try decide +kernel
      have l11 : (3 : ZMod 29616504833)^2048 = 17526034375 := by
        calc
          (3 : ZMod 29616504833)^2048 = (3 : ZMod 29616504833)^(1024*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l10]
            try decide +kernel
      have l12 : (3 : ZMod 29616504833)^4096 = 23781135483 := by
        calc
          (3 : ZMod 29616504833)^4096 = (3 : ZMod 29616504833)^(2048*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l11]
            try decide +kernel
      have l13 : (3 : ZMod 29616504833)^8192 = 8420361372 := by
        calc
          (3 : ZMod 29616504833)^8192 = (3 : ZMod 29616504833)^(4096*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l12]
            try decide +kernel
      have l14 : (3 : ZMod 29616504833)^16384 = 15115708667 := by
        calc
          (3 : ZMod 29616504833)^16384 = (3 : ZMod 29616504833)^(8192*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l13]
            try decide +kernel
      have l15 : (3 : ZMod 29616504833)^32768 = 388024635 := by
        calc
          (3 : ZMod 29616504833)^32768 = (3 : ZMod 29616504833)^(16384*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l14]
            try decide +kernel
      have l16 : (3 : ZMod 29616504833)^65536 = 3606585644 := by
        calc
          (3 : ZMod 29616504833)^65536 = (3 : ZMod 29616504833)^(32768*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l15]
            try decide +kernel
      have l17 : (3 : ZMod 29616504833)^131072 = 14358070510 := by
        calc
          (3 : ZMod 29616504833)^131072 = (3 : ZMod 29616504833)^(65536*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l16]
            try decide +kernel
      have l18 : (3 : ZMod 29616504833)^262144 = 12885958178 := by
        calc
          (3 : ZMod 29616504833)^262144 = (3 : ZMod 29616504833)^(131072*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l17]
            try decide +kernel
      have l19 : (3 : ZMod 29616504833)^524288 = 15321664600 := by
        calc
          (3 : ZMod 29616504833)^524288 = (3 : ZMod 29616504833)^(262144*2+0) := congrArg (fun z : ℕ => (3 : ZMod 29616504833)^z) (by norm_num)
          _ = _ := by
            rw [pow_add, pow_mul, l18]
            try decide +kernel
      rw [l19]
      try decide +kernel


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

theorem exponent19_strong {e : ℕ} (he : 32768 ∣ e)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ 19^e+1 → GoodRoot p) :
    262144 ∣ e := by
  have h65536 : 65536 ∣ e := by
    by_contra hn
    have hm : e % 65536 = 32768 := by omega
    have hh := h 1209139201 root19aPrime (root19a e hm)
    have hh' : ∀ q : ℕ, Nat.Prime q → q ∣ 1209139201+1 → Allowed q := by
      simpa [GoodRoot] using hh
    have bad := hh' 47 (by norm_num) (by norm_num)
    norm_num [Allowed] at bad
  have h131072 : 131072 ∣ e := by
    by_contra hn
    have hm : e % 131072 = 65536 := by omega
    have hh := goodRoot_allowed (h 29616504833 root19bPrime (root19b e hm))
    norm_num [Allowed] at hh
  by_contra hn
  have hm : e % 262144 = 131072 := by omega
  have hh := goodRoot_allowed (h 52166657 prime19 (root19 e hm))
  norm_num [Allowed] at hh

end UPNDyadic

theorem prime1671522942977 : Nat.Prime 1671522942977 := by
  have b0 : (3 : ZMod 1671522942977)^1 = 3 := by
    decide +kernel
  have b1 : (3 : ZMod 1671522942977)^3 = 27 := by
    calc
      (3 : ZMod 1671522942977)^3 = (3 : ZMod 1671522942977)^(1*2+1) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b0]
        decide +kernel
  have b2 : (3 : ZMod 1671522942977)^6 = 729 := by
    calc
      (3 : ZMod 1671522942977)^6 = (3 : ZMod 1671522942977)^(3*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b1]
        decide +kernel
  have b3 : (3 : ZMod 1671522942977)^12 = 531441 := by
    calc
      (3 : ZMod 1671522942977)^12 = (3 : ZMod 1671522942977)^(6*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b2]
        decide +kernel
  have b4 : (3 : ZMod 1671522942977)^24 = 282429536481 := by
    calc
      (3 : ZMod 1671522942977)^24 = (3 : ZMod 1671522942977)^(12*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b3]
        decide +kernel
  have b5 : (3 : ZMod 1671522942977)^48 = 1204435439172 := by
    calc
      (3 : ZMod 1671522942977)^48 = (3 : ZMod 1671522942977)^(24*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b4]
        decide +kernel
  have b6 : (3 : ZMod 1671522942977)^97 = 249357513781 := by
    calc
      (3 : ZMod 1671522942977)^97 = (3 : ZMod 1671522942977)^(48*2+1) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b5]
        decide +kernel
  have b7 : (3 : ZMod 1671522942977)^194 = 1184547940999 := by
    calc
      (3 : ZMod 1671522942977)^194 = (3 : ZMod 1671522942977)^(97*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b6]
        decide +kernel
  have b8 : (3 : ZMod 1671522942977)^389 = 901725789670 := by
    calc
      (3 : ZMod 1671522942977)^389 = (3 : ZMod 1671522942977)^(194*2+1) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b7]
        decide +kernel
  have b9 : (3 : ZMod 1671522942977)^778 = 1034381739792 := by
    calc
      (3 : ZMod 1671522942977)^778 = (3 : ZMod 1671522942977)^(389*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b8]
        decide +kernel
  have b10 : (3 : ZMod 1671522942977)^1556 = 351362664852 := by
    calc
      (3 : ZMod 1671522942977)^1556 = (3 : ZMod 1671522942977)^(778*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b9]
        decide +kernel
  have b11 : (3 : ZMod 1671522942977)^3113 = 110389616118 := by
    calc
      (3 : ZMod 1671522942977)^3113 = (3 : ZMod 1671522942977)^(1556*2+1) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b10]
        decide +kernel
  have b12 : (3 : ZMod 1671522942977)^6226 = 1147329697536 := by
    calc
      (3 : ZMod 1671522942977)^6226 = (3 : ZMod 1671522942977)^(3113*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b11]
        decide +kernel
  have b13 : (3 : ZMod 1671522942977)^12453 = 396568546624 := by
    calc
      (3 : ZMod 1671522942977)^12453 = (3 : ZMod 1671522942977)^(6226*2+1) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b12]
        decide +kernel
  have b14 : (3 : ZMod 1671522942977)^24907 = 653432946378 := by
    calc
      (3 : ZMod 1671522942977)^24907 = (3 : ZMod 1671522942977)^(12453*2+1) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b13]
        decide +kernel
  have b15 : (3 : ZMod 1671522942977)^49815 = 1667377227153 := by
    calc
      (3 : ZMod 1671522942977)^49815 = (3 : ZMod 1671522942977)^(24907*2+1) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b14]
        decide +kernel
  have b16 : (3 : ZMod 1671522942977)^99630 = 1416241744921 := by
    calc
      (3 : ZMod 1671522942977)^99630 = (3 : ZMod 1671522942977)^(49815*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b15]
        decide +kernel
  have b17 : (3 : ZMod 1671522942977)^199261 = 1006631187418 := by
    calc
      (3 : ZMod 1671522942977)^199261 = (3 : ZMod 1671522942977)^(99630*2+1) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b16]
        decide +kernel
  have b18 : (3 : ZMod 1671522942977)^398522 = 1062214280826 := by
    calc
      (3 : ZMod 1671522942977)^398522 = (3 : ZMod 1671522971522942977)^(99630*2+1) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b16]
        decide +kernel
  have b18 : (3 : ZMod 1671522942977)^398522 = 1062214280826 := by
    calc
      (3 : ZMod 1671522942977)^398522 = (3 : ZMod 1671522942977)^(199261*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b17]
        decide +kernel
  have b19 : (3 : ZMod 1671522942977)^797044 = 775538499577 := by
    calc
      (3 : ZMod 1671522942977)^797044 = (3 : ZMod 1671522942977)^(398522*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b18]
        decide +kernel
  have b20 : (3 : ZMod 1671522942977)^1594088 = 99264655578 := by
    calc
      (3 : ZMod 1671522942977)^1594088 = (3 : ZMod 1671522942977)^(797044*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b19]
        decide +kernel
  have b21 : (3 : ZMod 1671522942977)^3188177 = 283050668 := by
    calc
      (3 : ZMod 1671522942977)^3188177 = (3 : ZMod 1671522942977)^(1594088*2+1) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b20]
        decide +kernel
  have b22 : (3 : ZMod 1671522942977)^6376354 = 1585998358614 := by
    calc
      (3 : ZMod 1671522942977)^6376354 = (3 : ZMod 1671522942977)^(3188177*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b21]
        decide +kernel
  have b23 : (3 : ZMod 1671522942977)^12752708 = 971606713784 := by
    calc
      (3 : ZMod 1671522942977)^12752708 = (3 : ZMod 1671522942977)^(6376354*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b22]
        decide +kernel
  have b24 : (3 : ZMod 1671522942977)^25505416 = 395062731454 := by
    calc
      (3 : ZMod 1671522942977)^25505416 = (3 : ZMod 1671522942977)^(12752708*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b23]
        decide +kernel
  have b25 : (3 : ZMod 1671522942977)^51010832 = 468690018564 := by
    calc
      (3 : ZMod 1671522942977)^51010832 = (3 : ZMod 1671522942977)^(25505416*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b24]
        decide +kernel
  have b26 : (3 : ZMod 1671522942977)^102021664 = 736890390695 := by
    calc
      (3 : ZMod 1671522942977)^102021664 = (3 : ZMod 1671522942977)^(51010832*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b25]
        decide +kernel
  have b27 : (3 : ZMod 1671522942977)^204043328 = 1521086533219 := by
    calc
      (3 : ZMod 1671522942977)^204043328 = (3 : ZMod 1671522942977)^(102021664*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b26]
        decide +kernel
  have b28 : (3 : ZMod 1671522942977)^408086656 = 974586956678 := by
    calc
      (3 : ZMod 1671522942977)^408086656 = (3 : ZMod 1671522942977)^(204043328*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b27]
        decide +kernel
  have b29 : (3 : ZMod 1671522942977)^816173312 = 755591969048 := by
    calc
      (3 : ZMod 1671522942977)^816173312 = (3 : ZMod 1671522942977)^(408086656*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b28]
        decide +kernel
  have b30 : (3 : ZMod 1671522942977)^1632346624 = 425042894535 := by
    calc
      (3 : ZMod 1671522942977)^1632346624 = (3 : ZMod 1671522942977)^(816173312*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b29]
        decide +kernel
  have b31 : (3 : ZMod 1671522942977)^3264693248 = 811842669154 := by
    calc
      (3 : ZMod 1671522942977)^3264693248 = (3 : ZMod 1671522942977)^(1632346624*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b30]
        decide +kernel
  have b32 : (3 : ZMod 1671522942977)^6529386496 = 878680943125 := by
    calc
      (3 : ZMod 1671522942977)^6529386496 = (3 : ZMod 1671522942977)^(3264693248*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b31]
        decide +kernel
  have b33 : (3 : ZMod 1671522942977)^13058772992 = 1305853294969 := by
    calc
      (3 : ZMod 1671522942977)^13058772992 = (3 : ZMod 1671522942977)^(6529386496*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b32]
        decide +kernel
  have b34 : (3 : ZMod 1671522942977)^26117545984 = 283504567820 := by
    calc
      (3 : ZMod 1671522942977)^26117545984 = (3 : ZMod 1671522942977)^(13058772992*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b33]
        decide +kernel
  have b35 : (3 : ZMod 1671522942977)^52235091968 = 36337470873 := by
    calc
      (3 : ZMod 1671522942977)^52235091968 = (3 : ZMod 1671522942977)^(26117545984*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b34]
        decide +kernel
  have b36 : (3 : ZMod 1671522942977)^104470183936 = 1522466474340 := by
    calc
      (3 : ZMod 1671522942977)^104470183936 = (3 : ZMod 1671522942977)^(52235091968*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b35]
        decide +kernel
  have b37 : (3 : ZMod 1671522942977)^208940367872 = 896519717652 := by
    calc
      (3 : ZMod 1671522942977)^208940367872 = (3 : ZMod 1671522942977)^(104470183936*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b36]
        decide +kernel
  have b38 : (3 : ZMod 1671522942977)^417880735744 = 954254827317 := by
    calc
      (3 : ZMod 1671522942977)^417880735744 = (3 : ZMod 1671522942977)^(208940367872*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b37]
        decide +kernel
  have b39 : (3 : ZMod 1671522942977)^835761471488 = 1671522942976 := by
    calc
      (3 : ZMod 1671522942977)^835761471488 = (3 : ZMod 1671522942977)^(417880735744*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b38]
        decide +kernel
  have b40 : (3 : ZMod 1671522942977)^1671522942976 = 1 := by
    calc
      (3 : ZMod 1671522942977)^1671522942976 = (3 : ZMod 1671522942977)^(835761471488*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, b39]
        decide +kernel
  have hA : (3 : ZMod 1671522942977)^(1671522942977-1) = 1 := by
    change (3 : ZMod 1671522942977)^1671522942976 = 1
    rw [b40]
  have hHalf : (3 : ZMod 1671522942977)^((1671522942977-1)/2) ≠ 1 := by
    change (3 : ZMod 1671522942977)^835761471488 ≠ 1
    rw [b39]
    decide +kernel
  have c0 : (3 : ZMod 1671522942977)^1 = 3 := by
    decide +kernel
  have c1 : (3 : ZMod 1671522942977)^2 = 9 := by
    calc
      (3 : ZMod 1671522942977)^2 = (3 : ZMod 1671522942977)^(1*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c0]
        decide +kernel
  have c2 : (3 : ZMod 1671522942977)^4 = 81 := by
    calc
      (3 : ZMod 1671522942977)^4 = (3 : ZMod 1671522942977)^(2*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c1]
        decide +kernel
  have c3 : (3 : ZMod 1671522942977)^8 = 6561 := by
    calc
      (3 : ZMod 1671522942977)^8 = (3 : ZMod 1671522942977)^(4*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c2]
        decide +kernel
  have c4 : (3 : ZMod 1671522942977)^16 = 43046721 := by
    calc
      (3 : ZMod 1671522942977)^16 = (3 : ZMod 1671522942977)^(8*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c3]
        decide +kernel
  have c5 : (3 : ZMod 1671522942977)^32 = 972768033325 := by
    calc
      (3 : ZMod 1671522942977)^32 = (3 : ZMod 1671522942977)^(16*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c4]
        decide +kernel
  have c6 : (3 : ZMod 1671522942977)^64 = 212941647849 := by
    calc
      (3 : ZMod 1671522942977)^64 = (3 : ZMod 1671522942977)^(32*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c5]
        decide +kernel
  have c7 : (3 : ZMod 1671522942977)^128 = 617855741723 := by
    calc
      (3 : ZMod 1671522942977)^128 = (3 : ZMod 1671522942977)^(64*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c6]
        decide +kernel
  have c8 : (3 : ZMod 1671522942977)^256 = 991695731602 := by
    calc
      (3 : ZMod 1671522942977)^256 = (3 : ZMod 1671522942977)^(128*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c7]
        decide +kernel
  have c9 : (3 : ZMod 1671522942977)^512 = 1624402651469 := by
    calc
      (3 : ZMod 1671522942977)^512 = (3 : ZMod 1671522942977)^(256*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c8]
        decide +kernel
  have c10 : (3 : ZMod 1671522942977)^1024 = 1400219293187 := by
    calc
      (3 : ZMod 1671522942977)^1024 = (3 : ZMod 1671522942977)^(512*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c9]
        decide +kernel
  have c11 : (3 : ZMod 1671522942977)^2048 = 856662286586 := by
    calc
      (3 : ZMod 1671522942977)^2048 = (3 : ZMod 1671522942977)^(1024*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c10]
        decide +kernel
  have c12 : (3 : ZMod 1671522942977)^4096 = 1394963940474 := by
    calc
      (3 : ZMod 1671522942977)^4096 = (3 : ZMod 1671522942977)^(2048*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c11]
        decide +kernel
  have c13 : (3 : ZMod 1671522942977)^8192 = 955400546218 := by
    calc
      (3 : ZMod 1671522942977)^8192 = (3 : ZMod 1671522942977)^(4096*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c12]
        decide +kernel
  have c14 : (3 : ZMod 1671522942977)^16384 = 306121374034 := by
    calc
      (3 : ZMod 1671522942977)^16384 = (3 : ZMod 1671522942977)^(8192*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c13]
        decide +kernel
  have c15 : (3 : ZMod 1671522942977)^32768 = 734729851437 := by
    calc
      (3 : ZMod 1671522942977)^32768 = (3 : ZMod 1671522942977)^(16384*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c14]
        decide +kernel
  have c16 : (3 : ZMod 1671522942977)^65536 = 432151862444 := by
    calc
      (3 : ZMod 1671522942977)^65536 = (3 : ZMod 1671522942977)^(32768*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c15]
        decide +kernel
  have c17 : (3 : ZMod 1671522942977)^131072 = 668051067921 := by
    calc
      (3 : ZMod 1671522942977)^131072 = (3 : ZMod 1671522942977)^(65536*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c16]
        decide +kernel
  have c18 : (3 : ZMod 1671522942977)^262144 = 130466880848 := by
    calc
      (3 : ZMod 1671522942977)^262144 = (3 : ZMod 1671522942977)^(131072*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c17]
        decide +kernel
  have c19 : (3 : ZMod 1671522942977)^524288 = 1227828658891 := by
    calc
      (3 : ZMod 1671522942977)^524288 = (3 : ZMod 1671522942977)^(262144*2+0) := congrArg (fun z : ℕ => (3 : ZMod 1671522942977)^z) (by norm_num)
      _ = _ := by
        rw [pow_add, pow_mul, c18]
        decide +kernel
  have hOther : (3 : ZMod 1671522942977)^((1671522942977-1)/3188177) ≠ 1 := by
    change (3 : ZMod 1671522942977)^524288 ≠ 1
    rw [c19]
    decide +kernel
  apply lucas_primality 1671522942977 (3 : ZMod 1671522942977) hA
  intro r hr hd
  have hf : (1671522942977 : ℕ) - 1 = 2^19 * 3188177 := by norm_num
  rw [hf] at hd
  rcases (hr.dvd_mul).mp hd with hd2 | hdLarge
  · have heq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
      (hr.dvd_of_dvd_pow hd2)
    subst r
    exact hHalf
  · have heq : r = 3188177 :=
      (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3188177)).mp hdLarge
    subst r
    exact hOther

namespace UPNDyadic
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem root19_262144 (e : ℕ) (hm : e % 524288 = 262144) :
    1671522942977 ∣ 19^e+1 := by
  apply lift_root (d := 262144) _ hm
  change (19 : ZMod 1671522942977)^262144 = -1
  have r0 : (19 : ZMod 1671522942977)^1 = 19 := by decide +kernel
  have r1 : (19 : ZMod 1671522942977)^2 = 361 := by
    rw [show (2 : ℕ) = 1*2 by norm_num, pow_mul, r0]
    decide +kernel
  have r2 : (19 : ZMod 1671522942977)^4 = 130321 := by
    rw [show (4 : ℕ) = 2*2 by norm_num, pow_mul, r1]
    decide +kernel
  have r3 : (19 : ZMod 1671522942977)^8 = 16983563041 := by
    rw [show (8 : ℕ) = 4*2 by norm_num, pow_mul, r2]
    decide +kernel
  have r4 : (19 : ZMod 1671522942977)^16 = 1277660488647 := by
    rw [show (16 : ℕ) = 8*2 by norm_num, pow_mul, r3]
    decide +kernel
  have r5 : (19 : ZMod 1671522942977)^32 = 219608452536 := by
    rw [show (32 : ℕ) = 16*2 by norm_num, pow_mul, r4]
    decide +kernel
  have r6 : (19 : ZMod 1671522942977)^64 = 519089923636 := by
    rw [show (64 : ℕ) = 32*2 by norm_num, pow_mul, r5]
    decide +kernel
  have r7 : (19 : ZMod 1671522942977)^128 = 632164345712 := by
    rw [show (128 : ℕ) = 64*2 by norm_num, pow_mul, r6]
    decide +kernel
  have r8 : (19 : ZMod 1671522942977)^256 = 513296237367 := by
    rw [show (256 : ℕ) = 128*2 by norm_num, pow_mul, r7]
    decide +kernel
  have r9 : (19 : ZMod 1671522942977)^512 = 1272335092843 := by
    rw [show (512 : ℕ) = 256*2 by norm_num, pow_mul, r8]
    decide +kernel
  have r10 : (19 : ZMod 1671522942977)^1024 = 721507990271 := by
    rw [show (1024 : ℕ) = 512*2 by norm_num, pow_mul, r9]
    decide +kernel
  have r11 : (19 : ZMod 1671522942977)^2048 = 843516994304 := by
    rw [show (2048 : ℕ) = 1024*2 by norm_num, pow_mul, r10]
    decide +kernel
  have r12 : (19 : ZMod 1671522942977)^4096 = 326564711009 := by
    rw [show (4096 : ℕ) = 2048*2 by norm_num, pow_mul, r11]
    decide +kernel
  have r13 : (19 : ZMod 1671522942977)^8192 = 182865145744 := by
    rw [show (8192 : ℕ) = 4096*2 by norm_num, pow_mul, r12]
    decide +kernel
  have r14 : (19 : ZMod 1671522942977)^16384 = 251947804393 := by
    rw [show (16384 : ℕ) = 8192*2 by norm_num, pow_mul, r13]
    decide +kernel
  have r15 : (19 : ZMod 1671522942977)^32768 = 1126652396617 := by
    rw [show (32768 : ℕ) = 16384*2 by norm_num, pow_mul, r14]
    decide +kernel
  have r16 : (19 : ZMod 1671522942977)^65536 = 209917686223 := by
    rw [show (65536 : ℕ) = 32768*2 by norm_num, pow_mul, r15]
    decide +kernel
  have r17 : (19 : ZMod 1671522942977)^131072 = 717268115660 := by
    rw [show (131072 : ℕ) = 65536*2 by norm_num, pow_mul, r16]
    decide +kernel
  have r18 : (19 : ZMod 1671522942977)^262144 = 1671522942976 := by
    rw [show (262144 : ℕ) = 131072*2 by norm_num, pow_mul, r17]
    decide +kernel
  rw [r18]
  decide +kernel

theorem exponent19_524288 {e : ℕ} (he : 32768 ∣ e)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ 19^e+1 → GoodRoot p) :
    524288 ∣ e := by
  have h262144 := exponent19_strong he h
  by_contra hn
  have hm : e % 524288 = 262144 := by omega
  have hh := goodRoot_allowed
    (h 1671522942977 prime1671522942977 (root19_262144 e hm))
  norm_num [Allowed] at hh

end UPNDyadic

namespace UPNDyadic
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

lemma good19_of_upn {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hclass : ∀ p ∈ n.primeFactors,
      p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨
      (n.factorization p = 1 ∧ p % 3 = 1))
    (h19 : 19 ∈ n.primeFactors) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ 19^n.factorization 19 + 1) : GoodRoot q := by
  have hqd : q ∣ 1+19^n.factorization 19 := by simpa [Nat.add_comm] using hd
  rcases source_upn hn h19 hq hqd with h2|hqP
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


theorem exponent19_of_upn {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hclass : ∀ p ∈ n.primeFactors,
      p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 ∨
      (n.factorization p = 1 ∧ p % 3 = 1))
    (h19 : 19 ∈ n.primeFactors) (he : 32768 ∣ n.factorization 19) :
    524288 ∣ n.factorization 19 := by
  exact exponent19_524288 he (fun q hq hd => good19_of_upn hn hclass h19 hq hd)

end UPNDyadic
