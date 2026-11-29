import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

/-! Nonseed dyadic budgets: the seed occupies at most half the total exponent,
so bounding the two nonseed sources separately bounds the 2-adic exponent. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1
open OMA.R_Erdos1052_erdos_1052_R1

 theorem seed_count {a : ℕ} (ha : 0 < a)
    (hq : ∀ q : ℕ, q.Prime → q ∣ 2^a+1 → q%4=1) :
    2*(2^a+1).primeFactors.card ≤ a := by
  let S := (2^a+1).primeFactors
  have hS (p : ℕ) (hp : p ∈ S) : 4 ≤ p^(2^a+1).factorization p := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have hmod := hq p pp pd
    have hge : 4 ≤ p := by have := pp.two_le; omega
    have hpos := pp.factorization_pos_of_dvd (by positivity : 2^a+1 ≠ 0) pd
    exact hge.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) hpos)
  have hprod : 4^S.card ≤ 2^a+1 := by
    calc
      4^S.card = ∏ p ∈ S, (4:ℕ) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ S, p^(2^a+1).factorization p := Finset.prod_le_prod' hS
      _ = 2^a+1 := (Nat.prod_primeFactors_pow_factorization (by positivity : 2^a+1 ≠ 0)).symm
  rw [← show 2^2 = 4 by decide, ← pow_mul] at hprod
  have hpow : 2^a+1 < 2^(a+1) := by
    rw [pow_succ]
    have hh : 2^1 ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
    omega
  change 2*S.card ≤ a
  by_contra! hh
  have hle : 2^(a+1) ≤ 2^(2*S.card) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

 theorem one_cost {p e : ℕ} (hp : p%4=1) : (1+p^e).factorization 2 = 1 := by
  have hmod : Nat.ModEq 4 p 1 := hp
  have hpow := hmod.pow e
  rw [one_pow] at hpow
  have hsum : (1+p^e)%4=2 := by
    have h := (Nat.ModEq.refl 1).add hpow
    exact h
  have h2 : 2 ∣ 1+p^e := by omega
  have h4 : ¬ 2^2 ∣ 1+p^e := by norm_num; omega
  have hp1 := Nat.prime_two.factorization_pos_of_dvd (by positivity : 1+p^e ≠ 0) h2
  have hp2 : ¬ 2 ≤ (1+p^e).factorization 2 := fun hh => h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hh)
  omega

 theorem exact_dyadic {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0 < n.factorization 2) :
    n.factorization 2 + 1 = ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization 2 := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos ha.ne',h.2.ne'⟩
  have hh := congrArg (fun x : ℕ => x.factorization 2) (prod_eq_two_mul h)
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),Nat.factorization_mul (by decide) h.2.ne'] at hh
  rw [← Finset.add_sum_erase _ _ h2] at hh
  simp only [Finsupp.add_apply, Nat.prime_two.factorization_self] at hh
  have hzero : (1+2^n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hd : 2 ∣ 2^n.factorization 2 := dvd_pow_self _ ha.ne'
    omega
  rw [hzero,zero_add] at hh
  omega

 theorem nonseed_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2)
    (hq : ∀ q : ℕ, q.Prime → q ∣ 2^n.factorization 2+1 → q%4=1)
    (hsub : (2^n.factorization 2+1).primeFactors ⊆ n.primeFactors.erase 2) :
    n.factorization 2 + 2 ≤ 2 * (∑ p ∈ n.primeFactors.erase 2 \ (2^n.factorization 2+1).primeFactors,
      (1+p^n.factorization p).factorization 2) := by
  let S := (2^n.factorization 2+1).primeFactors
  let P := n.primeFactors.erase 2
  let f (p : ℕ) := (1+p^n.factorization p).factorization 2
  have hcount := seed_count ha hq
  have hcost : ∑ p ∈ S, f p = S.card := by
    calc
      _ = ∑ p ∈ S, 1 := Finset.sum_congr rfl (fun p hp => one_cost (hq p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
      _ = _ := by simp
  have heq : (∑ p ∈ P \ S, f p) + (∑ p ∈ S, f p) = ∑ p ∈ P, f p := Finset.sum_sdiff hsub
  have hb := exact_dyadic h ha
  change n.factorization 2 + 1 = ∑ p ∈ P, f p at hb
  change 2*S.card ≤ n.factorization 2 at hcount
  rw [hcost] at heq
  change n.factorization 2+2 ≤ 2*(∑ p ∈ P \ S, f p)
  omega


/-- Bound the nonseed dyadic cost of simple odd primes. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
      (∑ p ∈ ((n.primeFactors.erase 2) \ (2 ^ padicValNat 2 n + 1).primeFactors).filter (fun p => n.factorization p = 1), (p+1).factorization 2) ≤ A

/-- Bound the nonseed dyadic cost of repeated odd primes. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
      (∑ p ∈ ((n.primeFactors.erase 2) \ (2 ^ padicValNat 2 n + 1).primeFactors).filter (fun p => n.factorization p ≠ 1), (1+p^n.factorization p).factorization 2) ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H4 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨2*(A+B),?_⟩
  intro n hn hns ha h5 hq hrat hsub hcard h43
  have he : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hb := nonseed_budget hn (by rw [he]; omega) (by rw [he]; exact hq) (by rw [he]; exact hsub)
  rw [he] at hb
  let T := ((n.primeFactors.erase 2) \ (2 ^ padicValNat 2 n + 1).primeFactors)
  let f (p : ℕ) := (1+p^n.factorization p).factorization 2
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun p => n.factorization p = 1) f
  have hsimple : (∑ p ∈ T.filter (fun p => n.factorization p = 1), f p) ≤ A := by
    have hh : (∑ p ∈ T.filter (fun p => n.factorization p = 1), f p) = ∑ p ∈ T.filter (fun p => n.factorization p = 1), (p+1).factorization 2 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [f,(Finset.mem_filter.mp hp).2,add_comm]
    rw [hh]
    exact hA n hn hns ha h5 hq hrat hsub hcard h43
  have hrepeat : (∑ p ∈ T.filter (fun p => n.factorization p ≠ 1), f p) ≤ B := hB n hn hns ha h5 hq hrat hsub hcard h43
  change padicValNat 2 n + 2 ≤ 2*(∑ p ∈ T, f p) at hb
  rw [← hsplit] at hb
  have hsum : (∑ p ∈ T.filter (fun p => n.factorization p = 1), f p) +
      (∑ p ∈ T.filter (fun p => ¬ n.factorization p = 1), f p) ≤ A+B :=
    Nat.add_le_add hsimple hrepeat
  have htwice := Nat.mul_le_mul_left 2 hsum
  have ht := hb.trans htwice
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1
