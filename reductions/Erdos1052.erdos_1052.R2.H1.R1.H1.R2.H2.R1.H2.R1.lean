import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1

-- Uses note #239861 by @dalenz50010 for the fresh prime order lemma.
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1


theorem dyadic {p k : ℕ} [Fact p.Prime] [Fact (2<p)] {x : ZMod p}
    (h : x^(2^k)=-1) : 2^(k+1)∣p-1 := by
  have d : orderOf x = 2^(k+1) := orderOf_eq_prime_pow (p:=2) (n:=k)
    (by rw [h]; exact ZMod.neg_one_ne_one)
    (by rw [pow_succ,pow_mul,h]; norm_num)
  have nz : x≠0 := by
    intro z
    rw [z,zero_pow (by positivity : (2:ℕ)^k≠0)] at h
    exact one_ne_zero (neg_eq_zero.mp h.symm)
  exact d ▸ ZMod.orderOf_dvd_card_sub_one nz

/-- Every non-Fermat prime chooses an odd prime divisor of the odd index. -/
theorem fresh_prime {p k u : ℕ} (pp : p.Prime) (odd : Odd u)
    (seed : p∣2^(2^k*u)+1) (fresh : ¬p∣2^(2^k)+1) :
    ∃ r : ℕ, r.Prime ∧ r∣u ∧ 2^(k+1)*r∣p-1 := by
  have up := Nat.odd_iff.mp odd
  have a : 0<2^k*u := Nat.mul_pos (by positivity) (by omega)
  have pn : p≠2 := by
    rintro rfl
    have z : 2∣2^(2^k*u) := dvd_pow_self _ a.ne'
    omega
  have op : 2<p := by have := pp.two_le; omega
  have : Fact p.Prime := ⟨pp⟩
  have : Fact (2<p) := ⟨op⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at hz
  have hpw : (2:ZMod p)^(2^k*u)=-1 := eq_neg_of_add_eq_zero_left hz
  have hdy := dyadic (k:=k) (x:=(2:ZMod p)^u) (by rw [←pow_mul,mul_comm]; exact hpw)
  let x : ZMod p := -((2:ZMod p)^(2^k))
  have xu : x^u=1 := by dsimp [x]; rw [odd.neg_pow,←pow_mul,hpw,neg_neg]
  have xn : x≠1 := by
    intro eq
    apply fresh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change -((2:ZMod p)^(2^k))=1 at eq
    linear_combination -eq
  have xnz : x≠0 := by
    intro z
    rw [z,zero_pow (by omega : u≠0)] at xu
    exact zero_ne_one xu
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (fun h => xn (orderOf_eq_one_iff.mp h))
  have ru := rd.trans (orderOf_dvd_of_pow_eq_one xu)
  have r2 : r≠2 := by rintro rfl; omega
  have cop : Nat.Coprime (2^(k+1)) r := ((Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two rp).mp h).symm))).pow_left _
  exact ⟨r,rp,ru,cop.mul_dvd_of_dvd_of_dvd hdy (rd.trans (ZMod.orderOf_dvd_card_sub_one xnz))⟩


/-- At large order thresholds it suffices to bound individual shared primes,
    not their powers or their product. The order lemma then excludes them. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    let F := 2^(2^a.factorization 2)+1
    let M := 2^(a.factorization 2+1)*(ordCompl[2] a).minFac
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a →
    K ≤ M → ∀ p ∈ c.primeFactors, p ∣ 2^a+1 → ¬ p ∣ F → p ≤ M

/-- Only one fixed order threshold needs a bound at a time. -/
def H2 : Prop := ∀ m : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    let F := 2^(2^a.factorization 2)+1
    let M := 2^(a.factorization 2+1)*(ordCompl[2] a).minFac
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a →
    M = m → (∏ p ∈ c.primeFactors.filter (fun p => ¬ p ∣ F),
        p ^ min (c.factorization p) ((2^a+1).factorization p)) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  rintro ⟨K,hK⟩ hsmall
  let b : ℕ → ℕ := fun m => Classical.choose (hsmall m)
  refine ⟨1 + ∑ m ∈ Finset.range K, b m, ?_⟩
  intro n hn S R c a F hS hR ha hu
  let M := 2^(a.factorization 2+1)*(ordCompl[2] a).minFac
  by_cases hm : M < K
  · have hb := Classical.choose_spec (hsmall M) n hn hS hR ha hu rfl
    have hsum : b M ≤ ∑ m ∈ Finset.range K, b m :=
      Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hm)
    exact hb.trans (hsum.trans (by omega))
  · have hlarge := hK n hn hS hR ha hu (Nat.le_of_not_gt hm)
    have dec : 2^a.factorization 2 * ordCompl[2] a = a := Nat.ordProj_mul_ordCompl_eq_self a 2
    have odd : Odd (ordCompl[2] a) := Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0) (even_iff_two_dvd.mp h))
    have heq : (∏ p ∈ c.primeFactors.filter (fun p => ¬ p ∣ F),
        p ^ min (c.factorization p) ((2^a+1).factorization p)) = 1 := by
      apply Finset.prod_eq_one
      intro p mem
      obtain ⟨cp,fr⟩ := Finset.mem_filter.mp mem
      by_cases z : (2^a+1).factorization p = 0
      · simp [z]
      have sd := Nat.dvd_of_factorization_pos z
      have hi := hlarge p cp sd fr
      rw [← dec] at sd
      have pp := Nat.prime_of_mem_primeFactors cp
      obtain ⟨r,hr,ru,div⟩ := fresh_prime pp odd sd fr
      have lo := (Nat.mul_le_mul_left (2^(a.factorization 2+1)) (Nat.minFac_le_of_dvd hr.two_le ru)).trans
        (Nat.le_of_dvd (Nat.sub_pos_of_lt pp.one_lt) div)
      change M ≤ p-1 at lo
      change p ≤ M at hi
      have := pp.pos
      omega
    rw [heq]
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1
