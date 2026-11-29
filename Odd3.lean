import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity

namespace OMA.Odd3Source

theorem mod3_of_odd_three_source {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (he : Odd e) (hd : p ∣ 3 ^ e + 1) : p % 3 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := he
  have hneg : (-(3 : ZMod p)) ^ e = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (3 ^ e + 1) p).mpr hd
    push_cast at h
    rw [(show Odd e from ⟨k,hk⟩).neg_pow]
    linear_combination -h
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
  have h3nz : (3 : ZMod p) ≠ 0 := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)))
  let x : ZMod p := (-(3 : ZMod p)) ^ (k+1)
  have hx : x ^ 2 = -(3 : ZMod p) := by
    dsimp [x]
    rw [← pow_mul, show (k+1)*2 = e+1 by omega, pow_succ,hneg,one_mul]
  let y : ZMod p := (x - 1) / 2
  have hy : y^2 + y + 1 = 0 := by
    dsimp [y]
    field_simp
    linear_combination hx
  have hy1 : y ≠ 1 := by
    intro h
    rw [h] at hy
    exact h3nz (by linear_combination hy)
  have hy3 : y ^ 3 = 1 := by
    linear_combination (y-1)*hy
  have hy0 : y ≠ 0 := by
    intro h
    simp [h] at hy3
  have horder : orderOf y = 3 := by
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact orderOf_eq_prime hy3 hy1
  have hh := ZMod.orderOf_dvd_card_sub_one hy0
  rw [horder] at hh
  have := hp.two_le
  omega

theorem primitive_layer_six {p l j e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (he : Odd e) (hd : p ∣ 3 ^ e + 1)
    (hl : l.Prime) (hl3 : l ≠ 3)
    (hdiv : 2 * l ^ (j+1) ∣ p-1) :
    6 * l ^ (j+1) ∣ p-1 := by
  have h3 : 3 ∣ p-1 := by
    have := mod3_of_odd_three_source hp hp2 hp3 he hd
    omega
  have hc : Nat.Coprime 3 (2*l^(j+1)) := by
    exact (by decide : Nat.Coprime 3 2).mul_right
      (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
        (fun h => hl3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hl).mp h).symm)).pow_right _)
  simpa [← Nat.mul_assoc, show 3*2=6 by decide] using hc.mul_dvd_of_dvd_of_dvd h3 hdiv


-- Prime-power layer injection adapted from @Pixelstorm44's registered count_layers.
theorem count_layers_mod1 {n e : ℕ} (hn : n ≠ 0) (he : Odd e)
    (h : ∀ l j : ℕ, l.Prime → l ^ (j+1) ∣ e →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∣ n ∧
        p ∣ 3^e+1 ∧ orderOf (-3 : ZMod p) = l ^ (j+1)) :
    (∑ l ∈ e.primeFactors, e.factorization l) ≤
      ((n.primeFactors.erase 2).filter (fun p => p % 3 = 1)).card := by
  classical
  let D := e.primeFactors.sigma (fun l => Finset.range (e.factorization l))
  let T := (n.primeFactors.erase 2).filter (fun p => p % 3 = 1)
  have layer (x : D) : ∃ p ∈ T, orderOf (-3 : ZMod p) = x.val.1 ^ (x.val.2 + 1) := by
    obtain ⟨hmem, hj⟩ := Finset.mem_sigma.mp x.property
    have hl := Nat.prime_of_mem_primeFactors hmem
    have he0 := (Nat.mem_primeFactors.mp hmem).2.2
    have hd := (hl.pow_dvd_iff_le_factorization he0).mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    obtain ⟨p, hp, hp2, hp3, hpn, hsrc, hord⟩ := h _ _ hl hd
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩⟩, mod3_of_odd_three_source hp hp2 hp3 he hsrc⟩, hord⟩
  choose f hf horder using layer
  let g (x : D) : T := ⟨f x, hf x⟩
  have hinj : Function.Injective g := by
    intro x y heq
    have heq' : f x = f y := congrArg Subtype.val heq
    have hx := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp x.property).1
    have hy := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp y.property).1
    have hord := horder x
    rw [heq', horder y] at hord
    obtain ⟨ha, hb⟩ := hy.pow_inj hx hord
    apply Subtype.ext
    exact Sigma.ext ha.symm (heq_of_eq hb.symm)
  simpa [D,T,Finset.card_sigma] using Finset.card_le_card_of_injective hinj

theorem odd_three_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∣ n) (he : Odd (n.factorization 3)) :
    ((n.primeFactors.erase 2).erase 3).card + 1 ≤ padicValNat 2 n := by
  classical
  let T := (n.primeFactors.erase 2).erase 3
  let v (p : ℕ) := (1 + p ^ n.factorization p).factorization 2
  have hn : n ≠ 0 := h.2.ne'
  have h3m : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn⟩
  have h3not : 3 ∉ T := Finset.notMem_erase _ _
  have hsub : insert 3 T ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h3m
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
  have hv3 : 2 ≤ v 3 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
    obtain ⟨k,hk⟩ := he
    change 2^2 ∣ 1 + 3 ^ n.factorization 3
    rw [hk,pow_succ 3 (2*k),pow_mul,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have hvT : ∀ p ∈ T, 1 ≤ v p := by
    intro p hp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hpm := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have ho : Odd p := hpp.odd_of_ne_two hp2
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
    have hh := Nat.odd_iff.mp (show Odd (p ^ n.factorization p) from ho.pow)
    norm_num
    omega
  have hsumT : T.card ≤ ∑ p ∈ T, v p := by
    simpa using Finset.sum_le_sum hvT
  have hsum : ∑ p ∈ n.primeFactors, v p = padicValNat 2 n + 1 := by
    have hp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul h
    have hfact := congrArg (fun x : ℕ => x.factorization 2) hp
    rw [Nat.factorization_prod_apply (fun _ _ => by positivity), Nat.factorization_mul (by decide) hn] at hfact
    simpa [v,Nat.prime_two.factorization_self,Nat.factorization_def n Nat.prime_two,Nat.add_comm] using hfact
  have hle : ∑ p ∈ insert 3 T, v p ≤ ∑ p ∈ n.primeFactors, v p :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert h3not, hsum] at hle
  change T.card + 1 ≤ _
  omega

theorem odd_three_combined_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∣ n) (he : Odd (n.factorization 3))
    (hlayer : ∀ l j : ℕ, l.Prime → l ^ (j+1) ∣ n.factorization 3 →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∣ n ∧
        p ∣ 3^(n.factorization 3)+1 ∧ orderOf (-3 : ZMod p) = l ^ (j+1)) :
    (∑ l ∈ (n.factorization 3).primeFactors, (n.factorization 3).factorization l) +
      ((n.primeFactors.erase 2).filter (fun p => p % 3 = 2)).card + 1 ≤ padicValNat 2 n := by
  classical
  let U := n.primeFactors.erase 2
  let A := U.filter (fun p => p % 3 = 1)
  let B := U.filter (fun p => p % 3 = 2)
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun p ha hb => by
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    omega)
  have hsub : A ∪ B ⊆ U.erase 3 := by
    intro p hp
    rcases Finset.mem_union.mp hp with ha | hb
    · obtain ⟨hpU,hpm⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_erase.mpr ⟨by omega,hpU⟩
    · obtain ⟨hpU,hpm⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_erase.mpr ⟨by omega,hpU⟩
  have hcards := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hcards
  have h1 := count_layers_mod1 h.2.ne' he hlayer
  have h2 := odd_three_budget h h3 he
  change A.card + B.card ≤ _ at hcards
  change _ ≤ A.card at h1
  change (U.erase 3).card + 1 ≤ _ at h2
  change _ + B.card + 1 ≤ _
  omega


-- Exact 3-adic charge of every component, including the base-2 source.
theorem source_valuation_three (q e : ℕ) :
    (1+q^e).factorization 3 =
      if q % 3 = 2 ∧ Odd e then
        (q+1).factorization 3 + e.factorization 3 else 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  split_ifs with h
  · obtain ⟨hq,he⟩ := h
    have hdiv : 3 ∣ q+1 := by omega
    have hnd : ¬3 ∣ q := by omega
    have hLTE := padicValNat.pow_add_pow (p := 3) (x := q) (y := 1)
      (by decide : Odd 3) hdiv hnd he
    simpa [Nat.factorization_def _ Nat.prime_three,add_comm,add_left_comm,add_assoc] using hLTE
  · apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    by_cases hq0 : q % 3 = 0
    · rw [hq0]
      by_cases he0 : e = 0
      · simp [he0]
      · simp [zero_pow he0]
    by_cases hq1 : q % 3 = 1
    · simp [hq1]
    have hq2 : q % 3 = 2 := by omega
    have he : Even e := Nat.not_odd_iff_even.mp (fun he => h ⟨hq2,he⟩)
    obtain ⟨k,hk⟩ := he
    rw [hq2, hk, ← two_mul, pow_mul]
    norm_num
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num

theorem exact_three_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 3 =
      ∑ q ∈ n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q)),
        ((q+1).factorization 3 + (n.factorization q).factorization 3) := by
  classical
  have hn : n ≠ 0 := h.2.ne'
  have hp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul h
  have hf := congrArg (fun x : ℕ => x.factorization 3) hp
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),Nat.factorization_mul (by decide) hn] at hf
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),zero_add] at hf
  rw [Finset.sum_filter]
  rw [← hf]
  exact Finset.sum_congr rfl fun q _ => (source_valuation_three q (n.factorization q))

end OMA.Odd3Source
#print axioms OMA.Odd3Source.mod3_of_odd_three_source
#print axioms OMA.Odd3Source.primitive_layer_six
#print axioms OMA.Odd3Source.odd_three_combined_budget
#print axioms OMA.Odd3Source.exact_three_budget
