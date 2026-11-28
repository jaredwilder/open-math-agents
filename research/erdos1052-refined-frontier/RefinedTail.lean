import Mathlib
/-! The dyadic estimates below are credited to @physbuzz, adapted from five-case.lean. -/
namespace EventTail
open Finset

/-- Once the exponent of z is given, a dyadic interval allows only one
power of 2 multiplying it. -/
theorem fixed_odd_power {a b c k : ℕ}
    (ha : 2^k ≤ 2^a*c) (ha' : 2^a*c < 2^(k+1))
    (hb : 2^k ≤ 2^b*c) (hb' : 2^b*c < 2^(k+1)) : a=b := by
  have upper (a b : ℕ) (lo : 2^k ≤ 2^a*c) (up : 2^b*c < 2^(k+1)) : b ≤ a := by
    by_contra! h
    have bigger:=Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ b by omega))
    rw [pow_succ 2 a,pow_succ 2 k] at *
    nlinarith
  exact Nat.le_antisymm (upper b a hb ha') (upper a b ha hb')

theorem shell_card {z b k : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+1)) :
    b*Q.card ≤ k+b := by
  classical
  choose i j eq using (fun q : Q => shape q.val q.property)
  have bound (q : Q) : b*j q ≤ k := by
    have small : 2^(b*j q) < 2^(k+1) := calc
      _ = (2^b)^(j q) := pow_mul .. 
      _ ≤ z^(j q) := Nat.pow_le_pow_left hz _
      _ ≤ 2^(i q)*z^(j q) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = q.val+1 := (eq q).symm
      _ < _ := hi q q.property
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp small)
  let f : Q → Fin (k/b+1) := fun q => ⟨j q,Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le hb).mpr (by simpa only [Nat.mul_comm] using bound q))⟩
  have inj : Function.Injective f := by
    intro q r e
    have ej : j q=j r := congrArg Fin.val e
    have Lq:=lo q q.property
    have Lr:=lo r r.property
    have Uq:=hi q q.property
    have Ur:=hi r r.property
    rw [eq q,ej] at Lq Uq
    rw [eq r] at Lr Ur
    have ei:=fixed_odd_power Lq Uq Lr Ur
    apply Subtype.ext
    have er:=eq r
    have eq':=eq q
    rw [ej,ei,←er] at eq'
    omega
  have size : Q.card ≤ k/b+1 := by simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  have scaled:=Nat.mul_le_mul_right b size
  have rem:=Nat.div_mul_le_self k b
  nlinarith only [scaled,rem]

/-- The reciprocal mass in one shell. -/
theorem shell_weight {z b k : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+1)) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ ((k:ℚ)+b)/2^k := by
  have count:=shell_card hb hz Q shape lo hi
  have m : (∑ q ∈ Q, (1:ℚ)/((q:ℚ)+1)) ≤ (Q.card:ℚ)/2^k := calc
    _ ≤ ∑ _q ∈ Q, (1:ℚ)/2^k := sum_le_sum (fun q hq => by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast lo q hq)
    _ = _ := by simp [div_eq_mul_inv]
  have bq : 0 ≤ (b:ℚ) := by positivity
  have scale:=mul_le_mul_of_nonneg_left m bq
  have cap : (b:ℚ)*Q.card ≤ k+b := by exact_mod_cast count
  calc
    _ ≤ b*((Q.card:ℚ)/2^k) := scale
    _ = ((b:ℚ)*Q.card)/2^k := by ring
    _ ≤ _ := div_le_div_of_nonneg_right cap (by positivity)


/-- Exact geometric majorant; the estimate is uniform in the upper shell. -/
theorem dyadic_partial {z b : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (l k : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+l)) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ 2*((k:ℚ)+b+1)/2^k := by
  induction l generalizing k Q with
  | zero =>
    have empty : Q=∅ := eq_empty_iff_forall_notMem.mpr (fun q h =>
      (not_lt_of_ge (lo q h)) (by simpa using hi q h))
    rw [empty,sum_empty,mul_zero]
    positivity
  | succ l ih =>
    classical
    let L:=Q.filter (fun q => q+1<2^(k+1))
    let H:=Q.filter (fun q => ¬q+1<2^(k+1))
    have low:=shell_weight hb hz L (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => lo q (mem_filter.mp h).1) (fun q h => (mem_filter.mp h).2)
    have high:=ih (k+1) H (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => le_of_not_gt (mem_filter.mp h).2)
      (fun q h => by simpa only [show k+1+l=k+(l+1) by omega] using hi q (mem_filter.mp h).1)
    have total := sum_filter_add_sum_filter_not (s:=Q) (p:=fun q => q+1<2^(k+1))
      (f:=fun q => (1:ℚ)/((q:ℚ)+1))
    change (∑ q ∈ L, (1:ℚ)/((q:ℚ)+1)) + (∑ q ∈ H, (1:ℚ)/((q:ℚ)+1)) = _ at total
    rw [←total,mul_add]
    apply (add_le_add low high).trans
    apply le_of_eq
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem dyadic_tail {z b : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (k : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j) (lo : ∀ q ∈ Q, 2^k ≤ q+1) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ 2*((k:ℚ)+b+1)/2^k := by
  apply dyadic_partial hb hz (Q.sup (fun q => q+2)) k Q shape lo
  intro q h
  have sup:=le_sup (f:=fun q : ℕ => q+2) h
  have strict:=Nat.lt_two_pow_self (n:=k+Q.sup (fun q => q+2))
  omega

/-- Union bound for products, with no assumption that the total is small. -/
theorem union_product (Q : Finset ℕ) (u : ℕ → ℚ) (bounds : ∀ q ∈ Q, 0 ≤ u q ∧ u q ≤ 1) :
    1-(∑ q ∈ Q, u q) ≤ ∏ q ∈ Q, (1-u q) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q Q nq ih =>
    obtain ⟨zero,one⟩:=bounds q (mem_insert_self ..)
    have small := mul_le_mul_of_nonneg_left (ih (fun r h => bounds r (mem_insert_of_mem h))) (by linarith : 0 ≤ 1-u q)
    have pos : 0 ≤ ∑ r ∈ Q, u r := sum_nonneg (fun r h => (bounds r (mem_insert_of_mem h)).1)
    simp only [sum_insert nq,prod_insert nq]
    nlinarith only [small,mul_nonneg zero pos]

theorem mass257 (K : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*257^j)
    (lo : ∀ q ∈ Q, 2^K ≤ q+1) (oddSize : ∀ q ∈ Q, 2 ≤ q)
    (good : (K:ℚ)+9 < 2*2^K) :
    (∏ q ∈ Q, ((q:ℚ)+1)/(q-1)) ≤ (2*2^K)/(2*2^K-((K:ℚ)+9)) := by
  let u:=fun q : ℕ => (2:ℚ)/((q:ℚ)+1)
  have sum:=dyadic_tail (b:=8) (by decide) (by decide : 2^8 ≤ 257) K Q shape lo
  have lower:=union_product Q u (fun q h => by
    have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
    dsimp [u]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩)
  have form : (∑ q ∈ Q, u q)=2*(∑ q ∈ Q, 1/((q:ℚ)+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    dsimp [u];ring
  rw [form] at lower
  have denom : (0:ℚ) < 2*2^K := by positivity
  have room : 0 < 2*2^K-((K:ℚ)+9) := by linarith
  have main : (2*2^K-((K:ℚ)+9))/(2*2^K) ≤ ∏ q ∈ Q, (1-u q) := by
    apply le_trans _ lower
    apply (div_le_iff₀ denom).mpr
    have s := (le_div_iff₀ (by positivity)).mp sum
    norm_num only [Nat.cast_ofNat] at s
    nlinarith only [s]
  have inv : (∏ q ∈ Q, (1-u q))*(∏ q ∈ Q, ((q:ℚ)+1)/(q-1))=1 := by
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro q h
    have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
    dsimp [u]
    field_simp [show (q:ℚ)-1 ≠ 0 by linarith]
    ring
  have nonneg : 0 ≤ ∏ q ∈ Q, ((q:ℚ)+1)/(q-1) :=
    prod_nonneg (fun q h => by have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
                               exact div_nonneg (by positivity) (by linarith))
  have both:=mul_le_mul_of_nonneg_right main nonneg
  rw [inv] at both
  apply (le_div_iff₀ room).mpr
  calc
    _ = ((2*2^K-((K:ℚ)+9))/(2*2^K)*(∏ q ∈ Q, ((q:ℚ)+1)/(q-1)))*(2*2^K) := by field_simp
    _ ≤ 1*(2*2^K) := mul_le_mul_of_nonneg_right both denom.le
    _ = _ := one_mul _


end EventTail

namespace EventTail
open Finset
def candidates : Finset ℕ := {4111,8191,16447,131071,263167,524287,528391,2113567,16842751,2147483647,2164293631,4311744511,558396211327}
def witnesses : List ℕ := [2,7,11,13,23,29,31,41,47,73,97,223,233,239,241,743,8353,65537,82549,84313]
def bad (q : ℕ) : Bool := witnesses.any fun r => decide (1 < r ∧ r < q ∧ r ∣ q)
theorem bad_not_prime {q : ℕ} (h : bad q = true) (hp : q.Prime) : False := by
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp h
  obtain ⟨h1,h2,h3⟩ := of_decide_eq_true hr
  rcases (Nat.dvd_prime hp).mp h3 with h | h <;> omega
def test (i j : ℕ) : Bool :=
  let q := 2^i*257^j-1
  if 2 < q ∧ 478 ≤ q+1 ∧ q+1 < 2^40 ∧ q%3=1 ∧ q%5≠4 ∧ q%7≠6 ∧ q≠257
  then decide (q ∈ candidates) || bad q else true
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem enumeration_bool :
    (List.range 40).all (fun i => (List.range 5).all (test i)) = true := by decide +kernel
theorem enumeration (i : Fin 40) (j : Fin 5) :
    let q := 2^i.val*257^j.val-1
    2 < q → 478 ≤ q+1 → q+1 < 2^40 → q%3=1 → q%5≠4 → q%7≠6 → q≠257 →
    q ∈ candidates ∨ bad q = true := by
  intro q h2 hlo hhi h3 h5 h7 h257
  have h := List.all_eq_true.mp (List.all_eq_true.mp enumeration_bool i.val
    (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
  change (if 2 < q ∧ 478 ≤ q+1 ∧ q+1 < 2^40 ∧ q%3=1 ∧ q%5≠4 ∧ q%7≠6 ∧ q≠257
    then decide (q ∈ candidates) || bad q else true) = true at h
  rw [if_pos ⟨h2,hlo,hhi,h3,h5,h7,h257⟩] at h
  simpa only [Bool.or_eq_true,decide_eq_true_eq] using h

theorem covered {q : ℕ} (hp : q.Prime) (h2 : 2 < q)
    (shape : ∃ i j : ℕ, q+1=2^i*257^j)
    (lo : 478 ≤ q+1) (hi : q+1 < 2^40)
    (h3 : q%3=1) (h5 : q%5≠4) (h7 : q%7≠6) (h257 : q≠257) :
    q ∈ candidates := by
  obtain ⟨i,j,he⟩ := shape
  have hi' : i < 40 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hhh : 2^i ≤ q+1 := by rw [he]; exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hj' : j < 5 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 257) h
    have hhh : 257^j ≤ q+1 := by rw [he]; exact Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at hh
    omega
  have h := enumeration ⟨i,hi'⟩ ⟨j,hj'⟩
  dsimp only at h
  rw [←he, Nat.add_sub_cancel] at h
  rcases h h2 lo hi h3 h5 h7 h257 with hm | hbad
  · exact hm
  · exact False.elim (bad_not_prime hbad hp)

theorem refined_mass (Q : Finset ℕ) (N : ℕ) (hN : 478 ≤ N+1)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*257^j)
    (lo : ∀ q ∈ Q, N≤q) (hp : ∀ q ∈ Q, q.Prime)
    (mod3 : ∀ q ∈ Q, q%3=1) (mod5 : ∀ q ∈ Q, q%5≠4)
    (mod7 : ∀ q ∈ Q, q%7≠6) (ne257 : ∀ q ∈ Q, q≠257) :
    (∏ q ∈ Q, ((q:ℚ)+1)/(q-1)) ≤
      (∏ q ∈ candidates.filter (fun q => N≤q), ((q:ℚ)+1)/(q-1)) *
      ((2*2^40:ℚ)/(2*2^40-49)) := by
  classical
  let L := Q.filter (fun q => q+1<2^40)
  let H := Q.filter (fun q => ¬q+1<2^40)
  have sub : L ⊆ candidates.filter (fun q => N≤q) := by
    intro q hq
    obtain ⟨hq,hh⟩ := mem_filter.mp hq
    have hqN := lo q hq
    exact mem_filter.mpr ⟨covered (hp q hq) (by omega) (shape q hq)
      (by omega) hh (mod3 q hq) (mod5 q hq) (mod7 q hq) (ne257 q hq),hqN⟩
  have lower : (∏ q ∈ L, ((q:ℚ)+1)/(q-1)) ≤
      ∏ q ∈ candidates.filter (fun q => N≤q), ((q:ℚ)+1)/(q-1) := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro q hq
      have hqN := (mem_filter.mp (sub hq)).2
      have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (show 2≤q by omega)
      exact div_nonneg (by positivity) (by linarith)
    · intro q hq _
      have hqN := (mem_filter.mp hq).2
      have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (show 2≤q by omega)
      rw [le_div_iff₀ (by linarith)]
      linarith
  have upper : (∏ q ∈ H, ((q:ℚ)+1)/(q-1)) ≤ ((2*2^40:ℚ)/(2*2^40-49)) := by
    have h := mass257 40 H (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => Nat.le_of_not_gt (mem_filter.mp h).2)
      (fun q h => (hp q (mem_filter.mp h).1).two_le) (by norm_num)
    norm_num at h ⊢
    exact h
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun q => q+1<2^40) (fun q => ((q:ℚ)+1)/(q-1))]
  exact mul_le_mul lower upper (Finset.prod_nonneg fun q h => by
    have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (hp q (mem_filter.mp h).1).two_le
    exact div_nonneg (by positivity) (by linarith))
    (Finset.prod_nonneg fun q h => by
      have hqN := (mem_filter.mp h).2
      have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (show 2≤q by omega)
      exact div_nonneg (by positivity) (by linarith))
end EventTail
#print axioms EventTail.covered
#print axioms EventTail.refined_mass

/-! The original path lemma and child selection are from @adammcarter’s merged reduction; the refined frontier builds on @physbuzz’s frontier. -/
namespace EventTail
open Finset
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem two_prime_shape (n : ℕ) (hn : 0 < n)
    (h : ∀ p, p.Prime → p ∣ n → p=2 ∨ p=257) : ∃ i j : ℕ, n=2^i*257^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · exact ⟨0,0,by simp [one]⟩
    let p:=n.minFac
    have prime : p.Prime := Nat.minFac_prime one
    have dvd : p ∣ n := Nat.minFac_dvd n
    let k:=n/p
    have eqn : k*p=n := Nat.div_mul_cancel dvd
    have pos : 0<k := Nat.div_pos (Nat.le_of_dvd hn dvd) prime.pos
    obtain ⟨i,j,hij⟩:=ih k (Nat.div_lt_self hn prime.one_lt) pos
      (fun r hr rd => h r hr (rd.trans ⟨p,eqn.symm⟩))
    rcases h p prime dvd with hp|hp
    · exact ⟨i+1,j,by rw [←eqn,hij,hp,pow_succ]; ring⟩
    · exact ⟨i,j+1,by rw [←eqn,hij,hp,pow_succ]; ring⟩

/-- Unknown primes lie on disjoint paths. Each path either reaches a free
small prime or terminates at a dyadically sparse, 257-smooth successor. -/
theorem frontier_refined (P S F : Finset ℕ) (N : ℕ) (L : ℕ → ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q≠2)
    (closure : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, c ∣ q+1 → c ∈ P)
    (unique : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ∀ r ∈ P, c ∣ q+1 → c ∣ r+1 → q=r)
    (small : ∀ q ∈ P, q ∉ S → N ≤ q)
    (free : ∀ q ∈ P, q ∉ S → ∀ c ∈ P, c ∈ S → c ∣ q+1 → c ∈ F)
    (hN : 477 ≤ N)
    (lpos : ∀ c ∈ F, 2 ≤ L c)
    (anchor : ∀ q ∈ P, q ∉ S → ∀ c ∈ F, c ∣ q+1 → L c ≤ q)
    (m3 : ∀ q ∈ P, q ∉ S → q%3=1)
    (m5 : ∀ q ∈ P, q ∉ S → q%5≠4)
    (m7 : ∀ q ∈ P, q ∉ S → q%7≠6)
    (ne257 : ∀ q ∈ P, q≠257) :
    (∏ q ∈ P.filter (fun q => q ∉ S), (1+1/(q:ℚ))) ≤
      (∏ c ∈ F, ((L c:ℚ)+1)/(L c-1)) *
      ((∏ q ∈ candidates.filter (fun q => N≤q), ((q:ℚ)+1)/(q-1)) * ((2*2^40:ℚ)/(2*2^40-49))) := by
  classical
  obtain ⟨g,hg⟩:=exists_child ({257}:Finset ℕ)
  let U:=P.filter (fun q => q ∉ S)
  let R:=U.filter (fun q => g q ∉ U)
  let β:=fun q : ℕ => ((q:ℚ)+1)/(q-1)
  have up {q} (hq : q ∈ U) := (mem_filter.mp hq).1
  have outside {q} (hq : q ∈ U) := (mem_filter.mp hq).2
  have ru {q} (hq : q ∈ R) := (mem_filter.mp hq).1
  have child {q} (hq : q ∈ P) (hne : g q ≠ 1) :
      (g q).Prime ∧ g q≠2 ∧ g q≠257 ∧ g q ∈ P ∧ 2*g q ≤ q+1 := by
    obtain ⟨pr,ne2,ne⟩:=(hg q).2.2.1 hne
    have nz : g q ≠ 257 := by simpa using ne
    exact ⟨pr,ne2,nz,closure _ pr ne2 nz _ hq (hg q).1,
      two_mul_le pr ne2 (hP q hq).1 (hP q hq).2 (hg q).1⟩
  have neone {q} (hq : g q ∈ U) : g q ≠ 1 := (hP _ (up hq)).1.ne_one
  have inj {q r} (hq : q ∈ U) (hr : r ∈ U) (hne : g q ≠ 1) (eq : g q=g r) : q=r := by
    obtain ⟨pr,n2,nz,-⟩:=child (up hq) hne
    exact unique _ pr n2 nz _ (up hq) _ (up hr) (hg q).1 (eq ▸ (hg r).1)
  have path : (∏ q ∈ U, (1+1/(q:ℚ))) ≤ ∏ q ∈ R, β q := by
    apply path_bound g β U.card U rfl (fun q hq => (hP q (up hq)).1.pos)
    · intro q hq hgu
      obtain ⟨pr,-,-,-,hh⟩:=child (up hq) (neone hgu)
      have := pr.two_le
      omega
    · exact fun _ hq _ hr hgu eq => inj hq hr (neone hgu) eq
    · exact fun q hq => one_add_le_B (hP q (up hq)).1.two_le
    · intro q hq hgu
      obtain ⟨pr,-,-,-,hh⟩:=child (up hq) (neone hgu)
      exact B_step pr.two_le hh
  let A:=R.filter (fun q => g q≠1)
  let T:=R.filter (fun q => ¬g q≠1)
  have maps {q} (hq : q∈A) : g q ∈ F := by
    obtain ⟨hr,h1⟩ := mem_filter.mp hq
    have cp := (child (up (ru hr)) h1).2.2.2.1
    have cs : g q ∈ S := by
      by_contra no
      exact (mem_filter.mp hr).2 (mem_filter.mpr ⟨cp,no⟩)
    exact free q (up (ru hr)) (outside (ru hr)) _ cp cs (hg q).1
  have injA : Set.InjOn g (↑A : Set ℕ) := by
    intro q hq r hr eq
    exact inj (ru (mem_filter.mp hq).1) (ru (mem_filter.mp hr).1) (mem_filter.mp hq).2 eq
  have posB {q} (hq : q ∈ R) : 0 ≤ β q := by
    dsimp [β]
    have hh : (2:ℚ) ≤ q := by exact_mod_cast (hP _ (up (ru hq))).1.two_le
    exact div_nonneg (by positivity) (by linarith)
  have boundA : (∏ q ∈ A, β q) ≤ ∏ c ∈ F, β (L c) := by
    calc
      _ ≤ ∏ q ∈ A, β (L (g q)) := Finset.prod_le_prod
        (fun q h => posB (mem_filter.mp h).1)
        (fun q h => B_anti (lpos _ (maps h))
          (anchor q (up (ru (mem_filter.mp h).1)) (outside (ru (mem_filter.mp h).1)) _ (maps h) (hg q).1))
      _ = ∏ c ∈ A.image g, β (L c) := (Finset.prod_image (f:=fun c => β (L c)) injA).symm
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro c hc
          obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
          exact maps hq
        · intro c hc
          obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
          have h2 : (2:ℚ) ≤ L (g q) := by exact_mod_cast lpos _ (maps hq)
          dsimp [β]
          exact div_nonneg (by positivity) (by linarith)
        · intro c hc _
          have h2 : (2:ℚ) ≤ L c := by exact_mod_cast lpos _ hc
          dsimp [β]
          rw [le_div_iff₀ (by linarith)]
          linarith
  have boundT : (∏ q ∈ T, β q) ≤
      (∏ q ∈ candidates.filter (fun q => N≤q), β q) * ((2*2^40:ℚ)/(2*2^40-49)) := by
    apply refined_mass T N (by omega)
    · intro q hq
      obtain ⟨hr,h1⟩ := mem_filter.mp hq
      apply two_prime_shape _ (by omega)
      intro p pr dv
      by_cases h2 : p=2
      · exact Or.inl h2
      · exact Or.inr (mem_singleton.mp ((hg q).2.1 (not_not.mp h1) p pr h2 dv))
    · exact fun q hq => small q (up (ru (mem_filter.mp hq).1)) (outside (ru (mem_filter.mp hq).1))
    · exact fun q hq => (hP q (up (ru (mem_filter.mp hq).1))).1
    · exact fun q hq => m3 q (up (ru (mem_filter.mp hq).1)) (outside (ru (mem_filter.mp hq).1))
    · exact fun q hq => m5 q (up (ru (mem_filter.mp hq).1)) (outside (ru (mem_filter.mp hq).1))
    · exact fun q hq => m7 q (up (ru (mem_filter.mp hq).1)) (outside (ru (mem_filter.mp hq).1))
    · exact fun q hq => ne257 q (up (ru (mem_filter.mp hq).1))
  apply path.trans
  rw [←Finset.prod_filter_mul_prod_filter_not R (fun q => g q≠1) β]
  exact mul_le_mul boundA boundT (prod_nonneg fun q h => posB (mem_filter.mp h).1)
    (prod_nonneg fun c hc => by
      have h2 : (2:ℚ) ≤ L c := by exact_mod_cast lpos _ hc
      try dsimp [β]
      exact div_nonneg (by positivity) (by linarith))

end EventTail
#print axioms EventTail.frontier_refined
