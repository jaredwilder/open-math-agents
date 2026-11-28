import OMAStatements.S_oeis_a195557

open OMA.S_oeis_a195557
namespace MSLThird
def step (z : Pair) : Pair := (4*z.1+3*z.2,3*z.1+2*z.2)
def iterate (z : Pair) : ℕ → Pair
  | 0 => z
  | n+1 => step (iterate z n)

theorem block_invariant (n : ℕ) :
    let z := block n
    let u := z.1
    let v := z.2.1
    let w := z.2.2
    w=add u v ∧ step u=add v w ∧ step v=add (twice (step u)) w ∧
    step w=add (step u) (step v) := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp at ih
    obtain ⟨h1,h2,h3,h4⟩ := ih
    simp only [block]
    rw [←h2]
    have e : add (twice (step (block n).1)) (block n).2.2 = step (block n).2.1 := h3.symm
    rw [e,←h4]
    -- linear maps preserve each invariant
    have hh : ∀ u v : Pair, step (add u v) = add (step u) (step v) := by
      intro u v
      ext <;> simp [step,add] <;> ring
    have ht : ∀ u : Pair, step (twice u) = twice (step u) := by
      intro u
      ext <;> simp [step,twice] <;> ring
    refine ⟨?_,?_,?_,?_⟩
    · trivial
    · rw [←hh,h2]
    · rw [←ht,←hh,h3]
    · rw [←hh,h4]

theorem block_eq (n : ℕ) : block n = (iterate (1,1) n,iterate (3,2) n,iterate (4,3) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ⟨_,h2,h3,h4⟩ := block_invariant n
    simp only [block,iterate,←h2]
    rw [←h3,←h4,ih]

theorem pos (z : Pair) (h : 0<z.1 ∧ 0<z.2) (n : ℕ) :
    0<(iterate z n).1 ∧ 0<(iterate z n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => simp [iterate,step]; constructor <;> linarith [ih.1,ih.2]

def normQ (z : Pair) : ℤ := 3*z.1^2-2*z.1*z.2-3*z.2^2
theorem norm_step (z : Pair) : normQ (step z) = -normQ z := by
  unfold normQ step
  ring
theorem norm_abs (z : Pair) (n : ℕ) : (normQ (iterate z n))^2 = (normQ z)^2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,norm_step]; nlinarith only [ih]
theorem odd_pair (n : ℕ) : (iterate (1,1) n).1%2=1 ∧ (iterate (1,1) n).2%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [iterate,step]; omega
theorem mixed (z : Pair) (h : z.1%2 ≠ z.2%2) (n : ℕ) :
    (iterate z n).1%2 ≠ (iterate z n).2%2 := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [iterate,step]; omega
theorem mod3 (z : Pair) (h : z.1%3=0 ∧ z.2%3≠0 ∨ z.1%3≠0 ∧ z.2%3=0) (n : ℕ) :
    (iterate z n).1%3=0 ∧ (iterate z n).2%3≠0 ∨
    (iterate z n).1%3≠0 ∧ (iterate z n).2%3=0 := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [iterate,step]; omega

def numerator (z : Pair) : ℤ := z.1^2-z.2^2
def denominator (z : Pair) : ℤ := 2*z.1*z.2
theorem odd_div (n : ℕ) : 2*(numerator (iterate (1,1) n)/2)=numerator (iterate (1,1) n) := by
  have ⟨h1,h2⟩ := odd_pair n
  have h : numerator (iterate (1,1) n)%2=0 := by
    unfold numerator
    rw [Int.sub_emod,pow_two,pow_two,Int.mul_emod (iterate (1,1) n).1 (iterate (1,1) n).1 2,
      Int.mul_emod (iterate (1,1) n).2 (iterate (1,1) n).2 2,h1,h2]
    decide
  omega
theorem odd_coprime (n : ℕ) :
    Nat.Coprime (numerator (iterate (1,1) n)/2).natAbs
      ((iterate (1,1) n).1*(iterate (1,1) n).2).natAbs := by
  let z := iterate (1,1) n
  let b := numerator z / 2
  let d := z.1*z.2
  change Int.gcd b d=1
  have h := norm_abs (1,1) n
  change (3*z.1^2-2*z.1*z.2-3*z.2^2)^2=4 at h
  have h2 := odd_div n
  change 2*b=z.1^2-z.2^2 at h2
  have hh : (3*b-d)^2=1 := by
    dsimp [d]
    nlinarith only [h, h2, congrArg (fun x : ℤ => x*(3*z.1^2-3*z.2^2+6*b-4*z.1*z.2)) h2]
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  refine ⟨3*(3*b-d),-(3*b-d),?_⟩
  calc
    (1:ℤ) = (3*b-d)^2 := hh.symm
    _ = _ := by ring

theorem mixed_coprime (z : Pair) (hQ : (normQ z)^2=9)
    (_h2 : z.1%2≠z.2%2) (h3 : z.1%3=0 ∧ z.2%3≠0 ∨ z.1%3≠0 ∧ z.2%3=0) (n : ℕ) :
    Nat.Coprime (numerator (iterate z n)).natAbs (denominator (iterate z n)).natAbs := by
  let w := iterate z n
  let b := numerator w
  let d := denominator w
  change Int.gcd b d=1
  have h := norm_abs z n
  rw [hQ] at h
  have hh : (3*b-d)^2=9 := by
    dsimp [b,d,numerator,denominator]
    change (3*w.1^2-2*w.1*w.2-3*w.2^2)^2=9 at h
    linear_combination h
  have d9 : Int.gcd b d ∣ 9 := by
    apply Int.gcd_dvd_iff.mpr
    refine ⟨3*(3*b-d),-(3*b-d),?_⟩
    calc
      (9:ℤ) = (3*b-d)^2 := hh.symm
      _ = _ := by ring
  have hb : b%3≠0 := by
    have hh := mod3 z h3 n
    change (w.1^2-w.2^2)%3≠0
    rw [Int.sub_emod,pow_two,pow_two,Int.mul_emod w.1 w.1 3,Int.mul_emod w.2 w.2 3]
    change w.1%3=0 ∧ w.2%3≠0 ∨ w.1%3≠0 ∧ w.2%3=0 at hh
    have h1 : w.1%3=0 ∨ w.1%3=1 ∨ w.1%3=2 := by omega
    have h2 : w.2%3=0 ∨ w.2%3=1 ∨ w.2%3=2 := by omega
    rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2|h2 <;> simp only [h1,h2] at hh ⊢ <;> first | decide | omega
  have g : Int.gcd b d=1 ∨ Int.gcd b d=3 ∨ Int.gcd b d=9 := by
    have hh := Nat.le_of_dvd (by decide : 0<9) d9
    interval_cases (Int.gcd b d) <;> simp_all
  have dv : (↑(Int.gcd b d):ℤ) ∣ b := Int.gcd_dvd_left b d
  rcases g with h|h|h
  · exact h
  · rw [h] at dv; omega
  · rw [h] at dv; omega

theorem a_odd (n : ℕ) : a (3*n)=numerator (iterate (1,1) n)/2 := by
  have hc : conv (3*n)=iterate (1,1) n := by
    unfold conv
    rw [show 3*n/3=n by omega,show 3*n%3=0 by omega,if_pos rfl,block_eq]
  unfold a
  rw [hc]
  let z := iterate (1,1) n
  have hp := pos (1,1) (by decide) n
  have hd : 0<z.1*z.2 := mul_pos hp.1 hp.2
  have h := odd_div n
  have hcast : (2:ℚ)*((numerator z/2:ℤ):ℚ)= (z.1:ℚ)^2-(z.2:ℚ)^2 := by
    exact_mod_cast h
  change (((z.1:ℚ)^2-(z.2:ℚ)^2)/(2*(z.1:ℚ)*(z.2:ℚ))).num=_
  rw [←hcast,mul_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℚ)≠0)]
  push_cast
  simpa only [Int.cast_mul] using Rat.num_div_eq_of_coprime hd (odd_coprime n)
theorem a_one (n : ℕ) : a (3*n+1)=numerator (iterate (3,2) n) := by
  have hc : conv (3*n+1)=iterate (3,2) n := by
    unfold conv
    rw [show (3*n+1)/3=n by omega,show (3*n+1)%3=1 by omega,if_neg (by decide),if_pos rfl,block_eq]
  unfold a
  rw [hc]
  let z := iterate (3,2) n
  have hp := pos (3,2) (by decide) n
  have hd : 0<denominator z := mul_pos (mul_pos (by decide) hp.1) hp.2
  change (((z.1:ℚ)^2-(z.2:ℚ)^2)/(2*(z.1:ℚ)*(z.2:ℚ))).num=_
  have he : ((numerator z:ℤ):ℚ)/(denominator z:ℤ)=((z.1:ℚ)^2-(z.2:ℚ)^2)/(2*(z.1:ℚ)*(z.2:ℚ)) := by
    push_cast [numerator,denominator]; rfl
  rw [←he]
  exact Rat.num_div_eq_of_coprime hd (mixed_coprime (3,2) (by decide) (by decide) (by decide) n)
theorem a_two (n : ℕ) : a (3*n+2)=numerator (iterate (4,3) n) := by
  have hc : conv (3*n+2)=iterate (4,3) n := by
    unfold conv
    rw [show (3*n+2)/3=n by omega,show (3*n+2)%3=2 by omega,if_neg (by decide),if_neg (by decide),block_eq]
  unfold a
  rw [hc]
  let z := iterate (4,3) n
  have hp := pos (4,3) (by decide) n
  have hd : 0<denominator z := mul_pos (mul_pos (by decide) hp.1) hp.2
  change (((z.1:ℚ)^2-(z.2:ℚ)^2)/(2*(z.1:ℚ)*(z.2:ℚ))).num=_
  have he : ((numerator z:ℤ):ℚ)/(denominator z:ℤ)=((z.1:ℚ)^2-(z.2:ℚ)^2)/(2*(z.1:ℚ)*(z.2:ℚ)) := by
    push_cast [numerator,denominator]; rfl
  rw [←he]
  exact Rat.num_div_eq_of_coprime hd (mixed_coprime (4,3) (by decide) (by decide) (by decide) n)

theorem quad_recur (z : Pair) :
    numerator (step (step (step z))) =
    37*numerator (step (step z))+37*numerator (step z)-numerator z := by
  simp only [numerator,step]
  ring
theorem rec (n : ℕ) : a (n+9)=37*a (n+6)+37*a (n+3)-a n := by
  let k := n/3
  have hk : n=3*k+n%3 := by dsimp [k]; omega
  have hr : n%3<3 := by omega
  interval_cases (n%3)
  · rw [show n+9=3*(k+3) by omega,show n+6=3*(k+2) by omega,
      show n+3=3*(k+1) by omega,show n=3*k by omega,a_odd,a_odd,a_odd,a_odd]
    have h := quad_recur (iterate (1,1) k)
    have h0 := odd_div k
    have h1 := odd_div (k+1)
    have h2 := odd_div (k+2)
    have h3 := odd_div (k+3)
    change numerator (iterate (1,1) (k+3))=37*numerator (iterate (1,1) (k+2))+37*numerator (iterate (1,1) (k+1))-numerator (iterate (1,1) k) at h
    omega
  · rw [show n+9=3*(k+3)+1 by omega,show n+6=3*(k+2)+1 by omega,
      show n+3=3*(k+1)+1 by omega,show n=3*k+1 by omega,a_one,a_one,a_one,a_one]
    exact quad_recur (iterate (3,2) k)
  · rw [show n+9=3*(k+3)+2 by omega,show n+6=3*(k+2)+2 by omega,
      show n+3=3*(k+1)+2 by omega,show n=3*k+2 by omega,a_two,a_two,a_two,a_two]
    exact quad_recur (iterate (4,3) k)
end MSLThird

namespace MSLThird
theorem source_cf :
    let s := Real.sqrt 10
    let u := (1+s)/3
    let v := (2+s)/2
    let w := (2+s)/3
    (⌊u⌋=(1:ℤ)) ∧ (⌊v⌋=(2:ℤ)) ∧ (⌊w⌋=(1:ℤ)) ∧
    (u-1)⁻¹=v ∧ (v-2)⁻¹=w ∧ (w-1)⁻¹=u := by
  dsimp
  have hsq : (Real.sqrt 10)^2=10 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 10
  have h3 : 3<Real.sqrt 10 := by nlinarith
  have h4 : Real.sqrt 10<4 := by nlinarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply Int.floor_eq_iff.mpr; constructor <;> norm_num <;> linarith
  · apply Int.floor_eq_iff.mpr; constructor <;> norm_num <;> linarith
  · apply Int.floor_eq_iff.mpr; constructor <;> norm_num <;> linarith
  all_goals
    apply (inv_eq_iff_eq_inv).mpr
    field_simp
    nlinarith

open PowerSeries in
theorem gf :
    ((1-37*X^3-37*X^6+X^9) * mk a : ℤ⟦X⟧) =
      -X*(X^7-X^6-42*X^4+30*X^3-12*X^2-7*X-5) := by
  have hd : (1-37*X^3-37*X^6+X^9 : ℤ⟦X⟧) =
      X^0-C (37:ℤ)*X^3-C (37:ℤ)*X^6+X^9 := by norm_num
  have hn : (-X*(X^7-X^6-42*X^4+30*X^3-12*X^2-7*X-5) : ℤ⟦X⟧) =
    -X^8+X^7+C (42:ℤ)*X^5-C (30:ℤ)*X^4+C (12:ℤ)*X^3+C (7:ℤ)*X^2+C (5:ℤ)*X^1 := by
    norm_num
    ring
  rw [hd,hn]
  ext n
  simp only [add_mul,sub_mul,map_add,map_sub,map_neg,mul_assoc,coeff_C_mul,coeff_X_pow_mul',coeff_mk,coeff_X_pow]
  have h0 : a 0 = 0 := by
    change a (3*0) = 0
    rw [a_odd]
    decide
  have h1 : a 1 = 5 := by
    change a (3*0+1) = 5
    rw [a_one]
    decide
  have h2 : a 2 = 7 := by
    change a (3*0+2) = 7
    rw [a_two]
    decide
  have h3 : a 3 = 12 := by
    change a (3*1) = 12
    rw [a_odd]
    decide
  have h4 : a 4 = 155 := by
    change a (3*1+1) = 155
    rw [a_one]
    decide
  have h5 : a 5 = 301 := by
    change a (3*1+2) = 301
    rw [a_two]
    decide
  have h6 : a 6 = 444 := by
    change a (3*2) = 444
    rw [a_odd]
    decide
  have h7 : a 7 = 5921 := by
    change a (3*2+1) = 5921
    rw [a_one]
    decide
  have h8 : a 8 = 11395 := by
    change a (3*2+2) = 11395
    rw [a_two]
    decide
  by_cases h : n<9
  · interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8]
  · obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+9 := ⟨n-9,by omega⟩
    have e3 : k+9-3=k+6 := by omega
    have e6 : k+9-6=k+3 := by omega
    have e9 : k+9-9=k := by omega
    have p0 : 0≤k+9 := by omega
    have p3 : 3≤k+9 := by omega
    have p6 : 6≤k+9 := by omega
    have p9 : 9≤k+9 := by omega
    have q1 : k+9≠1 := by omega
    have q2 : k+9≠2 := by omega
    have q3 : k+9≠3 := by omega
    have q4 : k+9≠4 := by omega
    have q5 : k+9≠5 := by omega
    have q7 : k+9≠7 := by omega
    have q8 : k+9≠8 := by omega
    simp only [if_pos p0,if_pos p3,if_pos p6,if_pos p9,
      if_neg q1,if_neg q2,if_neg q3,if_neg q4,if_neg q5,if_neg q7,if_neg q8,
      Nat.sub_zero,e3,e6,e9]
    linarith only [rec k]
end MSLThird

theorem OMA.solution : type_of% @OMA.S_oeis_a195557.main := ⟨MSLThird.rec,MSLThird.gf⟩
