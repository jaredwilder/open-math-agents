import OMAStatements.S_oeis_a195557

namespace MSL557

def T (z : ℤ × ℤ) : ℤ × ℤ :=
  (4*z.1 + 3*z.2, 3*z.1 + 2*z.2)

def pair (p q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (p,q)
  | n+1 => T (pair p q n)

def add (u v : ℤ × ℤ) : ℤ × ℤ := (u.1+v.1, u.2+v.2)
def scale (k : ℤ) (z : ℤ × ℤ) : ℤ × ℤ := (k*z.1,k*z.2)
def diff (p q : ℤ) (n : ℕ) : ℤ :=
  (pair p q n).1^2-(pair p q n).2^2

theorem pair_shift (p q : ℤ) (n : ℕ) :
    pair p q (n+1) = pair (4*p+3*q) (3*p+2*q) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T (pair p q (n+1)) = T (pair (4*p+3*q) (3*p+2*q) n)
    exact congrArg T ih

theorem pair_add (p q r s : ℤ) (n : ℕ) :
    pair (p+r) (q+s) n = add (pair p q n) (pair r s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T (pair (p+r) (q+s) n) = add (T (pair p q n)) (T (pair r s n))
    rw [ih]
    apply Prod.ext <;> dsimp [T,add] <;> ring

theorem pair_scale (k p q : ℤ) (n : ℕ) :
    pair (k*p) (k*q) n = scale k (pair p q n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T (pair (k*p) (k*q) n) = scale k (T (pair p q n))
    rw [ih]
    apply Prod.ext <;> dsimp [T,scale] <;> ring

theorem pair_u_step (n : ℕ) :
    pair 1 1 (n+1) = add (pair 3 2 n) (pair 4 3 n) := by
  calc
    pair 1 1 (n+1) = pair 7 5 n := by simpa using pair_shift 1 1 n
    _ = add (pair 3 2 n) (pair 4 3 n) := by simpa using pair_add 3 2 4 3 n

theorem pair_v_step (n : ℕ) :
    pair 3 2 (n+1) = add (scale 2 (pair 3 2 n)) (scale 3 (pair 4 3 n)) := by
  calc
    pair 3 2 (n+1) = pair 18 13 n := by simpa using pair_shift 3 2 n
    _ = pair (2*3+3*4) (2*2+3*3) n := by norm_num
    _ = add (pair (2*3) (2*2) n) (pair (3*4) (3*3) n) := by
        simpa using pair_add (2*3) (2*2) (3*4) (3*3) n
    _ = add (scale 2 (pair 3 2 n)) (scale 3 (pair 4 3 n)) := by
        rw [pair_scale, pair_scale]

theorem pair_w_step (n : ℕ) :
    pair 4 3 (n+1) = add (scale 3 (pair 3 2 n)) (scale 4 (pair 4 3 n)) := by
  calc
    pair 4 3 (n+1) = pair 25 18 n := by simpa using pair_shift 4 3 n
    _ = pair (3*3+4*4) (3*2+4*3) n := by norm_num
    _ = add (pair (3*3) (3*2) n) (pair (4*4) (4*3) n) := by
        simpa using pair_add (3*3) (3*2) (4*4) (4*3) n
    _ = add (scale 3 (pair 3 2 n)) (scale 4 (pair 4 3 n)) := by
        rw [pair_scale, pair_scale]

theorem block_eq (n : ℕ) :
    OMA.S_oeis_a195557.block n =
    (pair 1 1 n, pair 3 2 n, pair 4 3 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (let z := OMA.S_oeis_a195557.block n
      let u := OMA.S_oeis_a195557.add z.2.1 z.2.2
      let v := OMA.S_oeis_a195557.add (OMA.S_oeis_a195557.twice u) z.2.2
      (u,v,OMA.S_oeis_a195557.add u v)) =
      (pair 1 1 (n+1),pair 3 2 (n+1),pair 4 3 (n+1))
    rw [ih,pair_u_step,pair_v_step,pair_w_step]
    simp [OMA.S_oeis_a195557.add, OMA.S_oeis_a195557.twice, add, scale]
    constructor
    · constructor <;> ring
    · constructor <;> ring

theorem conv_eq (n : ℕ) :
    OMA.S_oeis_a195557.conv n =
      if n%3=0 then pair 1 1 (n/3)
      else if n%3=1 then pair 3 2 (n/3)
      else pair 4 3 (n/3) := by
  simp [OMA.S_oeis_a195557.conv, block_eq]

theorem diff_rec (p q : ℤ) (n : ℕ) :
    diff p q (n+3) = 37*diff p q (n+2)+37*diff p q (n+1)-diff p q n := by
  simp only [diff, pair]
  dsimp [T]
  ring

def quad (z : ℤ × ℤ) : ℤ := 3*z.1^2 - 2*z.1*z.2 - 3*z.2^2

theorem quad_step (p q : ℤ) (n : ℕ) :
    quad (pair p q (n+1)) = - quad (pair p q n) := by
  simp only [pair]
  dsimp [quad, T]
  ring

theorem quad_choices (p q : ℤ) (n : ℕ) :
    quad (pair p q n) = quad (p,q) ∨
    quad (pair p q n) = -quad (p,q) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [quad_step]
    rcases ih with h | h
    · right; rw [h]
    · left; rw [h]; ring



theorem pair_pos (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    0 < (pair p q n).1 ∧ 0 < (pair p q n).2 := by
  induction n with
  | zero => exact ⟨hp,hq⟩
  | succ n ih =>
    change 0 < (4*(pair p q n).1+3*(pair p q n).2) ∧
      0 < (3*(pair p q n).1+2*(pair p q n).2)
    omega

theorem u_odd (n : ℕ) :
    (pair 1 1 n).1 % 2 = 1 ∧ (pair 1 1 n).2 % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (4*(pair 1 1 n).1+3*(pair 1 1 n).2)%2=1 ∧
      (3*(pair 1 1 n).1+2*(pair 1 1 n).2)%2=1
    omega

theorem v_opp (n : ℕ) :
    ((pair 3 2 n).1%2=1 ∧ (pair 3 2 n).2%2=0) ∨
    ((pair 3 2 n).1%2=0 ∧ (pair 3 2 n).2%2=1) := by
  induction n with
  | zero => left; decide
  | succ n ih =>
    change ((4*(pair 3 2 n).1+3*(pair 3 2 n).2)%2=1 ∧
      (3*(pair 3 2 n).1+2*(pair 3 2 n).2)%2=0) ∨
      ((4*(pair 3 2 n).1+3*(pair 3 2 n).2)%2=0 ∧
       (3*(pair 3 2 n).1+2*(pair 3 2 n).2)%2=1)
    omega

theorem w_opp (n : ℕ) :
    ((pair 4 3 n).1%2=1 ∧ (pair 4 3 n).2%2=0) ∨
    ((pair 4 3 n).1%2=0 ∧ (pair 4 3 n).2%2=1) := by
  induction n with
  | zero => right; decide
  | succ n ih =>
    change ((4*(pair 4 3 n).1+3*(pair 4 3 n).2)%2=1 ∧
      (3*(pair 4 3 n).1+2*(pair 4 3 n).2)%2=0) ∨
      ((4*(pair 4 3 n).1+3*(pair 4 3 n).2)%2=0 ∧
       (3*(pair 4 3 n).1+2*(pair 4 3 n).2)%2=1)
    omega

theorem v_mod3 (n : ℕ) :
    (pair 3 2 n).1 % 3 = 0 ∧
    ((pair 3 2 n).2%3=1 ∨ (pair 3 2 n).2%3=2) := by
  induction n with
  | zero => constructor <;> decide
  | succ n ih =>
    change (4*(pair 3 2 n).1+3*(pair 3 2 n).2)%3=0 ∧
      ((3*(pair 3 2 n).1+2*(pair 3 2 n).2)%3=1 ∨
       (3*(pair 3 2 n).1+2*(pair 3 2 n).2)%3=2)
    omega

theorem w_mod3 (n : ℕ) :
    (pair 4 3 n).1 % 3 = 1 ∧
    (pair 4 3 n).2 % 3 = 0 := by
  induction n with
  | zero => constructor <;> decide
  | succ n ih =>
    change (4*(pair 4 3 n).1+3*(pair 4 3 n).2)%3=1 ∧
      (3*(pair 4 3 n).1+2*(pair 4 3 n).2)%3=0
    omega

theorem u_diff_even (n : ℕ) :
    2*(diff 1 1 n / 2) = diff 1 1 n := by
  have h := u_odd n
  have hh : (diff 1 1 n)%2=0 := by
    dsimp [diff]
    rw [Int.sub_emod,pow_two,pow_two,
        Int.mul_emod (pair 1 1 n).1 (pair 1 1 n).1 2,
        Int.mul_emod (pair 1 1 n).2 (pair 1 1 n).2 2,
        h.1,h.2]
    decide
  omega

theorem u_quad (n : ℕ) :
    quad (pair 1 1 n)= -2 ∨ quad (pair 1 1 n)=2 := by
  simpa [quad] using quad_choices 1 1 n

theorem v_quad (n : ℕ) :
    quad (pair 3 2 n)=3 ∨ quad (pair 3 2 n)= -3 := by
  simpa [quad] using quad_choices 3 2 n

theorem w_quad (n : ℕ) :
    quad (pair 4 3 n)= -3 ∨ quad (pair 4 3 n)=3 := by
  simpa [quad] using quad_choices 4 3 n

theorem diff_phase0_coprime (n : ℕ) :
    Nat.Coprime (diff 1 1 n / 2).natAbs
      ((pair 1 1 n).1*(pair 1 1 n).2).natAbs := by
  change Int.gcd (diff 1 1 n / 2)
    ((pair 1 1 n).1*(pair 1 1 n).2) = 1
  let b := diff 1 1 n / 2
  let d := (pair 1 1 n).1*(pair 1 1 n).2
  have hdiff : 2*b=diff 1 1 n := u_diff_even n
  dsimp [b,diff] at hdiff
  have hq := u_quad n
  have he : 3*b-d = 1 ∨ 3*b-d= -1 := by
    dsimp [quad,diff] at hq
    rcases hq with h|h
    · right; dsimp [b,d,diff]; nlinarith [hdiff,h]
    · left; dsimp [b,d,diff]; nlinarith [hdiff,h]
  change Int.gcd b d = 1
  apply Nat.dvd_one.mp
  rcases he with h|h
  · apply Int.gcd_dvd_iff.mpr
    refine ⟨3,-1,?_⟩
    change (1:ℤ) = b*3+d*(-1)
    omega
  · apply Int.gcd_dvd_iff.mpr
    refine ⟨-3,1,?_⟩
    change (1:ℤ) = b*(-3)+d*1
    omega

theorem phase12_coprime
  (p q : ℤ) (n : ℕ)
  (hmod : ((pair p q n).1%3=0 ∧ ((pair p q n).2%3=1 ∨ (pair p q n).2%3=2)) ∨
          ((pair p q n).1%3=1 ∧ (pair p q n).2%3=0))
  (hq : quad (pair p q n)=3 ∨ quad (pair p q n)= -3) :
    Nat.Coprime (diff p q n).natAbs
      (2*(pair p q n).1*(pair p q n).2).natAbs := by
  change Int.gcd (diff p q n)
    (2*(pair p q n).1*(pair p q n).2) = 1
  let b := diff p q n
  let d := 2*(pair p q n).1*(pair p q n).2
  have hbmod : b%3≠0 := by
    dsimp [b,diff]
    rcases hmod with ⟨hp,hq⟩|⟨hp,hq⟩
    · rw [Int.sub_emod,pow_two,pow_two,
          Int.mul_emod (pair p q n).1 (pair p q n).1 3,
          Int.mul_emod (pair p q n).2 (pair p q n).2 3,hp]
      rcases hq with h|h <;> rw [h] <;> decide
    · rw [Int.sub_emod,pow_two,pow_two,
          Int.mul_emod (pair p q n).1 (pair p q n).1 3,
          Int.mul_emod (pair p q n).2 (pair p q n).2 3,hp,hq]
      decide
  have he : 3*b-d=3 ∨ 3*b-d= -3 := by
    dsimp [quad,diff] at hq
    rcases hq with h|h
    · left; dsimp [b,d,diff]; nlinarith [h]
    · right; dsimp [b,d,diff]; nlinarith [h]
  have hd3 : Int.gcd b d ∣ 3 := by
    rcases he with h|h
    · apply Int.gcd_dvd_iff.mpr
      refine ⟨3,-1,?_⟩
      change (3:ℤ) = b*3+d*(-1)
      omega
    · apply Int.gcd_dvd_iff.mpr
      refine ⟨-3,1,?_⟩
      change (3:ℤ) = b*(-3)+d*1
      omega
  change Int.gcd b d = 1
  have hd_bound : Int.gcd b d ≤ 3 := Nat.le_of_dvd (by decide) hd3
  have hcases : Int.gcd b d = 1 ∨ Int.gcd b d = 3 := by
    interval_cases (Int.gcd b d) <;> simp_all
  rcases hcases with h|h
  · exact h
  · have hdvd : (3:ℤ) ∣ b := by
      have ht := Int.gcd_dvd_left b d
      rw [h] at ht
      exact ht
    have hzero : b%3=0 := Int.emod_eq_zero_of_dvd hdvd
    exact (hbmod hzero).elim

theorem v_coprime (n : ℕ) :
    Nat.Coprime (diff 3 2 n).natAbs
      (2*(pair 3 2 n).1*(pair 3 2 n).2).natAbs := by
  apply phase12_coprime 3 2 n (Or.inl (v_mod3 n)) (v_quad n)

theorem w_coprime (n : ℕ) :
    Nat.Coprime (diff 4 3 n).natAbs
      (2*(pair 4 3 n).1*(pair 4 3 n).2).natAbs := by
  apply phase12_coprime 4 3 n (Or.inr (w_mod3 n))
  rcases w_quad n with h|h
  · right; exact h
  · left; exact h



theorem phase_num (p q : ℤ) (n : ℕ)
    (hcop : Nat.Coprime (diff p q n).natAbs
      (2*(pair p q n).1*(pair p q n).2).natAbs)
    (hp : 0 < (pair p q n).1) (hq : 0 < (pair p q n).2) :
    ((((pair p q n).1:ℚ)^2-((pair p q n).2:ℚ)^2)/
      (2*((pair p q n).1:ℚ)*((pair p q n).2:ℚ))).num =
      diff p q n := by
  have hd : 0 < 2*(pair p q n).1*(pair p q n).2 := by positivity
  have heq :
      (((pair p q n).1:ℚ)^2-((pair p q n).2:ℚ)^2)/
        (2*((pair p q n).1:ℚ)*((pair p q n).2:ℚ)) =
        (diff p q n:ℚ)/(2*(pair p q n).1*(pair p q n).2:ℤ) := by
    unfold diff
    push_cast
    ring
  rw [heq]
  exact Rat.num_div_eq_of_coprime hd hcop

theorem phase0_num (n : ℕ) :
    ((((pair 1 1 n).1:ℚ)^2-((pair 1 1 n).2:ℚ)^2)/
      (2*((pair 1 1 n).1:ℚ)*((pair 1 1 n).2:ℚ))).num =
      diff 1 1 n / 2 := by
  let p := (pair 1 1 n).1
  let q := (pair 1 1 n).2
  let b := diff 1 1 n / 2
  let d := p*q
  have hpq := pair_pos 1 1 (by decide) (by decide) n
  have hd : 0 < d := mul_pos hpq.1 hpq.2
  have hcop := diff_phase0_coprime n
  change Nat.Coprime b.natAbs d.natAbs at hcop
  have hdiv := u_diff_even n
  change 2*b=p^2-q^2 at hdiv
  have hrat : (2:ℚ)*((b:ℤ):ℚ) = (p:ℚ)^2-(q:ℚ)^2 := by
    exact_mod_cast hdiv
  have heq : ((p:ℚ)^2-(q:ℚ)^2)/(2*(p:ℚ)*(q:ℚ)) =
    (b:ℚ)/(d:ℚ) := by
    have hp : (p:ℚ)≠0 := by exact_mod_cast hpq.1.ne'
    have hq : (q:ℚ)≠0 := by exact_mod_cast hpq.2.ne'
    dsimp [d]
    rw [← hrat]
    field_simp
    push_cast
    ring
  change (((p:ℚ)^2-(q:ℚ)^2)/(2*(p:ℚ)*(q:ℚ))).num = b
  rw [heq]
  exact Rat.num_div_eq_of_coprime hd hcop

theorem num_v (n : ℕ) :
    ((((pair 3 2 n).1:ℚ)^2-((pair 3 2 n).2:ℚ)^2)/
      (2*((pair 3 2 n).1:ℚ)*((pair 3 2 n).2:ℚ))).num =
      diff 3 2 n := by
  have hpq := pair_pos 3 2 (by decide) (by decide) n
  exact phase_num 3 2 n (v_coprime n) hpq.1 hpq.2

theorem num_w (n : ℕ) :
    ((((pair 4 3 n).1:ℚ)^2-((pair 4 3 n).2:ℚ)^2)/
      (2*((pair 4 3 n).1:ℚ)*((pair 4 3 n).2:ℚ))).num =
      diff 4 3 n := by
  have hpq := pair_pos 4 3 (by decide) (by decide) n
  exact phase_num 4 3 n (w_coprime n) hpq.1 hpq.2

def raw (n : ℕ) : ℤ :=
    if n%3=0 then diff 1 1 (n/3)/2
    else if n%3=1 then diff 3 2 (n/3)
    else diff 4 3 (n/3)

theorem a_source (n : ℕ) : OMA.S_oeis_a195557.a n = raw n := by
  unfold OMA.S_oeis_a195557.a raw
  rw [conv_eq]
  split
  · exact phase0_num (n/3)
  · split
    · exact num_v (n/3)
    · exact num_w (n/3)

theorem raw_initial :
    raw 0=0 ∧ raw 1=5 ∧ raw 2=7 ∧ raw 3=12 ∧ raw 4=155 ∧
    raw 5=301 ∧ raw 6=444 ∧ raw 7=5921 ∧ raw 8=11395 := by
  decide +kernel

theorem raw_rec (n : ℕ) :
    raw (n+9) = 37*raw (n+6)+37*raw (n+3)-raw n := by
  have h9mod : (n+9)%3=n%3 := by omega
  have h6mod : (n+6)%3=n%3 := by omega
  have h3mod : (n+3)%3=n%3 := by omega
  have h9div : (n+9)/3=n/3+3 := by omega
  have h6div : (n+6)/3=n/3+2 := by omega
  have h3div : (n+3)/3=n/3+1 := by omega
  unfold raw
  rw [h9mod,h6mod,h3mod,h9div,h6div,h3div]
  by_cases h0 : n%3=0
  · simp only [h0,ite_true]
    have hu0 := u_diff_even (n/3)
    have hu1 := u_diff_even (n/3+1)
    have hu2 := u_diff_even (n/3+2)
    have hu3 := u_diff_even (n/3+3)
    have hr := diff_rec 1 1 (n/3)
    omega
  · simp only [h0,ite_false]
    by_cases h1 : n%3=1
    · simp only [h1,ite_true]
      exact diff_rec 3 2 (n/3)
    · simp only [h1,ite_false]
      exact diff_rec 4 3 (n/3)


open PowerSeries

private theorem coeff_int_mul (k : ℤ) (p : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((k:ℤ⟦X⟧)*p) = k*PowerSeries.coeff n p := by
  rw [show (k:ℤ⟦X⟧) = PowerSeries.C k by simp]
  exact PowerSeries.coeff_C_mul n p k

theorem gf_raw :
    ((1-37*X^3-37*X^6+X^9)*mk raw : ℤ⟦X⟧) =
      -X*(X^7-X^6-42*X^4+30*X^3-12*X^2-7*X-5) := by
  calc
    ((1-37*X^3-37*X^6+X^9)*mk raw : ℤ⟦X⟧) =
      mk raw - C (37:ℤ)*(X^3*mk raw) - C (37:ℤ)*(X^6*mk raw) + X^9*mk raw := by
        simp; ring
    _ = (C (5:ℤ)*X+C (7:ℤ)*X^2+C (12:ℤ)*X^3-C (30:ℤ)*X^4+C (42:ℤ)*X^5+X^7-X^8 : ℤ⟦X⟧) := by
      apply PowerSeries.ext
      intro n
      simp only [map_add, map_sub, PowerSeries.coeff_mk]
      simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
      by_cases h : n < 9
      · interval_cases n <;> norm_num [raw, diff, pair, T]
      · have h9 : (n-9)+9=n := by omega
        have h6 : (n-9)+6=n-3 := by omega
        have h3 : (n-9)+3=n-6 := by omega
        have hr := raw_rec (n-9)
        rw [h9,h6,h3] at hr
        have hn9 : 9 ≤ n := by omega
        simp only [if_pos hn9] at *
        omega
    _ = -X*(X^7-X^6-42*X^4+30*X^3-12*X^2-7*X-5) := by
        simp; ring

theorem main557 :
  (∀ n : ℕ, OMA.S_oeis_a195557.a (n+9) =
      37*OMA.S_oeis_a195557.a (n+6) +
      37*OMA.S_oeis_a195557.a (n+3) - OMA.S_oeis_a195557.a n) ∧
  ((1-37*X^3-37*X^6+X^9) * mk OMA.S_oeis_a195557.a : ℤ⟦X⟧) =
      -X*(X^7-X^6-42*X^4+30*X^3-12*X^2-7*X-5) := by
  constructor
  · intro n
    simp only [a_source]
    exact raw_rec n
  · simpa only [funext a_source] using gf_raw

end MSL557

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a195557.main :=
  MSL557.main557

#print axioms OMA.solution
