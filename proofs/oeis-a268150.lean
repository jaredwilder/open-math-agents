import OMAStatements.S_oeis_a268150
import Mathlib
namespace MSLBinomial
open Finset
def c (n k : ℕ) : ℚ := ((2*n).choose (n+k):ℚ)
def innerSum (n m : ℕ) : ℚ :=
  ∑ q ∈ range (n-m+1), c n q*c n (m+q)*((m:ℚ)+2*q)^3
def reduced (n : ℕ) : ℚ :=
  ∑ m ∈ range (n+1), (8*(m:ℚ)^3*innerSum n m - 4*c n 0*c n m*(m:ℚ)^6)

private theorem cstep (n k : ℕ) (hk : k≤n) :
    c n (k+1)*((n:ℚ)+k+1)=c n k*((n:ℚ)-k) := by
  have h := Nat.choose_succ_right_eq (2*n) (n+k)
  have e : 2*n-(n+k)=n-k := by omega
  rw [e] at h
  unfold c
  push_cast
  have h' : (((2*n).choose (n+k+1):ℕ):ℚ)*((n:ℚ)+k+1) =
      (((2*n).choose (n+k):ℕ):ℚ)*((n:ℚ)-k) := by
    exact_mod_cast (show (2*n).choose (n+k+1)*(n+k+1)=(2*n).choose (n+k)*(n-k) from h)
  -- cast subtraction explicitly
  simpa only [Nat.add_assoc] using h'
private theorem czero (n k : ℕ) (hk : n<k) : c n k=0 := by
  unfold c
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  norm_num
private theorem telesc (F : ℕ → ℚ) (N : ℕ) :
    (∑ q ∈ range N, (F q-F (q+1)))=F 0-F N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; ring

def P (n m q : ℚ) : ℚ :=
  2*m^2*n-m^2+8*m*n*q-4*m*n+4*n^2+8*n*q^2-8*n*q
def F (n m q : ℕ) : ℚ :=
  c n q*c n (m+q)*((n:ℚ)+q)*((n:ℚ)+m+q)*P n m q
private theorem fstep (n m q : ℕ) (h : m+q≤n) :
    F n m q-F n m (q+1)=2*(n:ℚ)*(2*(n:ℚ)-1)*c n q*c n (m+q)*((m:ℚ)+2*q)^3 := by
  have h1 := cstep n q (by omega)
  have h2 := cstep n (m+q) h
  unfold F
  push_cast at h2
  rw [←Nat.add_assoc]
  have E : c n (q+1)*c n (m+q+1)*((n:ℚ)+(q+1))*((n:ℚ)+m+(q+1)) =
      c n q*c n (m+q)*((n:ℚ)-q)*((n:ℚ)-m-q) := by
    push_cast
    calc
      _ = (c n (q+1)*((n:ℚ)+q+1))*(c n (m+q+1)*((n:ℚ)+(↑m+↑q)+1)) := by ring
      _ = _ := by rw [h1,h2]; ring
  push_cast
  rw [E]
  unfold P
  push_cast
  ring
private theorem inner_formula (n m : ℕ) (h : m≤n) :
    2*(n:ℚ)*(2*(n:ℚ)-1)*innerSum n m = F n m 0 := by
  unfold innerSum
  rw [mul_sum]
  calc
    _ = ∑ q ∈ range (n-m+1), (F n m q-F n m (q+1)) := by
      apply sum_congr rfl
      intro q hq
      have hq' := mem_range.mp hq
      rw [fstep n m q (by omega)]
      ring
    _ = F n m 0 := by
      rw [telesc]
      have hz : c n (m+(n-m+1))=0 := czero _ _ (by omega)
      unfold F
      rw [hz]
      ring

def P3 (n q : ℚ) := n+q^2-q
def P5 (n q : ℚ) := 2*n^2+2*n*q^2-2*n*q-n+q^4-2*q^3+q
def F3 (n q : ℕ) := c n q*((n:ℚ)+q)*P3 n q
def F5 (n q : ℕ) := c n q*((n:ℚ)+q)*P5 n q
private theorem f3step (n q : ℕ) (h : q≤n) :
    F3 n q-F3 n (q+1)=2*c n q*(q:ℚ)^3 := by
  unfold F3
  push_cast
  rw [←add_assoc (n:ℚ) (q:ℚ) 1, cstep n q h]
  unfold P3
  ring
private theorem f5step (n q : ℕ) (h : q≤n) :
    F5 n q-F5 n (q+1)=2*c n q*(q:ℚ)^5 := by
  unfold F5
  push_cast
  rw [←add_assoc (n:ℚ) (q:ℚ) 1, cstep n q h]
  unfold P5
  ring
private theorem moment3 (n : ℕ) :
    2*(∑ q ∈ range (n+1),c n q*(q:ℚ)^3)=c n 0*(n:ℚ)^2 := by
  rw [mul_sum]
  calc
    _ = ∑ q ∈ range (n+1), (F3 n q-F3 n (q+1)) := by
      apply sum_congr rfl
      intro q hq
      rw [f3step n q (by have := mem_range.mp hq; omega)]
      ring
    _ = _ := by
      rw [telesc]
      unfold F3 P3
      rw [czero n (n+1) (by omega)]
      push_cast
      ring
private theorem moment5 (n : ℕ) :
    2*(∑ q ∈ range (n+1),c n q*(q:ℚ)^5)=c n 0*(n:ℚ)^2*(2*(n:ℚ)-1) := by
  rw [mul_sum]
  calc
    _ = ∑ q ∈ range (n+1), (F5 n q-F5 n (q+1)) := by
      apply sum_congr rfl
      intro q hq
      rw [f5step n q (by have := mem_range.mp hq; omega)]
      ring
    _ = _ := by
      rw [telesc]
      unfold F5 P5
      rw [czero n (n+1) (by omega)]
      push_cast
      ring
private theorem closed (n : ℕ) (hn : 0<n) :
    (2*(n:ℚ)-1)*reduced n = 2*(n:ℚ)^3*(8*(n:ℚ)^2-12*n+5)*(c n 0)^2 := by
  have hN : (n:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hf : ∀ m≤n, (2*(n:ℚ)-1)*(8*(m:ℚ)^3*innerSum n m-4*c n 0*c n m*(m:ℚ)^6) =
      4*(n:ℚ)*c n 0*(4*(n:ℚ)^2*(c n m*(m:ℚ)^3)+(2*(n:ℚ)-5)*(c n m*(m:ℚ)^5)) := by
    intro m hm
    have h := inner_formula n m hm
    unfold F P at h
    simp only [Nat.add_zero, Nat.cast_zero] at h
    apply mul_left_cancel₀ hN
    linear_combination (4*(m:ℚ)^3)*h
  unfold reduced
  rw [mul_sum]
  calc
    _ = ∑ m ∈ range (n+1), 4*(n:ℚ)*c n 0*(4*(n:ℚ)^2*(c n m*(m:ℚ)^3)+(2*(n:ℚ)-5)*(c n m*(m:ℚ)^5)) := by
      apply sum_congr rfl
      intro m hm
      exact hf m (by have := mem_range.mp hm; omega)
    _ = _ := by
      rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
      have h3 := moment3 n
      have h5 := moment5 n
      linear_combination (8*(n:ℚ)^3*c n 0)*h3 + (2*(n:ℚ)*c n 0*(2*(n:ℚ)-5))*h5

private theorem formula (n : ℕ) :
    reduced n = 2*(n:ℚ)^3*(8*(n:ℚ)^2-12*n+5)*(c n 0)^2/(2*(n:ℚ)-1) := by
  by_cases h : n=0
  · subst n
    norm_num [reduced,innerSum,c,sum_range_succ]
  · have hpos : 0<n := by omega
    have hn : (1:ℚ)≤n := by exact_mod_cast hpos
    apply (eq_div_iff (by linarith : 2*(n:ℚ)-1≠0)).2
    simpa only [mul_comm (reduced n)] using closed n hpos

private theorem centralStep (n : ℕ) :
    c (n+1) 0 = 2*(2*(n:ℚ)+1)*c n 0/((n:ℚ)+1) := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose] at h
  apply (eq_div_iff (by positivity : (n:ℚ)+1≠0)).2
  unfold c
  simp only [Nat.add_zero]
  have hq : ((n:ℚ)+1)*((2*(n+1)).choose (n+1):ℚ) =
      2*(2*(n:ℚ)+1)*((2*n).choose n:ℚ) := by exact_mod_cast h
  linarith only [hq]

theorem full (n : ℕ) (hn : 2≤n) :
    -(4621*(n:ℚ)-8921)*((n:ℚ)-1)^2*reduced n+
    4*(148256*(n:ℚ)^3-1055204*(n:ℚ)^2+2794799*(n:ℚ)-2529792)*reduced (n-1)-
    64*(32443*(n:ℚ)-32400)*(2*(n:ℚ)-3)*(2*(n:ℚ)-5)*reduced (n-2)=0 := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+2 := ⟨n-2,by omega⟩
  rw [show k+2-1=k+1 by omega,show k+2-2=k by omega]
  rw [formula (k+2),formula (k+1),formula k,centralStep (k+1),centralStep k]
  push_cast
  by_cases hk : k=0
  · subst k
    norm_num [c]
  · have hp : (1:ℚ)≤k := by exact_mod_cast (show 1≤k by omega)
    have h1 : (k:ℚ)+1≠0 := by linarith
    have h2 : (k:ℚ)+1+1≠0 := by linarith
    have h3 : 2*(k:ℚ)-1≠0 := by linarith
    have h4 : 2*((k:ℚ)+1)-1≠0 := by linarith
    have h5 : 2*((k:ℚ)+2)-1≠0 := by linarith
    field_simp [h1,h2,h3,h4,h5] <;> ring_nf
    have hinv : (-1+(k:ℚ)*2)*(-1+(k:ℚ)*2)⁻¹=1 := mul_inv_cancel₀ (by linarith : -1+(k:ℚ)*2≠0)
    linear_combination -(c k 0)^2 * ((k:ℚ)^3*249492480+(k:ℚ)^4*1563155968+(k:ℚ)^5*3087809280+(k:ℚ)^6*326148224-(k:ℚ)^7*6239554816-(k:ℚ)^8*6243440512+(k:ℚ)^9*2821191424+(k:ℚ)^10*8959438336+(k:ℚ)^11*6547127296+(k:ℚ)^12*2126536704+(k:ℚ)^13*265773056)*hinv

end MSLBinomial

namespace MSLBinomialBridge
open Finset MSLBinomial
def center (n i : ℕ) := max (n-i) (i-n)
def w (k : ℕ) : ℚ := if k=0 then 1 else 2
def b (n i : ℕ) : ℚ := ((2*n).choose i : ℚ)
def term (p q : ℕ) : ℚ := |(p:ℚ)^2-(q:ℚ)^2|^3
def original (n : ℕ) : ℚ :=
  ∑ i ∈ range (2*n+1), ∑ j ∈ range (2*n+1), b n i*b n j*term (center n i) (center n j)

theorem one_axis (n : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range (2*n+1), b n i*f (center n i)) =
    ∑ k ∈ range (n+1), w k*c n k*f k := by
  rw [show 2*n+1=n+(n+1) by omega,sum_range_add]
  have hleft : (∑ i ∈ range n,b n i*f (center n i)) =
      ∑ i ∈ range n,c n (i+1)*f (i+1) := by
    rw [←sum_range_reflect (fun i => b n i*f (center n i)) n]
    apply sum_congr rfl
    intro i hi
    have hil := mem_range.mp hi
    have he : center n (n-1-i)=i+1 := by unfold center; omega
    rw [he]
    unfold b c
    have heq : n-1-i=2*n-(n+(i+1)) := by omega
    rw [heq,Nat.choose_symm (by omega)]
  have hright : (∑ i ∈ range (n+1),b n (n+i)*f (center n (n+i))) =
      ∑ i ∈ range (n+1),c n i*f i := by
    apply sum_congr rfl
    intro i hi
    have h : center n (n+i)=i := by unfold center; omega
    rw [h]
    rfl
  rw [hleft,hright,sum_range_succ' (fun i => c n i*f i),sum_range_succ' (fun i => w i*c n i*f i)]
  have hw : (∑ i ∈ range n,w (i+1)*c n (i+1)*f (i+1)) =
      2*∑ i ∈ range n,c n (i+1)*f (i+1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp [w]
    ring
  rw [hw]
  simp [w]
  ring

theorem two_axes (n : ℕ) :
    original n = ∑ p ∈ range (n+1), ∑ q ∈ range (n+1), (w p*c n p)*(w q*c n q)*term p q := by
  unfold original
  calc
    _ = ∑ i ∈ range (2*n+1), b n i*(∑ j ∈ range (2*n+1),b n j*term (center n i) (center n j)) := by
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      ring
    _ = ∑ i ∈ range (2*n+1), b n i*(∑ q ∈ range (n+1),w q*c n q*term (center n i) q) := by
      apply sum_congr rfl
      intro i hi
      rw [one_axis n]
    _ = ∑ p ∈ range (n+1), w p*c n p*(∑ q ∈ range (n+1),w q*c n q*term p q) := by
      exact one_axis n (fun p => ∑ q ∈ range (n+1),w q*c n q*term p q)
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      ring

theorem triangular (f : ℕ → ℕ → ℚ) (hs : ∀ p q, f p q=f q p)
    (hd : ∀ p, f p p=0) (N : ℕ) :
    (∑ p ∈ range N, ∑ q ∈ range N,f p q)=2*∑ p ∈ range N,∑ q ∈ range (p+1),f p q := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ (fun p => ∑ q ∈ range (p+1),f p q)]
    simp_rw [sum_range_succ (fun q => f _ q)]
    rw [sum_add_distrib,ih,hd]
    have he : (∑ p ∈ range N,f p N)=∑ q ∈ range N,f N q := by
      apply sum_congr rfl
      intro p hp
      exact hs p N
    rw [he]
    simp_rw [hd,add_zero]
    simp_rw [sum_range_succ (fun q => f _ q),hd,add_zero]
    ring

theorem shift_triangular (f : ℕ → ℕ → ℚ) (n : ℕ) :
    (∑ p ∈ range (n+1),∑ q ∈ range (p+1),f p q) =
     ∑ m ∈ range (n+1),∑ q ∈ range (n-m+1),f (m+q) q := by
  rw [←sum_sigma (range (n+1)) (fun p => range (p+1)) (fun x : Sigma (fun _ : ℕ => ℕ) => f x.1 x.2),←sum_sigma (range (n+1)) (fun m => range (n-m+1)) (fun x : Sigma (fun _ : ℕ => ℕ) => f (x.1+x.2) x.2)]
  refine sum_bij' (fun x _ => ⟨x.1-x.2,x.2⟩) (fun x _ => ⟨x.1+x.2,x.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_sigma.mp hx
    apply mem_sigma.mpr
    simp only [mem_range] at h1 h2 ⊢
    constructor <;> omega
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_sigma.mp hx
    apply mem_sigma.mpr
    simp only [mem_range] at h1 h2 ⊢
    constructor <;> omega
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_sigma.mp hx
    simp only [mem_range] at h1 h2
    rcases x with ⟨p,q⟩
    dsimp at *
    have he : p-q+q=p := by omega
    rw [he]
  · intro x hx
    cases x
    simp
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_sigma.mp hx
    simp only [mem_range] at h1 h2
    have he : x.1-x.2+x.2=x.1 := by omega
    dsimp
    rw [he]

theorem original_eq (n : ℕ) : original n=reduced n := by
  rw [two_axes]
  let f := fun p q => (w p*c n p)*(w q*c n q)*term p q
  change (∑ p ∈ range (n+1), ∑ q ∈ range (n+1), f p q)=reduced n
  have hs : ∀ p q, f p q=f q p := by
    intro p q
    unfold f term
    rw [abs_sub_comm]
    ring
  have hd : ∀ p, f p p=0 := by intro p; simp [f,term]
  rw [triangular f hs hd,shift_triangular f n,mul_sum]
  unfold reduced
  apply sum_congr rfl
  intro m hm
  by_cases h : m=0
  · subst m
    simp [f,term]
  · have hmpos : 0 < m := by omega
    have hf : ∀ q : ℕ, 2*f (m+q) q =
      8*(m:ℚ)^3*(c n q*c n (m+q)*((m:ℚ)+2*q)^3) -
       (if q=0 then 4*c n 0*c n m*(m:ℚ)^6 else 0) := by
      intro q
      unfold f term
      have hle : (q:ℚ)^2≤((m+q:ℕ):ℚ)^2 := by
        push_cast
        have hm : 0 ≤ (m:ℚ) := by positivity
        have hq : 0 ≤ (q:ℚ) := by positivity
        gcongr
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have hp : m+q≠0 := by omega
      by_cases hq : q=0
      · subst q
        simp [w,h]
        ring
      · simp only [w,if_neg hq,if_neg hp,if_false]
        push_cast
        ring
    rw [mul_sum]
    simp_rw [hf]
    rw [sum_sub_distrib,←mul_sum]
    unfold innerSum
    have h0 : 0∈range (n-m+1) := by simp
    simp [h0]
end MSLBinomialBridge

namespace MSLBinomialBridge
open Finset MSLBinomial
theorem center_sq (n i : ℕ) : (center n i:ℚ)^2=((i:ℚ)-n)^2 := by
  unfold center
  by_cases h : i≤n
  · rw [max_eq_left (by omega),Nat.cast_sub h]
    ring
  · have h' : n ≤ i := by omega
    rw [max_eq_right (by omega),Nat.cast_sub h']
theorem exact_source (n : ℕ) : OMA.S_oeis_a268150.a n = reduced n := by
  rw [←original_eq n]
  unfold OMA.S_oeis_a268150.a original
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  unfold b term
  rw [center_sq,center_sq]
end MSLBinomialBridge

theorem OMA.solution : type_of% @OMA.S_oeis_a268150.main := by
  intro n hn
  simp only [MSLBinomialBridge.exact_source]
  exact MSLBinomial.full n hn
