import Residual
/-! Exact residual balance bridge. -/
namespace Core243Residual
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def fixed : Finset ℕ := {5,7,11,13,19,23,31,61,367}

theorem initial (b : ℕ) (U : Finset ℕ) (hb : 41 < b)
    (hU : ∀ q ∈ U, q.Prime ∧ q ∉ ({2,3,5,7,11,13,19,23,31,61,367,5503} : Finset ℕ))
    (hbe : b % 2 = 0)
    (E : (2^(23+b)+1)*(∏ q∈U,(q+1)) = 2^b*(9*367*11*13*19)*(∏ q∈U,q)) :
    ∃ P : Finset ℕ, Ctx P (23+b) ∧ St P [5,7,11,13,19,23,31,61,367] [3,5503] 3 := by
  classical
  let P := fixed ∪ U
  have hd : Disjoint fixed U := by
    rw [Finset.disjoint_left]
    intro q hq hqu
    exact (hU q hqu).2 (by
      simp [fixed] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · simp [fixed] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · refine ⟨(hU p h).1,?_⟩
      rintro rfl
      exact (hU 2 h).2 (by decide)
  have hnot (p : ℕ) (hp : p = 3 ∨ p = 5503) : p ∉ P := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · rcases hp with rfl|rfl <;> exact (by decide : _ ∉ fixed) h
    · rcases hp with rfl|rfl <;> exact (hU _ h).2 (by decide)
  have f1 : (∏ p∈fixed,(p+1)) = 2826059120640 := by decide
  have f2 : (∏ p∈fixed,p) = 1517899828445 := by decide
  have EE : (2^(23+b)+1)*244*(∏ p∈P,(p+1)) = 2^(23+b+1)*243*(∏ p∈P,p) := by
    change (2^(23+b)+1)*244*(∏ p∈fixed ∪ U,(p+1)) = 2^(23+b+1)*243*(∏ p∈fixed ∪ U,p)
    rw [Finset.prod_union hd (f := fun p => p+1),Finset.prod_union hd (f := fun p => p),f1,f2]
    have h := congrArg (fun x : ℕ => 244 * 2826059120640 * x) E
    rw [show 23+b+1 = 24+b by omega,pow_add]
    linear_combination h
  have hk : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have e : c = 3 := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow (show c ∣ 3^5 from hd))
    simp [e]
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := facts (m := 23+b) (K' := 244) hP hk EE
  have hprod0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hrhs0 : 2^(23+b+1)*243*∏ p∈P,p ≠ 0 := mul_ne_zero (by positivity) hprod0
  have hfacP : (∏ p ∈ P,p).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    obtain ⟨p,hp,hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hd
    exact hnot 3 (Or.inl rfl) (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hpd) ▸ hp)
  have h3rhs : (2^(23+b+1)*243*∏ p∈P,p).factorization 3 = 5 := by
    rw [Nat.factorization_mul (by positivity) hprod0, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by decide : (243:ℕ) ≠ 0), Finsupp.add_apply,
      hfacP, Nat.factorization_pow, Finsupp.smul_apply]
    have h23 : (2:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have h33 : (243:ℕ).factorization 3 = 5 := by
      rw [show (243:ℕ)=3^5 by decide, Nat.factorization_pow,Finsupp.smul_apply,Nat.Prime.factorization_self Nat.prime_three]; simp
    simp [h23,h33]
  have hled : ¬3^5 ∣ ∏ p∈P,(p+1) := by
    intro hd
    have hseed : 3 ∣ 2^(23+b)+1 := three_dvd_two_pow_add_one (by omega)
    have hdiv : 3^6 ∣ 2^(23+b+1)*243*∏ p∈P,p := by
      rw [← EE,show (2^(23+b)+1)*244*(∏ p∈P,(p+1)) = 244*((2^(23+b)+1)*(∏ p∈P,(p+1))) by ring]
      exact (show 3^6 ∣ (2^(23+b)+1)*(∏ p∈P,(p+1)) from by rw [show (3:ℕ)^6 = 3*3^5 by decide]; exact Nat.mul_dvd_mul hseed hd).mul_left _
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization hrhs0).mp hdiv
    omega
  have C : Ctx P (23+b) := ⟨hP,EE,by simpa using s1,by simpa using s3,by simpa using s6,
    s8 61 (by norm_num) (by decide) (by decide) (by decide),hled,by omega,hnot 5503 (Or.inr rfl)⟩
  refine ⟨P,C,?_,by decide,?_,?_⟩
  · intro p hp
    apply Finset.mem_union_left
    simpa [fixed] using hp
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    exact hnot p hp
  · intro p hp hlt
    have := (hP p hp).1.two_le
    have := (hP p hp).2
    omega

#print axioms initial
end Core243Residual
