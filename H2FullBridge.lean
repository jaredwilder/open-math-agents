import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2

namespace OMA.No19H2Bridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2 hiding H1 H2 main

theorem bridge_to_parent
    (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1.H2) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2.H2 := by
  obtain ⟨A,hA⟩ := parent
  refine ⟨A, fun n hn hsq S hS hadm1 hadm2 ha h16 h3 h5 h7 h19 hres hp hq => ?_⟩
  have ha4 : 4 ∣ padicValNat 2 n := dvd_trans (by norm_num) h16
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    exact factorization_eq_one_of_notMem hn.2 hS (Nat.prime_of_mem_primeFactors hr) hr2
      (Nat.dvd_of_mem_primeFactors hr) hrS
  have hz : ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2 := by
    obtain ⟨k,hk⟩ := ha4
    have hmod : (2 ^ padicValNat 2 n + 1) % 3 = 2 := by
      rw [hk, pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    obtain ⟨z,hzp,hzd,hz3⟩ := exists_prime_mod3 _ hmod
    refine ⟨z, ?_, hzd,hz3⟩
    by_contra hzS
    have hz2 : z ≠ 2 := by
      rintro rfl
      have hh : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 (by omega))).mp hzd
      omega
    have hz5 : z ≠ 5 := by
      rintro rfl
      rw [hk, mul_comm 4 k, pow_mul] at hzd
      exact not_dvd_fourth_5 _ hzd
    have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
    have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
    have hb := prod_eq_two_mul_up hn
    have hdd : z ∣ 2 * n := by
      rw [← hb]
      have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
      have hzD : z ∣ 1 + 2 ^ n.factorization 2 := by simpa [hfac,add_comm] using hzd
      exact hzD.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m)
    have hzn : z ∣ n := (hzp.dvd_mul.mp hdd).resolve_left (by
      intro h
      exact hz2 ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp h))
    have hzm := Nat.mem_primeFactors.mpr ⟨hzp,hzn,hn.2.ne'⟩
    have := hres z hzm hz2 (by omega) hz5 hzS
    omega
  apply hA n hn hsq S hS hadm1 hadm2 ha4 h3 h5 h7 h19
  intro N hSN hN hprod
  refine ⟨?_,?_,?_⟩
  · obtain ⟨z,hzs,hzd,hz3⟩ := hz
    exact ⟨z,hSN hzs,hzd,hz3⟩
  · intro z hzN hz3
    by_contra hodd
    have hz5 : z ≠ 5 := by have := (hN z hzN).2.1; omega
    have hz2 : z ≠ 2 := by have := (hN z hzN).2.1; omega
    have hpos : 0 < n.factorization z := by
      by_contra! h
      have : n.factorization z = 0 := by omega
      rw [this] at hodd
      exact hodd (by decide)
    have hzm := Nat.mem_primeFactors.mpr ⟨(hN z hzN).1,Nat.dvd_of_factorization_pos hpos.ne',hn.2.ne'⟩
    have h3fac : n.factorization 3 = 1 := factorization_eq_one_of_notMem hn.2 hS (by norm_num)
      (by norm_num) h3 (fun h => by have := (hadm1 3 h).1; omega)
    have h5fac : n.factorization 5 = 1 := factorization_eq_one_of_notMem hn.2 hS (by norm_num)
      (by norm_num) h5 (fun h => by have := (hadm1 5 h).1; omega)
    obtain ⟨r,hr,hrd,hu⟩ := unique_factor_of_simple_prime hn (by norm_num : Nat.Prime 3) (by norm_num) h3fac
    have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h5,hn.2.ne'⟩
    have hr5 : r = 5 := by
      by_contra hh
      exact hu 5 (Finset.mem_erase.mpr ⟨Ne.symm hh,h5m⟩) (by rw [h5fac]; norm_num)
    subst r
    have he : n.factorization z = 2 * (n.factorization z / 2) + 1 := by
      have hmod : n.factorization z % 2 ≠ 0 := by
        intro h
        exact hodd ⟨n.factorization z / 2, by omega⟩
      omega
    have hzd : 3 ∣ 1 + z ^ n.factorization z := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hz3, he, pow_succ, pow_mul, Nat.mul_mod]
      norm_num
      have hh : (4 ^ (n.factorization z / 2)) % 3 = 1 := by
        rw [Nat.pow_mod]; norm_num
      rw [Nat.add_mod, Nat.mul_mod, hh]
    exact hu z (Finset.mem_erase.mpr ⟨hz5,hzm⟩) hzd
  · by_contra hno
    have hbound := two_adic_le_nine_of_no_five_chain hn hN hprod
      (fun r hr hr2 hrN => hs r hr hr2 (fun hh => hrN (hSN hh)))
      (fun _ _ p hpp hpn hpN hpd => hno ⟨p,hpp,hpn,hpN,hpd⟩)
    omega

end OMA.No19H2Bridge
#print axioms OMA.No19H2Bridge.bridge_to_parent
