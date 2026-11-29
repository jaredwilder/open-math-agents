import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3
-- Credit: @jaredwilder
-- H1 := ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H1 := by
  intro n p j hp hj hcarry
  let b := j + Nat.log p (n+n)+2
  have hb : Nat.log p (n+n) < b := by dsimp [b]; omega
  have hjb : j < b := by dsimp [b]; omega
  have hpow : 0 < p^j := pow_pos hp.pos _
  have hbig : p^j ≤ n%p^j + n%p^j := by
    by_contra hneg
    have hadd := Nat.add_div (a:=n) (b:=n) (c:=p^j) hpow
    simp only [if_neg (show ¬ p^j ≤ n%p^j + n%p^j from hneg), add_zero] at hadd
    have heq : (2 * n) / p ^ j = 2 * (n / p ^ j) := by simpa only [two_mul] using hadd
    omega
  have hm : j ∈ (Finset.Ico 1 b).filter (fun i => p^i ≤ n%p^i + n%p^i) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hj,hjb⟩,hbig⟩
  have hcount : 0 < ((Finset.Ico 1 b).filter (fun i => p^i ≤ n%p^i + n%p^i)).card := Finset.card_pos.mpr ⟨j,hm⟩
  have hfact : (n.centralBinom).factorization p = ((Finset.Ico 1 b).filter (fun i => p^i ≤ n%p^i + n%p^i)).card := by
    simpa [Nat.centralBinom, two_mul] using (Nat.factorization_choose' (p:=p) (n:=n) (k:=n) (b:=b) hp hb)
  have hpos : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  exact (hp.dvd_iff_one_le_factorization hpos).mpr (by omega)
