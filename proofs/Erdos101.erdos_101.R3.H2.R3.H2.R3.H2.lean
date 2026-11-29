import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3

open Finset

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3
-- Credit: @jaredwilder
-- H2 := ∀ (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)),     Δ ⊆ U.powersetCard 3 →     9 * Δ.card ^ 2 ≤ U.card * ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card ^ 2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H2 := by
  intro U D hD
  classical
  let f (v : EuclideanSpace ℝ (Fin 2)) := (D.filter (fun s => v ∈ s)).card
  have hsum : ∑ v ∈ U, f v = 3*D.card := by
    calc
      _ = ∑ v ∈ U, ∑ s ∈ D, if v ∈ s then (1:ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        dsimp [f]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ s ∈ D, ∑ v ∈ U, if v ∈ s then (1:ℕ) else 0 := Finset.sum_comm
      _ = ∑ s ∈ D, 3 := by
        apply Finset.sum_congr rfl
        intro s hs
        obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp (hD hs)
        rw [← Finset.sum_filter]
        have heq : U.filter (fun v => v ∈ s) = s := by
          ext v
          simp only [Finset.mem_filter]
          exact ⟨And.right,fun hv => ⟨hsub hv,hv⟩⟩
        simp [heq,hcard]
      _ = _ := by simp [Nat.mul_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℕ)) f
  simp at hcs
  rw [hsum] at hcs
  calc
    9 * D.card ^ 2 = (3*D.card)^2 := by ring
    _ ≤ _ := hcs
