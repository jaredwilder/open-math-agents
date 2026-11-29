import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3
import Mathlib

open Finset
open scoped BigOperators

/-! Double-count incidences and apply Cauchy-Schwarz. -/

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3
-- Credit: @jaredwilder
-- H2 := ∀ (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)),     Δ ⊆ U.powersetCard 3 →     9 * Δ.card ^ 2 ≤ U.card * ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card ^ 2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H2 := by
  classical
  intro U Δ hΔ
  have hsum : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card = 3 * Δ.card := by
    calc
      _ = ∑ v ∈ U, ∑ s ∈ Δ, if v ∈ s then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro v hv
        rw [← sum_filter, card_eq_sum_ones]
      _ = ∑ s ∈ Δ, ∑ v ∈ U, if v ∈ s then (1 : ℕ) else 0 := sum_comm
      _ = ∑ s ∈ Δ, 3 := by
        apply sum_congr rfl
        intro s hs
        obtain ⟨hsub, hc⟩ := mem_powersetCard.mp (hΔ hs)
        rw [← sum_filter, ← card_eq_sum_ones]
        have hf : U.filter (fun v => v ∈ s) = s := by
          ext v
          simp only [mem_filter]
          exact ⟨And.right, fun h => ⟨hsub h,h⟩⟩
        rw [hf,hc]
      _ = 3 * Δ.card := by simp [Nat.mul_comm]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) U (fun _ => 1) (fun v => (Δ.filter (fun s => v ∈ s)).card)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hsum] at h
  simpa [mul_pow] using h

