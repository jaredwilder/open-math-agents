import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2

import Mathlib.Algebra.Order.Chebyshev

open EuclideanGeometry Finset
open scoped BigOperators Classical

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R2
-- Credit: @jaredwilder
-- H1 := ∀ δ : ℝ, 0 < δ →     ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),       (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →       δ * (S.card : ℝ) ^ 2 ≤ T.card →       (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) ∧       δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2.H1 := by
  classical
  intro δ hδ S T hI hT
  constructor
  · intro x
    let U := T.filter (fun e => e.1 = x)
    have hinj : Set.InjOn (fun e : S × S × S => e.2.1) (U : Set (S × S × S)) := by
      intro a ha b hb hab
      have ha' := Finset.mem_filter.mp (show a ∈ U from ha)
      have hb' := Finset.mem_filter.mp (show b ∈ U from hb)
      apply hI ha'.1 hb'.1
      change line[ℝ, (a.1 : ℝ²), (a.2.1 : ℝ²)] = line[ℝ, (b.1 : ℝ²), (b.2.1 : ℝ²)]
      change a.2.1 = b.2.1 at hab
      rw [ha'.2,hb'.2,hab]
    calc
      U.card = (U.image (fun e => e.2.1)).card := (Finset.card_image_iff.mpr hinj).symm
      _ ≤ S.card := by simpa using (Finset.card_le_univ (U.image (fun e => e.2.1)))
  · have hcount : T.card = ∑ x : S, (T.filter (fun e => e.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.1)
        (t := Finset.univ) (by simp [Set.MapsTo])
    have hsum : (T.card : ℝ) = ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) := by
      exact_mod_cast hcount
    have hCS := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset S)) (f := fun x => ((T.filter (fun e => e.1 = x)).card : ℝ))
    rw [← hsum] at hCS
    simp only [Finset.card_univ,Fintype.card_coe] at hCS
    by_cases h0 : S.card = 0
    · have hn0 : (S.card : ℝ) = 0 := by exact_mod_cast h0
      calc
        δ^2 * (S.card : ℝ)^3 = 0 := by rw [hn0]; ring
        _ ≤ _ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    · have hn : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hd : 0 ≤ δ * (S.card : ℝ)^2 := by positivity
      have h2 : (δ*(S.card : ℝ)^2)^2 ≤ (T.card : ℝ)^2 := pow_le_pow_left₀ hd hT 2
      refine le_of_mul_le_mul_left ?_ hn
      calc
        (S.card : ℝ) * (δ^2*(S.card : ℝ)^3) = (δ*(S.card : ℝ)^2)^2 := by ring
        _ ≤ (T.card : ℝ)^2 := h2
        _ ≤ _ := hCS
