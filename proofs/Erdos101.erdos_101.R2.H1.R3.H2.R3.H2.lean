import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3
import Mathlib

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H2 := by
  intro η₀ hη₀ S T₀ hED hT₀
  have hcap : ∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card := fun x => by
    let Fx := T₀.filter (fun e => e.1 = x)
    let f : S × S × S → S := fun e => e.2.1
    have hmaps : (Fx : Set (S × S × S)).MapsTo f ((Finset.univ : Finset S) : Set S) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    have hinj : (Fx : Set (S × S × S)).InjOn f := by
      intro e1 he1 e2 he2 heq
      obtain ⟨h1T, hx1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he1)
      obtain ⟨h2T, hx2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he2)
      rcases e1 with ⟨x1, y1, z1⟩
      rcases e2 with ⟨x2, y2, z2⟩
      dsimp only [f] at heq hx1 hx2
      subst hx1; subst hx2; subst heq
      have hz : z1 = z2 := hED.inj₂ h1T h2T
      subst hz
      rfl
    calc
      Fx.card ≤ (Finset.univ : Finset S).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = Fintype.card S := Finset.card_univ
      _ = S.card := Fintype.card_coe S
  refine ⟨hcap, ?_⟩
  rcases Nat.eq_zero_or_pos S.card with hSz | hSpos
  · simp only [hSz, Nat.cast_zero]
    have : η₀ ^ 2 * (0 : ℝ) ^ 3 = 0 := by ring
    rw [this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSR_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hsum_nat : ∑ x : S, (T₀.filter (fun e => e.1 = x)).card = T₀.card := by
    have h1 : ∀ x ∈ (Finset.univ : Finset S), (T₀.filter (fun e => e.1 = x)).card =
        ∑ e ∈ T₀, if e.1 = x then 1 else 0 := fun x _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ T₀, (∑ x : S, if e.1 = x then 1 else 0) = 1 := fun e _ => by
      simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum : ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) = (T₀.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S) (fun _ => (1 : ℝ))
    (fun x => ((T₀.filter (fun e => e.1 = x)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  have hmul : (S.card : ℝ) * (η₀ ^ 2 * (S.card : ℝ) ^ 3) ≤
      (S.card : ℝ) * ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) * (η₀ ^ 2 * (S.card : ℝ) ^ 3) = (η₀ * (S.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (T₀.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hT₀ 2
      _ ≤ (S.card : ℝ) * ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := hcs
  exact le_of_mul_le_mul_left hmul hSR_pos
