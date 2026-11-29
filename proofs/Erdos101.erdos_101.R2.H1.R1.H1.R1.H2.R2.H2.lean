import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2

open EuclideanGeometry Finset
open scoped BigOperators Classical

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R2
-- Credit: @jaredwilder
-- H2 := ∀ δ : ℝ, 0 < δ →     ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),       1 ≤ S.card →       (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →       δ * (S.card : ℝ) ^ 2 ≤ T.card →       ∃ y₀ : S,         δ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧         ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =           (T.filter (fun e => e.2.1 = y₀)).card

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2.H2 := by
  classical
  intro δ hδ S T hS hI hT
  have hcount : T.card = ∑ y : S, (T.filter (fun e => e.2.1 = y)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.2.1)
      (t := Finset.univ) (by simp [Set.MapsTo])
  have hsum : (T.card : ℝ) = ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) := by
    exact_mod_cast hcount
  have hne : (Finset.univ : Finset S).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_univ,Fintype.card_coe]; omega)
  have hle : (∑ _y : S, δ*(S.card : ℝ)) ≤
      ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) := by
    rw [← hsum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    calc
      (S.card : ℝ)*(δ*(S.card : ℝ)) = δ*(S.card : ℝ)^2 := by ring
      _ ≤ _ := hT
  obtain ⟨y,_,hy⟩ := Finset.exists_le_of_sum_le hne hle
  refine ⟨y,hy,Finset.card_image_iff.mpr ?_⟩
  intro a ha b hb hab
  have ha' := Finset.mem_filter.mp (show a ∈ T.filter (fun e => e.2.1 = y) from ha)
  have hb' := Finset.mem_filter.mp (show b ∈ T.filter (fun e => e.2.1 = y) from hb)
  apply hI ha'.1 hb'.1
  change line[ℝ, (a.1 : ℝ²), (a.2.1 : ℝ²)] = line[ℝ, (b.1 : ℝ²), (b.2.1 : ℝ²)]
  change a.1 = b.1 at hab
  rw [ha'.2,hb'.2,hab]
