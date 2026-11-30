import OMAStatements.S_mo_204409
import Mathlib
open MeasureTheory Set
namespace OMA.S_mo_204409

private theorem IsExtension.bound {m : Charge} (hm : IsExtension m) (A : Set ℝ) :
    m A ≤ 1 := by
  have hsum := hm.2.2.2.1 A Aᶜ disjoint_compl_right
  rw [union_compl_self] at hsum
  have hpos := hm.1 Aᶜ
  linarith [hm.2.2.1]

private def extensions : Set Charge := {m | IsExtension m}

private theorem extensions_subset_cube :
    extensions ⊆ Set.univ.pi (fun _ : Set ℝ => Set.Icc (0:ℝ) 1) := by
  intro m hm
  rw [Set.mem_univ_pi]
  intro A
  exact ⟨hm.1 A, IsExtension.bound hm A⟩

private theorem closed_nonneg :
    IsClosed {m : Charge | ∀ A : Set ℝ, 0 ≤ m A} := by
  have h : IsClosed (⋂ A : Set ℝ, {m : Charge | 0 ≤ m A}) := by
    apply isClosed_iInter
    intro A
    exact isClosed_le continuous_const (continuous_apply A)
  convert h using 1
  ext m
  simp

private theorem closed_additive :
    IsClosed {m : Charge | ∀ A B : Set ℝ, Disjoint A B →
      m (A ∪ B) = m A + m B} := by
  have h : IsClosed (⋂ A : Set ℝ, ⋂ B : Set ℝ,
      {m : Charge | Disjoint A B → m (A∪B)=m A+m B}) := by
    apply isClosed_iInter
    intro A
    apply isClosed_iInter
    intro B
    by_cases hAB : Disjoint A B
    · simpa [hAB] using isClosed_eq (continuous_apply (A∪B))
        ((continuous_apply A).add (continuous_apply B))
    · simp [hAB]
  convert h using 1
  ext m
  simp

private theorem closed_reference :
    IsClosed {m : Charge | ∀ A : Set ℝ, MeasurableSet A → m A = refMass A} := by
  have h : IsClosed (⋂ A : Set ℝ,
      {m : Charge | MeasurableSet A → m A=refMass A}) := by
    apply isClosed_iInter
    intro A
    by_cases hA : MeasurableSet A
    · simpa [hA] using isClosed_eq (continuous_apply A)
        (continuous_const : Continuous fun (_ : Charge) => refMass A)
    · simp [hA]
  convert h using 1
  ext m
  simp

private theorem extensions_closed : IsClosed extensions := by
  change IsClosed {m : Charge | (∀ A : Set ℝ, 0 ≤ m A) ∧
    m ∅=0 ∧ m Set.univ=1 ∧
    (∀ A B : Set ℝ, Disjoint A B → m (A∪B)=m A+m B) ∧
    (∀ A : Set ℝ, MeasurableSet A → m A=refMass A)}
  have h : IsClosed
    ({m : Charge | ∀ A : Set ℝ, 0 ≤ m A} ∩
     {m : Charge | m ∅=0} ∩
     {m : Charge | m Set.univ=1} ∩
     {m : Charge | ∀ A B : Set ℝ, Disjoint A B → m (A ∪ B)=m A+m B} ∩
     {m : Charge | ∀ A : Set ℝ, MeasurableSet A → m A=refMass A}) := by
    exact (((closed_nonneg.inter
      (isClosed_eq (continuous_apply ∅) continuous_const)).inter
      (isClosed_eq (continuous_apply Set.univ) continuous_const)).inter
      closed_additive).inter closed_reference
  convert h using 1
  ext m
  simp [IsExtension, and_assoc]

private theorem extensions_compact : IsCompact extensions := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun A : Set ℝ => isCompact_Icc)) extensions_closed
  exact extensions_subset_cube

end OMA.S_mo_204409

namespace OMA.S_mo_204409

private theorem split_not_extreme
    (m : Charge) (hm : IsExtension m) (X : Set ℝ)
    (hhalf : m X = 1/2)
    (hSplit : ∀ A : Set ℝ, MeasurableSet A → m (A∩X) = refMass A/2) :
    m ∉ extensions.extremePoints ℝ := by
  let m1 : Charge := fun A => 2*m (A∩X)
  let m2 : Charge := fun A => 2*m (A∩Xᶜ)
  have hXcomp : m Xᶜ = 1/2 := by
    have hmadd := hm.2.2.2.1 X Xᶜ disjoint_compl_right
    rw [union_compl_self] at hmadd
    linarith [hm.2.2.1]
  have h1 : IsExtension m1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A
      exact mul_nonneg (by norm_num) (hm.1 _)
    · simp [m1, hm.2.1]
    · simp [m1, hhalf]
    · intro A B hAB
      dsimp [m1]
      have hdisj : Disjoint (A∩X) (B∩X) := hAB.mono inter_subset_left inter_subset_left
      have ha := hm.2.2.2.1 (A∩X) (B∩X) hdisj
      rw [←union_inter_distrib_right] at ha
      rw [ha]
      ring
    · intro A hA
      dsimp [m1]
      rw [hSplit A hA]
      ring
  have h2 : IsExtension m2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A
      exact mul_nonneg (by norm_num) (hm.1 _)
    · simp [m2, hm.2.1]
    · simp [m2, hXcomp]
    · intro A B hAB
      dsimp [m2]
      have hdisj : Disjoint (A∩Xᶜ) (B∩Xᶜ) := hAB.mono inter_subset_left inter_subset_left
      have ha := hm.2.2.2.1 (A∩Xᶜ) (B∩Xᶜ) hdisj
      rw [←union_inter_distrib_right] at ha
      rw [ha]
      ring
    · intro A hA
      dsimp [m2]
      have hadd := hm.2.2.2.1 (A∩X) (A∩Xᶜ) (by
        exact disjoint_left.mpr (by intro z hz1 hz2; exact hz2.2 hz1.2))
      rw [inter_union_compl] at hadd
      have hma := hm.2.2.2.2 A hA
      rw [hSplit A hA, hma] at hadd
      linarith
  have hmMid : m = midpoint ℝ m1 m2 := by
    funext A
    rw [midpoint_eq_smul_add]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    dsimp [m1, m2]
    have hadd := hm.2.2.2.1 (A∩X) (A∩Xᶜ) (by
        exact disjoint_left.mpr (by intro z hz1 hz2; exact hz2.2 hz1.2))
    rw [inter_union_compl] at hadd
    rw [hadd]
    norm_num
    ring
  have hne : m1 ≠ m2 := by
    intro he
    have htest := congrArg (fun f : Charge => f X) he
    dsimp [m1, m2] at htest
    simp only [inter_self, inter_compl_self] at htest
    simp [hm.2.1, hhalf] at htest
  have hExtreme := mem_extremePoints (𝕜 := ℝ) (A := extensions) (x := m)
  intro hExt
  have h1mem : m1 ∈ extensions := h1
  have h2mem : m2 ∈ extensions := h2
  have hBetween : m ∈ openSegment ℝ m1 m2 := by
    rw [hmMid]
    exact midpoint_mem_openSegment m1 m2
  have hh : m1 = m := ((hExtreme.mp hExt).2 m1 h1mem m2 h2mem hBetween).1
  have hval := congrArg (fun f : Charge => f X) hh
  dsimp [m1] at hval
  simp only [inter_self, hhalf] at hval
  norm_num at hval
end OMA.S_mo_204409

namespace OMA.S_mo_204409

private theorem extreme_extension_obstructs_half
    (hNonempty : extensions.Nonempty)
    (hPromote : ∀ (m : Charge), m ∈ extensions → ∀ X : Set ℝ,
      X ⊆ Set.Icc (0:ℝ) 1 →
      (∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
        m (X ∩ Set.Icc a b) = (b-a)/2) →
        m X = 1/2 ∧
        (∀ A : Set ℝ, MeasurableSet A → m (A∩X) = refMass A/2)) :
    ∃ m : Charge, IsExtension m ∧ ¬ IsHalfSplitter m := by
  obtain ⟨m, hmExtreme⟩ := extensions_compact.extremePoints_nonempty hNonempty
  have hm : IsExtension m := (extremePoints_subset : extensions.extremePoints ℝ ⊆ extensions) hmExtreme
  refine ⟨m, hm, ?_⟩
  intro hHalf
  obtain ⟨X,hX,hInt⟩ := hHalf
  obtain ⟨hXhalf, hMeasHalf⟩ := hPromote m hm X hX hInt
  exact split_not_extreme m hm X hXhalf hMeasHalf hmExtreme

end OMA.S_mo_204409

namespace OMA.S_mo_204409

private theorem IsExtension.mono {m : Charge} (hm : IsExtension m)
    {A B : Set ℝ} (hAB : A ⊆ B) : m A ≤ m B := by
  have hdisj : Disjoint A (B\A) := by
    exact Set.disjoint_sdiff_right
  have hadd := hm.2.2.2.1 A (B\A) hdisj
  have hunion : A ∪ (B\A) = B := Set.union_diff_cancel hAB
  rw [hunion] at hadd
  nlinarith [hm.1 (B\A)]

private noncomputable def baseMu : Measure ℝ :=
  volume.restrict (Set.Icc (0:ℝ) 1)

private theorem refMass_eq_baseMu (A : Set ℝ) (hA : MeasurableSet A) :
    refMass A = baseMu.real A := by
  rw [measureReal_def]
  change (volume (A∩Set.Icc (0:ℝ) 1)).toReal =
    ((volume.restrict (Set.Icc (0:ℝ) 1)) A).toReal
  rw [Measure.restrict_apply hA]

private theorem baseMu_mass_one : baseMu.real Set.univ = 1 := by
  rw [measureReal_def]
  change ((volume.restrict (Set.Icc (0:ℝ) 1)) univ).toReal = 1
  rw [Measure.restrict_apply_univ]
  simp [Real.volume_Icc]

private theorem clip_interval (a b : ℝ) :
    Set.Icc a b ∩ Set.Icc (0:ℝ) 1 = Set.Icc (max a 0) (min b 1) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc, max_le_iff, le_min_iff]
  tauto

private theorem baseMu_Icc_real (a b : ℝ) :
    baseMu.real (Set.Icc a b) = max 0 (min b 1 - max a 0) := by
  rw [measureReal_def]
  change ((volume.restrict (Set.Icc (0:ℝ) 1)) (Set.Icc a b)).toReal = _
  rw [Measure.restrict_apply measurableSet_Icc, clip_interval]
  rw [Real.volume_Icc]
  by_cases hz : 0 ≤ min b 1 - max a 0
  · rw [ENNReal.toReal_ofReal hz, max_eq_right hz]
  · have hle : min b 1 - max a 0 ≤ 0 := le_of_lt (lt_of_not_ge hz)
    rw [ENNReal.ofReal_of_nonpos hle]
    simp [max_eq_left hle]

end OMA.S_mo_204409

open scoped ENNReal

private abbrev BoundedFun : Type := lp (fun _ : ℝ => ℝ) ∞

private noncomputable def indicatorBounded (A : Set ℝ) : BoundedFun := by
  classical
  refine ⟨fun x => if x∈A then 1 else 0, ?_⟩
  apply memℓp_infty
  refine ⟨1, ?_⟩
  rintro y ⟨x,rfl⟩
  dsimp
  split_ifs <;> norm_num

private theorem indicatorBounded_apply (A : Set ℝ) (x : ℝ) :
    indicatorBounded A x = Set.indicator A (fun _ => (1:ℝ)) x := by
  classical
  simp [indicatorBounded, Set.indicator]

private def measurableBounded : Submodule ℝ BoundedFun where
  carrier := {f | Measurable (fun x => f x)}
  zero_mem' := by
    change Measurable (fun x : ℝ => (0:BoundedFun) x)
    simpa using (measurable_const : Measurable (fun _ : ℝ => (0:ℝ)))
  add_mem' := by
    intro f g hf hg
    change Measurable (fun x : ℝ => (f+g) x)
    convert hf.add hg using 1
    funext x
    rfl
  smul_mem' := by
    intro c f hf
    change Measurable (fun x : ℝ => (c • f) x)
    convert hf.const_smul c using 1
    funext x
    rfl

private noncomputable def muFin : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

private theorem integrableBounded (f : measurableBounded) :
    Integrable (fun x : ℝ => f.1 x) muFin := by
  have hMeas : Measurable (fun x : ℝ => f.1 x) := f.2
  haveI : IsFiniteMeasure muFin := by
    dsimp [muFin]
    infer_instance
  apply Integrable.of_bound hMeas.aestronglyMeasurable ‖f.1‖
  filter_upwards with x
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero f.1 x

private noncomputable instance : IsFiniteMeasure muFin := by
  dsimp [muFin]
  infer_instance

private theorem muFin_mass_one : muFin.real Set.univ = 1 := by
  rw [measureReal_def]
  change ((volume.restrict (Set.Icc (0:ℝ) 1)) Set.univ).toReal = 1
  rw [Measure.restrict_apply_univ]
  simp [Real.volume_Icc]

private noncomputable def measurableIntegral : measurableBounded →ₗ[ℝ] ℝ where
  toFun f := ∫ x : ℝ, f.1 x ∂muFin
  map_add' := by
    intro f g
    have hf := integrableBounded f
    have hg := integrableBounded g
    change (∫ x : ℝ, (f+g).1 x ∂muFin) =
      (∫ x : ℝ, f.1 x ∂muFin) + (∫ x : ℝ, g.1 x ∂muFin)
    convert integral_add hf hg using 1
    congr 1
  map_smul' := by
    intro a f
    change (∫ x : ℝ, (a • f).1 x ∂muFin) =
      a • (∫ x : ℝ, f.1 x ∂muFin)
    change (∫ x : ℝ, a * f.1 x ∂muFin) = a * (∫ x : ℝ, f.1 x ∂muFin)
    exact integral_const_mul a _

private theorem measurableIntegral_le_norm (f : measurableBounded) :
    ‖measurableIntegral f‖ ≤ ‖f‖ := by
  change ‖∫ x : ℝ, f.1 x ∂muFin‖ ≤ ‖f‖
  have h := norm_integral_le_of_norm_le_const (μ := muFin)
      (C := ‖f.1‖)
      (Filter.Eventually.of_forall fun x => lp.norm_apply_le_norm ENNReal.top_ne_zero f.1 x)
  rw [muFin_mass_one, mul_one] at h
  exact h

private noncomputable def measurableIntegralCLM :
    measurableBounded →L[ℝ] ℝ :=
  measurableIntegral.mkContinuous 1 (fun f => by
    simpa only [one_mul] using measurableIntegral_le_norm f)

private theorem indicatorBounded_zero : indicatorBounded ∅ = (0 : BoundedFun) := by
  ext x
  classical
  simp [indicatorBounded]

private theorem indicatorBounded_univ : indicatorBounded Set.univ = (1 : BoundedFun) := by
  ext x
  classical
  simp [indicatorBounded]

private theorem indicatorBounded_union {A B : Set ℝ} (hAB : Disjoint A B) :
    indicatorBounded (A∪B) = indicatorBounded A + indicatorBounded B := by
  ext x
  classical
  simp [indicatorBounded_apply, Set.indicator_union_of_disjoint hAB]

private theorem indicatorBounded_measurable {A : Set ℝ} (hA : MeasurableSet A) :
    indicatorBounded A ∈ measurableBounded := by
  change Measurable (fun x : ℝ => indicatorBounded A x)
  simpa [indicatorBounded_apply] using
    (measurable_const.indicator hA : Measurable (A.indicator (fun _ : ℝ => (1:ℝ))))

private theorem bounded_one_measurable :
    (1 : BoundedFun) ∈ measurableBounded := by
  change Measurable (fun x : ℝ => (1 : BoundedFun) x)
  simpa using (measurable_const : Measurable (fun _ : ℝ => (1:ℝ)))

private theorem integral_bounded_one :
    measurableIntegralCLM ⟨1, bounded_one_measurable⟩ = 1 := by
  change (∫ x : ℝ, (1 : BoundedFun) x ∂muFin) = 1
  have hh : (fun x : ℝ => (1:BoundedFun) x) = (fun _ => (1:ℝ)) := rfl
  rw [hh, integral_const, muFin_mass_one]
  simp

private theorem bounded_integral_opNorm : ‖measurableIntegralCLM‖ ≤ 1 := by
  unfold measurableIntegralCLM
  exact LinearMap.mkContinuous_norm_le (f := measurableIntegral) (C := 1) (by norm_num) (fun f => by
    simpa only [one_mul] using measurableIntegral_le_norm f)

private theorem exists_bounded_extension :
    ∃ F : BoundedFun →L[ℝ] ℝ,
      ‖F‖ ≤ 1 ∧
      (∀ f : measurableBounded, F f.1 = measurableIntegralCLM f) := by
  obtain ⟨F, hExt, hEq⟩ := exists_extension_norm_eq measurableBounded measurableIntegralCLM
  exact ⟨F, hEq.le.trans bounded_integral_opNorm, hExt⟩

private theorem indicatorBounded_sign_norm (A : Set ℝ) :
    ‖(1 : BoundedFun) - (2 : ℝ) • indicatorBounded A‖ ≤ 1 := by
  apply lp.norm_le_of_forall_le (by norm_num)
  intro x
  classical
  change ‖(1:ℝ) - (2:ℝ) * (if x∈A then 1 else 0)‖ ≤ 1
  by_cases hx : x∈A <;> norm_num [hx]

private theorem exists_positive_charge_extension :
    ∃ m : Set ℝ → ℝ,
      (∀ A : Set ℝ, 0 ≤ m A) ∧
      m ∅ = 0 ∧ m Set.univ = 1 ∧
      (∀ A B : Set ℝ, Disjoint A B → m (A∪B) = m A + m B) ∧
      (∀ A : Set ℝ, MeasurableSet A → m A =
        (volume (A ∩ Set.Icc (0:ℝ) 1)).toReal) := by
  obtain ⟨F, hFnorm, hExt⟩ := exists_bounded_extension
  have hF1 : F (1 : BoundedFun) = 1 := by
    calc
      F (1 : BoundedFun) = measurableIntegralCLM ⟨1, bounded_one_measurable⟩ :=
        hExt ⟨1, bounded_one_measurable⟩
      _ = 1 := integral_bounded_one
  have hFpos (A : Set ℝ) : 0 ≤ F (indicatorBounded A) := by
    have hs := indicatorBounded_sign_norm A
    have hFbound := F.le_opNorm ((1:BoundedFun) - (2:ℝ) • indicatorBounded A)
    have hNonneg : 0 ≤ ‖(1:BoundedFun) - (2:ℝ) • indicatorBounded A‖ := norm_nonneg _
    have hNonnegF : 0 ≤ ‖F‖ := norm_nonneg _
    have hsBound : ‖F ((1:BoundedFun) - (2:ℝ) • indicatorBounded A)‖ ≤ 1 := by
      calc
        ‖F ((1:BoundedFun) - (2:ℝ) • indicatorBounded A)‖ ≤
          ‖F‖ * ‖(1:BoundedFun) - (2:ℝ) • indicatorBounded A‖ := hFbound
        _ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hFnorm) hNonneg,
          mul_nonneg hNonnegF (sub_nonneg.mpr hs)]
    have heq : F ((1:BoundedFun) - (2:ℝ) • indicatorBounded A) =
        1 - 2 * F (indicatorBounded A) := by
      rw [F.map_sub, F.map_smul, hF1]
      simp [smul_eq_mul]
    rw [heq, Real.norm_eq_abs] at hsBound
    have hh := (abs_le.mp hsBound).2
    linarith
  refine ⟨fun A => F (indicatorBounded A), hFpos, ?_, ?_, ?_, ?_⟩
  · change F (indicatorBounded ∅) = 0
    rw [indicatorBounded_zero, map_zero]
  · change F (indicatorBounded Set.univ) = 1
    rw [indicatorBounded_univ, hF1]
  · intro A B hAB
    change F (indicatorBounded (A∪B)) = F (indicatorBounded A) + F (indicatorBounded B)
    rw [indicatorBounded_union hAB, map_add]
  · intro A hA
    have hMeas := indicatorBounded_measurable hA
    have hF := hExt ⟨indicatorBounded A,hMeas⟩
    have hIntegral : measurableIntegralCLM ⟨indicatorBounded A,hMeas⟩ =
        muFin.real A := by
      change (∫ x : ℝ, indicatorBounded A x ∂muFin) = muFin.real A
      have hi : (fun x : ℝ => indicatorBounded A x) =
          A.indicator (fun _ => (1:ℝ)) := by
        funext x
        exact indicatorBounded_apply A x
      rw [hi, integral_indicator_const 1 hA]
      simp
    have hMeasure : muFin.real A = (volume (A∩Set.Icc (0:ℝ) 1)).toReal := by
      rw [measureReal_def]
      change ((volume.restrict (Set.Icc (0:ℝ) 1)) A).toReal = _
      rw [Measure.restrict_apply hA]
    exact hF.trans (hIntegral.trans hMeasure)

namespace OMA.S_mo_204409

private theorem extensions_nonempty : extensions.Nonempty := by
  obtain ⟨m, hm⟩ := exists_positive_charge_extension
  exact ⟨m, hm⟩

end OMA.S_mo_204409

namespace OMA.S_mo_204409

private noncomputable def splitVectorMeasure (m : Charge) (hm : IsExtension m)
    (X : Set ℝ) : VectorMeasure ℝ ℝ := by
  classical
  haveI : IsFiniteMeasure baseMu := by
    dsimp [baseMu]
    infer_instance
  let v : Set ℝ → ℝ := fun A => if hA : MeasurableSet A then m (A∩X) else 0
  have hdom : ∀ A : Set ℝ, ‖v A‖ₑ ≤ baseMu A := by
    intro A
    by_cases hA : MeasurableSet A
    · simp only [v, dif_pos hA]
      rw [Real.enorm_eq_ofReal (hm.1 _)]
      apply (ENNReal.ofReal_le_iff_le_toReal (measure_lt_top _ _).ne).2
      have hmono := IsExtension.mono hm (inter_subset_left : A∩X ⊆ A)
      rw [hm.2.2.2.2 A hA, refMass_eq_baseMu A hA] at hmono
      exact hmono
    · simp [v, hA]
  have hadd : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      Disjoint A B → v (A∪B) = v A + v B := by
    intro A B hA hB hd
    simp only [v, dif_pos hA, dif_pos hB, dif_pos (hA.union hB)]
    have hd' : Disjoint (A∩X) (B∩X) := hd.mono inter_subset_left inter_subset_left
    have hh := hm.2.2.2.1 (A∩X) (B∩X) hd'
    rw [←union_inter_distrib_right] at hh
    exact hh
  exact VectorMeasure.of_additive_of_le_measure v hdom hadd (by intro A hA; simp [v,hA])

private theorem splitVectorMeasure_apply (m : Charge) (hm : IsExtension m)
    (X A : Set ℝ) (hA : MeasurableSet A) :
    splitVectorMeasure m hm X A = m (A∩X) := by
  classical
  change (if h : MeasurableSet A then m (A∩X) else 0) = m (A∩X)
  simp [hA]

end OMA.S_mo_204409

namespace OMA.S_mo_204409

private theorem split_all_closed_intervals (m : Charge) (hm : IsExtension m)
    (X : Set ℝ) (hX : X ⊆ Set.Icc (0:ℝ) 1)
    (hInt : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      m (X∩Set.Icc a b)=(b-a)/2) :
    ∀ a b : ℝ, a ≤ b →
      m (Set.Icc a b ∩ X) = baseMu.real (Set.Icc a b)/2 := by
  intro a b hab
  let l := max a 0
  let r := min b 1
  have hl0 : 0 ≤ l := le_max_right _ _
  have hr1 : r ≤ 1 := min_le_right _ _
  have hSet : Set.Icc a b ∩ X = X ∩ Set.Icc l r := by
    calc
      Set.Icc a b ∩ X = (Set.Icc a b ∩ Set.Icc (0:ℝ) 1) ∩ X := by
        ext x
        simp only [Set.mem_inter_iff]
        constructor
        · rintro ⟨ha,hx⟩
          exact ⟨⟨ha,hX hx⟩,hx⟩
        · rintro ⟨⟨ha,_⟩,hx⟩
          exact ⟨ha,hx⟩
      _ = Set.Icc l r ∩ X := by rw [clip_interval]
      _ = X ∩ Set.Icc l r := inter_comm _ _
  rw [hSet, baseMu_Icc_real]
  by_cases hlr : l ≤ r
  · rw [max_eq_right (sub_nonneg.mpr hlr)]
    exact hInt l r hl0 hlr hr1
  · have he : Set.Icc l r = ∅ := Set.Icc_eq_empty_of_lt (lt_of_not_ge hlr)
    rw [he, Set.inter_empty, hm.2.1]
    have hneg : r-l ≤ 0 := le_of_lt (sub_neg.mpr (lt_of_not_ge hlr))
    rw [max_eq_left hneg]
    ring

end OMA.S_mo_204409

namespace OMA.S_mo_204409

private theorem half_intervals_implies_half_measurable
    (m : Charge) (hm : IsExtension m) (X : Set ℝ)
    (hX : X ⊆ Set.Icc (0:ℝ) 1)
    (hInt : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      m (X∩Set.Icc a b)=(b-a)/2) :
    m X = 1/2 ∧
      ∀ A : Set ℝ, MeasurableSet A → m (A∩X)=refMass A/2 := by
  haveI : IsFiniteMeasure baseMu := by dsimp [baseMu]; infer_instance
  have hXhalf : m X = 1/2 := by
    have hh := hInt 0 1 (by norm_num) (by norm_num) (by norm_num)
    have he : X ∩ Set.Icc (0:ℝ) 1 = X := inter_eq_self_of_subset_left hX
    rw [he] at hh
    norm_num at hh ⊢
    exact hh
  let v1 : VectorMeasure ℝ ℝ := splitVectorMeasure m hm X
  let v2 : VectorMeasure ℝ ℝ := (1/2:ℝ) • baseMu.toSignedMeasure
  have hIntEq : ∀ s ∈ ({S : Set ℝ | ∃ (a b : ℝ), a ≤ b ∧ Set.Icc a b = S}),
      v1 s = v2 s := by
    intro s hs
    obtain ⟨a,b,hab,rfl⟩ := hs
    have ha := split_all_closed_intervals m hm X hX hInt a b hab
    change (splitVectorMeasure m hm X) (Set.Icc a b) =
      ((1/2:ℝ) • baseMu.toSignedMeasure) (Set.Icc a b)
    rw [splitVectorMeasure_apply m hm X (Set.Icc a b) measurableSet_Icc,
      VectorMeasure.smul_apply,
      Measure.toSignedMeasure_apply_measurable measurableSet_Icc]
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using ha
  have hFullEq : v1 Set.univ = v2 Set.univ := by
    change (splitVectorMeasure m hm X) Set.univ =
      ((1/2:ℝ) • baseMu.toSignedMeasure) Set.univ
    rw [splitVectorMeasure_apply m hm X Set.univ MeasurableSet.univ,
      VectorMeasure.smul_apply,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      baseMu_mass_one]
    simpa using hXhalf
  have hEq : v1 = v2 := by
    apply VectorMeasure.ext_of_generateFrom
      ({S : Set ℝ | ∃ (a b : ℝ), a ≤ b ∧ Set.Icc a b = S}) hIntEq
    · exact BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Icc ℝ)
    · exact isPiSystem_Icc (id : ℝ → ℝ) id
    · exact hFullEq
  refine ⟨hXhalf, ?_⟩
  intro A hA
  have hAeq := congrArg (fun v : VectorMeasure ℝ ℝ => v A) hEq
  change (splitVectorMeasure m hm X) A =
    ((1/2:ℝ) • baseMu.toSignedMeasure) A at hAeq
  rw [splitVectorMeasure_apply m hm X A hA,
    VectorMeasure.smul_apply,
    Measure.toSignedMeasure_apply_measurable hA] at hAeq
  rw [refMass_eq_baseMu A hA]
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hAeq

end OMA.S_mo_204409

namespace OMA.S_mo_204409

private theorem scratch_solution : ∃ m : Charge, IsExtension m ∧ ¬ IsHalfSplitter m := by
  exact extreme_extension_obstructs_half extensions_nonempty
    (fun m hm X hX hInt => half_intervals_implies_half_measurable m hm X hX hInt)

end OMA.S_mo_204409

open OMA.S_mo_204409

theorem OMA.solution : type_of% @OMA.S_mo_204409.main := by
  exact OMA.S_mo_204409.scratch_solution
