import OMAStatements.S_mo_57645
import Mathlib

open MeasureTheory
open scoped MeasureTheory
open OMA.S_mo_57645

universe u v w z
namespace OMA.P_mo_57645

variable {Θ X Y : Type*} [Inhabited Θ] [MeasurableSpace X]

theorem ancillary_constant [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Θ → Measure X) (hprob : ∀ θ, IsProbabilityMeasure (P θ))
    (hc : CompleteFamily P) (T : X → Y) (hT : Measurable T)
    (hanc : ∀ θ η, Measure.map T (P θ) = Measure.map T (P η)) :
    ∃ c : Y, ∀ θ, T =ᵐ[P θ] (fun _ => c) := by
  letI : IsProbabilityMeasure (P default) := hprob default
  let μ : Measure Y := Measure.map T (P default)
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hT.aemeasurable
  have hz : IsZeroOneMeasure μ := by
    constructor
    intro s hs
    let A : Set X := T ⁻¹' s
    have hA : MeasurableSet A := hs.preimage hT
    let f : X → ℝ := A.indicator 1
    have hfint : ∀ θ, Integrable f (P θ) := by
      intro θ
      letI : IsProbabilityMeasure (P θ) := hprob θ
      exact (integrable_const (1 : ℝ)).indicator hA
    have hfi : ∀ θ, ∫ x, f x ∂ P θ = (μ s).toReal := by
      intro θ
      change ∫ x, A.indicator 1 x ∂ P θ = (μ s).toReal
      rw [integral_indicator_one hA]
      change ((P θ) A).toReal = (μ s).toReal
      have hmap : (P θ) A = (Measure.map T (P θ)) s :=
        (Measure.map_apply hT hs).symm
      rw [hmap, hanc θ default]
    have hconst : f =ᵐ[P default] (fun _ => (μ s).toReal) := hc f _ hfint hfi default
    obtain ⟨x, hx⟩ := hconst.exists
    have hzeroone : (μ s).toReal = 0 ∨ (μ s).toReal = 1 := by
      by_cases hxs : x ∈ A
      · right
        simpa [f, hxs] using hx.symm
      · left
        simpa [f, hxs] using hx.symm
    rcases hzeroone with h0 | h1
    · rcases (ENNReal.toReal_eq_zero_iff (μ s)).mp h0 with h0 | htop
      · exact Or.inl h0
      · exact (measure_ne_top μ s htop).elim
    · exact Or.inr ((ENNReal.toReal_eq_one_iff (μ s)).mp h1)
  letI : IsZeroOneMeasure μ := hz
  obtain ⟨c, hcμ⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := μ)
  refine ⟨c, ?_⟩
  intro θ
  letI : IsProbabilityMeasure (P θ) := hprob θ
  have hpre : MeasurableSet {x : X | T x = c} :=
    (MeasurableSet.singleton c).preimage hT
  apply (mem_ae_iff_prob_eq_one hpre).2
  have hs : (Measure.map T (P θ)) {c} = 1 := by
    rw [hanc θ default, ← show μ = Measure.map T (P default) from rfl, hcμ]
    simp
  calc
    (P θ) {x : X | T x = c} = (Measure.map T (P θ)) {c} := by
      symm
      simpa only [Set.preimage, Set.mem_singleton_iff] using
        (Measure.map_apply hT (MeasurableSet.singleton c))
    _ = 1 := hs


theorem certified_main {G : Type u} {X : Type v} {Y : Type w}
    [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (hact : ∀ g : G, Measurable (fun x : X => g • x))
    (I : X → Y) (hImeas : Measurable I)
    (hImax : MaximalInvariant (G := G) I)
    (hcomp : CompleteFamily (ShiftFamily (G := G) P)) :
    (∀ g h : G, Measure.map I (ShiftFamily P g) = Measure.map I (ShiftFamily P h)) ∧
    (∀ {Z : Type z} [MeasurableSpace Z] [StandardBorelSpace Z] (S : X → Z),
      Measurable S →
      (∀ g h : G, Measure.map S (ShiftFamily P g) = Measure.map S (ShiftFamily P h)) →
      ∃ F : Y → Z, Measurable F ∧ ∀ g : G, S =ᵐ[ShiftFamily P g] (F ∘ I)) := by
  have hprob (g : G) : IsProbabilityMeasure (ShiftFamily P g) :=
    Measure.isProbabilityMeasure_map (hact g).aemeasurable
  letI : Inhabited G := ⟨1⟩
  constructor
  · intro g h
    calc
      Measure.map I (ShiftFamily P g) = Measure.map I P := by
        rw [ShiftFamily, Measure.map_map hImeas (hact g)]
        congr 1
        funext x
        exact hImax.1 g x
      _ = Measure.map I (ShiftFamily P h) := by
        rw [ShiftFamily, Measure.map_map hImeas (hact h)]
        congr 1
        funext x
        exact (hImax.1 h x).symm
  · intro Z _ _ S hSmeas hSanc
    obtain ⟨c, hc⟩ := ancillary_constant (ShiftFamily P) hprob hcomp S hSmeas hSanc
    refine ⟨fun _ => c, measurable_const, ?_⟩
    intro g
    simpa only [Function.comp_def] using hc g


end OMA.P_mo_57645

theorem OMA.solution : type_of% @OMA.S_mo_57645.main := by
  exact OMA.P_mo_57645.certified_main
