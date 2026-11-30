import OMAStatements.S_mo_157451
import Mathlib

open MeasureTheory Set Filter Topology
open OMA.S_mo_157451

namespace EntropyHeat

private theorem log_bounds {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) :
    0 ≤ Real.log (r+d) - Real.log d ∧
    Real.log (r+d) - Real.log d ≤ r/d := by
  have hrd : 0 < r+d := by linarith
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hd (by linarith))
  · rw [← Real.log_div hrd.ne' hd.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hrd hd)
    have he : (r+d)/d - 1 = r/d := by field_simp; ring
    exact h.trans_eq he

private theorem bounded_integrable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] (f : X → ℝ) (hf : Measurable f) (M : ℝ)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ M) : Integrable f ν := by
  apply (integrable_const M).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2

end EntropyHeat

open EntropyHeat in

theorem OMA.solution : type_of% @OMA.S_mo_157451.main := by
  intro X _ μ σ _ _ u q hf hinit hex
  obtain ⟨hn,hq,hm,hflow⟩ := hf
  obtain ⟨a,ha,S,hS,hvol,hinit⟩ := hinit
  obtain ⟨C,c,hC,hc,hex⟩ := hex
  let K : ℝ := σ.real univ * C / (2*c)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let L : ℝ := (K+2)/μ.real S
  have hL : 0 < L := by dsimp [L]; positivity
  let d : ℝ := a / Real.exp L
  have hd : 0 < d := by dsimp [d]; positivity
  let F : ℝ → ℝ := fun r => Real.log (r+d) - Real.log d
  let G : ℝ → ℝ := fun r => (r+d)⁻¹
  let H : ℝ → ℝ := fun r => -((r+d)^2)⁻¹
  have htest : ∀ r ≥ 0, HasDerivAt F (G r) r ∧ HasDerivAt G (H r) r := by
    intro r hr
    have hp : r+d ≠ 0 := by linarith
    have h := (hasDerivAt_id r).add_const d
    constructor
    · have hh := (h.log hp).sub_const (Real.log d)
      simpa [F,G,one_div] using hh
    · have hden : HasDerivAt (fun x : ℝ => x+d) 1 r := h
      have hnum : HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 r := hasDerivAt_const r 1
      have hh := hnum.div hden hp
      have hfun : ((fun _ : ℝ => (1:ℝ)) / (fun x => x+d)) = G := by
        funext x
        change (1:ℝ)/(x+d) = (x+d)⁻¹
        rw [one_div]
      rw [hfun] at hh
      simpa only [H,zero_mul,one_mul,zero_sub,neg_div,one_div] using hh
  obtain ⟨hcont,hder⟩ := hflow F G H htest
  let M : ℝ → ℝ := fun t => ∫ x, F (u t x) ∂μ
  have hFmeas (t : ℝ) (ht : 0 ≤ t) : Measurable (fun x => F (u t x)) := by
    exact ((Real.measurable_log.comp (measurable_id.add measurable_const)).sub measurable_const).comp (hm t ht)
  have hFint (t : ℝ) (ht : 0 ≤ t) : Integrable (fun x => F (u t x)) μ := by
    apply bounded_integrable _ (hFmeas t ht) (C*Real.exp (-c*t)/d)
    intro x
    exact ⟨(log_bounds hd (hn t ht x)).1,
      (log_bounds hd (hn t ht x)).2.trans (div_le_div_of_nonneg_right (hex t ht x) hd.le)⟩
  have hMupper (t : ℝ) (ht : 0 ≤ t) :
      M t ≤ μ.real univ * (C*Real.exp (-c*t)/d) := by
    have he := integral_mono (hFint t ht) (integrable_const (C*Real.exp (-c*t)/d))
      (fun x => (log_bounds hd (hn t ht x)).2.trans (div_le_div_of_nonneg_right (hex t ht x) hd.le))
    simpa [M,integral_const,smul_eq_mul] using he
  have hM0 : K+2 ≤ M 0 := by
    have hbound (x : X) : S.indicator (fun _ => L) x ≤ F (u 0 x) := by
      classical
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        have hrd : 0 < u 0 x + d := by linarith [hn 0 le_rfl x]
        change L ≤ Real.log (u 0 x+d) - Real.log d
        rw [← Real.log_div hrd.ne' hd.ne', ← Real.log_exp L]
        apply Real.log_le_log (Real.exp_pos _)
        apply (le_div_iff₀ hd).mpr
        have he : Real.exp L * d = a := by dsimp [d]; field_simp
        linarith [hinit x hx]
      · rw [indicator_of_notMem hx]
        exact (log_bounds hd (hn 0 le_rfl x)).1
    have hi := integral_mono ((integrable_const L).indicator hS) (hFint 0 le_rfl) hbound
    rw [integral_indicator_const L hS,smul_eq_mul] at hi
    have he : μ.real S * L = K+2 := by dsimp [L]; field_simp
    simpa [he,M] using hi
  have hderlower (t : ℝ) (ht : 0 < t) :
      -(σ.real univ*C/2)*Real.exp (-c*t) ≤ deriv M t := by
    have hbulk : (∫ x, H (u t x)*q t x ∂μ) ≤ 0 := by
      apply integral_nonpos
      intro x
      dsimp [H]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _))) (hq t ht.le x)
    have hboundary (x : X) :
        0 ≤ G (u t x)*(u t x)^2 ∧ G (u t x)*(u t x)^2 ≤ C*Real.exp (-c*t) := by
      have hr := hn t ht.le x
      have hp : 0 < u t x+d := by linarith
      dsimp [G]
      refine ⟨by positivity, ?_⟩
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ hp).mpr
      have he := hex t ht.le x
      nlinarith [mul_nonneg hr (sub_nonneg.mpr he), mul_nonneg hd.le (mul_nonneg hC.le (Real.exp_pos (-c*t)).le)]
    have hbm : Measurable (fun x => G (u t x)*(u t x)^2) := by
      exact (((hm t ht.le).add measurable_const).inv).mul ((hm t ht.le).pow_const 2)
    have hbi : Integrable (fun x => G (u t x)*(u t x)^2) σ :=
      bounded_integrable _ hbm _ hboundary
    have hb := integral_mono hbi (integrable_const (C*Real.exp (-c*t))) (fun x => (hboundary x).2)
    rw [integral_const,smul_eq_mul] at hb
    rw [(hder t ht).deriv]
    nlinarith
  let P : ℝ → ℝ := fun t => M t + K*(1-Real.exp (-c*t))
  have hPder (t : ℝ) (ht : 0 < t) :
      HasDerivAt P (deriv M t + K*(c*Real.exp (-c*t))) t := by
    have he : HasDerivAt (fun t : ℝ => Real.exp (-c*t)) ((-c)*Real.exp (-c*t)) t := by
      have he0 : HasDerivAt (fun s : ℝ => -c*s) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      simpa only [mul_comm] using he0.exp
    have hh := (hder t ht).deriv
    have hM : HasDerivAt M (deriv M t) t := by
      rw [hh]; exact hder t ht
    convert hM.add (((hasDerivAt_const t (1:ℝ)).sub he).const_mul K) using 1 <;> (first | rfl | ring)
  have hmono : MonotoneOn P (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hcont.add (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
    · rw [interior_Ici]
      intro t ht
      exact (hPder t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hPder t ht).deriv]
      have hKc : K*c = σ.real univ*C/2 := by dsimp [K]; field_simp
      rw [← mul_assoc,hKc]
      linarith [hderlower t ht]
  have hMlower (t : ℝ) (ht : 0 ≤ t) : 2 ≤ M t := by
    have hh := hmono (show (0:ℝ) ∈ Ici 0 by simp) ht ht
    change M 0 + K*(1-Real.exp (-c*0)) ≤ M t + K*(1-Real.exp (-c*t)) at hh
    simp at hh
    have hpos : 0 ≤ K * Real.exp (-(c*t)) := mul_nonneg hK (Real.exp_pos _).le
    nlinarith only [hh,hM0,hpos]
  let B : ℝ := μ.real univ*C/d
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let t : ℝ := (B+1)/c
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hct : c*t = B+1 := by dsimp [t]; field_simp
  have hexp : B < Real.exp (c*t) := by linarith [Real.add_one_le_exp (c*t)]
  have hlt : B * Real.exp (-c*t) < 1 := by
    rw [show -c*t = -(c*t) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hexp
  have hu := hMupper t ht
  have he : μ.real univ * (C*Real.exp (-c*t)/d) = B*Real.exp (-c*t) := by dsimp [B]; ring
  rw [he] at hu
  linarith [hMlower t ht]
