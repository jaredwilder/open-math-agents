import OMAStatements.S_mo_253840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253840.main := by
  intro k alpha y ha hy
  let s : ℝ := ∑ i : Fin k, y i
  have hsum : (k : ℝ) ≤ s := by
    change (k : ℝ) ≤ ∑ i : Fin k, y i
    calc
      (k : ℝ) = ∑ i : Fin k, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin k, y i := Finset.sum_le_sum (fun i _ => hy i)
  have hspos : 0 < 1 + s := by
    have hk : (0 : ℝ) ≤ k := by positivity
    linarith
  have hkpos : 0 < 1 + (k : ℝ) := by positivity
  have hrecpos : 0 ≤ 1 / (1 + s) := by positivity
  have hrec : 1 / (1 + s) ≤ 1 / (1 + (k : ℝ)) :=
    one_div_le_one_div_of_le hkpos (by linarith)
  have hrpow : (1 / (1 + s)) ^ (alpha / 2) ≤
      (1 / (1 + (k : ℝ))) ^ (alpha / 2) :=
    Real.rpow_le_rpow hrecpos hrec (by linarith)
  have hpowpos : 0 ≤ (1 / (1 + s)) ^ (alpha / 2) :=
    Real.rpow_nonneg hrecpos _
  have hden : (1 + (1 / (1 + s)) ^ (alpha / 2)) ^ (k + 1) ≤
      (1 + (1 / (1 + (k : ℝ))) ^ (alpha / 2)) ^ (k + 1) := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hdenpos : 0 < (1 + (1 / (1 + s)) ^ (alpha / 2)) ^ (k + 1) :=
    pow_pos (by linarith) _
  have hdenge : 1 ≤ (1 + (1 / (1 + s)) ^ (alpha / 2)) ^ (k + 1) :=
    one_le_pow₀ (by linarith)
  constructor
  · simpa [OMA.S_mo_253840.f, OMA.S_mo_253840.lower, s] using
      (one_div_le_one_div_of_le hdenpos hden)
  · simpa [OMA.S_mo_253840.f, s] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hdenge)
