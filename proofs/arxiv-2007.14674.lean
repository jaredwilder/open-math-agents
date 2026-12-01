import OMAStatements.S_arxiv_2007_14674

-- Symmetric factorization of quadratic pencils in a rational algebra.
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_14674.main := by
  intro A _ _ B C S t hS ht
  dsimp
  have hb : t * B = B * t := (ht B).eq
  have hs : t * S = S * t := (ht S).eq
  have half (X : A) : (1 / 2 : ℚ) • ((2 : A) * X) = X := by
    calc
      _ = (1 / 2 : ℚ) • ((2 : ℚ) • X) := by
        congr 1
        simp [Algebra.smul_def, map_ofNat]
      _ = X := by rw [← smul_assoc]; norm_num
  constructor
  · have h : (t - (B+S)) * (t - (B-S)) + (t - (B-S)) * (t - (B+S)) =
        (2 : A) * (t*t - 2*t*B - C) := by
      noncomm_ring [hb, hs, hS]
    rw [h, half]
  · intro hbs
    have hcb : B * S = S * B := hbs.eq
    constructor <;> noncomm_ring [hb, hs, hS, hcb]


