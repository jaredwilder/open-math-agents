import OMAStatements.S_mo_331354
import Mathlib

open MvPolynomial OMA.S_mo_331354

theorem OMA.solution : type_of% @OMA.S_mo_331354.main := by
  constructor
  · intro h n A B C F hEq hInf ε hε
    apply (h ε hε).subset
    intro u hu
    exact hu.1
  · intro hV ε hε
    let A : MvPolynomial (Fin 2) ℤ := X 0
    let B : MvPolynomial (Fin 2) ℤ := X 1
    let C : MvPolynomial (Fin 2) ℤ := A + B
    let F : MvPolynomial (Fin 2) ℤ := 0
    have hPoly : A + B = C + F := by simp [C, F]
    have hInf : {x : Fin 2 → ℤ | eval x F = 0}.Infinite := by
      convert (Set.infinite_univ : (Set.univ : Set (Fin 2 → ℤ)).Infinite) using 1
      ext x
      simp [F]
    have hFin := hV 2 A B C F hPoly hInf ε hε
    apply hFin.subset
    intro u hu
    have hc : u 0 + u 1 = u 2 := hu.2.2.1
    refine ⟨hu, ?_⟩
    refine ⟨![ (u 0 : ℤ), (u 1 : ℤ) ], 1, by decide, ?_, ?_, ?_, ?_⟩
    · simp [F]
    · simp [A]
    · simp [B]
    · simp [C, A, B, ← Nat.cast_add, hc]
