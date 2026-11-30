import OMAStatements.S_mo_180011
import Mathlib
open Matrix
abbrev SL3 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
abbrev PSL3 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3)

private def SA : SL3 := ⟨!![0, 1; 2, 0], by decide⟩
private def SB : SL3 := ⟨!![1, 1; 0, 1], by decide⟩
private def a : PSL3 := QuotientGroup.mk SA
private def b : PSL3 := QuotientGroup.mk SB
private theorem SA2center : SA ^ 2 ∈ Subgroup.center SL3 := by decide
private theorem SAnotcenter : SA ∉ Subgroup.center SL3 := by decide
private theorem SB3 : SB ^ 3 = 1 := by decide
private theorem SBnotcenter : SB ∉ Subgroup.center SL3 := by decide

private theorem asq_one : a ^ 2 = 1 := by
  change ((QuotientGroup.mk SA : PSL3) ^ 2) = 1
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).mpr SA2center

private theorem anone : a ≠ 1 := by
  intro heq
  exact SAnotcenter ((QuotientGroup.eq_one_iff SA).mp heq)

private theorem bcu_one : b ^ 3 = 1 := by
  change ((QuotientGroup.mk SB : PSL3) ^ 3) = 1
  rw [← QuotientGroup.mk_pow, SB3]
  rfl

private theorem bnone : b ≠ 1 := by
  intro heq
  exact SBnotcenter ((QuotientGroup.eq_one_iff SB).mp heq)

private theorem aorder : orderOf a = 2 := orderOf_eq_prime asq_one anone
private theorem border : orderOf b = 3 := orderOf_eq_prime bcu_one bnone
private theorem commuteA_C : a * (b * a * b⁻¹) = (b * a * b⁻¹) * a := by
  simp only [a, b, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
  apply QuotientGroup.eq.mpr
  decide
private theorem commuteA_D : a * (b⁻¹ * a * b) = (b⁻¹ * a * b) * a := by
  simp only [a, b, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
  apply QuotientGroup.eq.mpr
  decide
private theorem noncommuteAB : a * b ≠ b * a := by
  intro h
  simp only [a,b, ← QuotientGroup.mk_mul] at h
  have hc : (SA * SB)⁻¹ * (SB * SA) ∈ Subgroup.center SL3 := QuotientGroup.eq.mp h
  exact (show (SA * SB)⁻¹ * (SB * SA) ∉ Subgroup.center SL3 by decide) hc
private theorem Hproper : Subgroup.closure ({a, b*a*b⁻¹, b⁻¹*a*b} : Set PSL3) ≠ ⊤ := by
  intro htop
  have hle : Subgroup.closure ({a, b*a*b⁻¹, b⁻¹*a*b} : Set PSL3) ≤ Subgroup.centralizer ({a} : Set PSL3) := by
    apply (Subgroup.closure_le _).2
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    apply (Subgroup.mem_centralizer_iff).2
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    rcases hx with rfl | rfl | rfl
    · rw [hy]
    · rw [hy]; exact commuteA_C
    · rw [hy]; exact commuteA_D
  have hb : b ∈ Subgroup.centralizer ({a}: Set PSL3) := by
    apply hle
    simp [htop]
  have hbcomm : a*b=b*a := ((Subgroup.mem_centralizer_iff).1 hb) a (by simp)
  exact noncommuteAB hbcomm
private theorem trU1 : Matrix.SpecialLinearGroup.transvection (show (0:Fin 2) ≠ 1 by decide) (1:ZMod 3) = SB := by decide
private theorem trU2 : Matrix.SpecialLinearGroup.transvection (show (0:Fin 2) ≠ 1 by decide) (2:ZMod 3) = SB * SB := by decide
private theorem trL1 : Matrix.SpecialLinearGroup.transvection (show (1:Fin 2) ≠ 0 by decide) (1:ZMod 3) = SA * (SB * SB) * SA⁻¹ := by decide
private theorem trL2 : Matrix.SpecialLinearGroup.transvection (show (1:Fin 2) ≠ 0 by decide) (2:ZMod 3) = SA * SB * SA⁻¹ := by decide
private theorem Ktop : Subgroup.closure ({a,b} : Set PSL3) = ⊤ := by
  let K : Subgroup PSL3 := Subgroup.closure ({a,b} : Set PSL3)
  have ha : a ∈ K := Subgroup.subset_closure (by simp [K])
  have hb : b ∈ K := Subgroup.subset_closure (by simp [K])
  have htrans : ∀ (i j : Fin 2) (hij : i ≠ j) (c : ZMod 3),
      (QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection hij c) : PSL3) ∈ K := by
    intro i j hij c
    fin_cases i
    · fin_cases j
      · exact False.elim (hij rfl)
      · fin_cases c
        · change (QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection (show (0:Fin 2) ≠ 1 by decide) (0:ZMod 3)) : PSL3) ∈ K
          have heq : Matrix.SpecialLinearGroup.transvection (show (0:Fin 2) ≠ 1 by decide) (0:ZMod 3) = (1 : SL3) := by decide
          rw [heq]
          exact K.one_mem
        · change (QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection (show (0:Fin 2) ≠ 1 by decide) (1:ZMod 3)) : PSL3) ∈ K
          rw [trU1]
          exact hb
        · change (QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection (show (0:Fin 2) ≠ 1 by decide) (2:ZMod 3)) : PSL3) ∈ K
          rw [trU2, QuotientGroup.mk_mul]
          exact K.mul_mem hb hb
    · fin_cases j
      · fin_cases c
        · change (QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection (show (1:Fin 2) ≠ 0 by decide) (0:ZMod 3)) : PSL3) ∈ K
          have heq : Matrix.SpecialLinearGroup.transvection (show (1:Fin 2) ≠ 0 by decide) (0:ZMod 3) = (1 : SL3) := by decide
          rw [heq]
          exact K.one_mem
        · change (QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection (show (1:Fin 2) ≠ 0 by decide) (1:ZMod 3)) : PSL3) ∈ K
          rw [trL1, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          exact K.mul_mem (K.mul_mem ha (K.mul_mem hb hb)) (K.inv_mem ha)
        · change (QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection (show (1:Fin 2) ≠ 0 by decide) (2:ZMod 3)) : PSL3) ∈ K
          rw [trL2, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          exact K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)
      · exact False.elim (hij rfl)
  have hAll : ∀ g : SL3, (QuotientGroup.mk g : PSL3) ∈ K := by
    intro g
    apply Matrix.SL2.transvection_induction (P := fun g : SL3 => (QuotientGroup.mk g : PSL3) ∈ K) htrans
    · intro x y hx hy
      rw [QuotientGroup.mk_mul]
      exact K.mul_mem hx hy
  rw [Subgroup.eq_top_iff']
  intro q
  induction q using Quotient.inductionOn with
  | h x => exact hAll x

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180011.main) := by
  intro h
  exact Hproper ((h (ZMod 3) a b aorder border).mpr Ktop)
