import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4
-- Credit: @jaredwilder
-- H1 := ∀ (G : MvPolynomial (Fin 2) ℝ) (S : Finset ℝ²) (a b : ℝ²),     a ≠ b → (∃ p : ℝ², p ∈ line[ℝ, a, b] ∧ eval (fun i => p i) G ≠ 0) →     (S.filter (fun p => p ∈ line[ℝ, a, b] ∧ eval (fun i => p i) G = 0)).card ≤ G.totalDegree

open MvPolynomial Polynomial Finset
open scoped Classical
private theorem eval₂_degree41 {σ : Type*} (G : MvPolynomial σ ℝ)
    (ψ : σ → Polynomial ℝ) (hψ : ∀ i, (ψ i).natDegree ≤ 1) :
    (MvPolynomial.eval₂ Polynomial.C ψ G).natDegree ≤ G.totalDegree := by
  classical
  have hsum : (MvPolynomial.eval₂ Polynomial.C ψ G) =
      ∑ s ∈ G.support, MvPolynomial.eval₂ Polynomial.C ψ
        (MvPolynomial.monomial s (MvPolynomial.coeff s G)) := by
    calc
      _ = MvPolynomial.eval₂ Polynomial.C ψ
          (∑ s ∈ G.support, MvPolynomial.monomial s (MvPolynomial.coeff s G)) := by
            rw [MvPolynomial.support_sum_monomial_coeff]
      _ = _ := by
        change (MvPolynomial.eval₂Hom Polynomial.C ψ)
          (∑ s ∈ G.support, MvPolynomial.monomial s (MvPolynomial.coeff s G)) = _
        rw [map_sum]
        rfl
  rw [hsum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.eval₂_monomial]
  calc
    (Polynomial.C (MvPolynomial.coeff s G) * s.prod (fun i e => ψ i ^ e)).natDegree
        ≤ (Polynomial.C (MvPolynomial.coeff s G)).natDegree +
            (s.prod (fun i e => ψ i ^ e)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ i ∈ s.support, (ψ i ^ (s i)).natDegree := by
      simp only [Polynomial.natDegree_C,zero_add,Finsupp.prod]
      exact Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ s.support, s i := by
      simp only [zero_add]
      apply Finset.sum_le_sum
      intro i hi
      calc
        (ψ i ^ (s i)).natDegree ≤ (s i) * (ψ i).natDegree := Polynomial.natDegree_pow_le
        _ ≤ (s i) * 1 := Nat.mul_le_mul_left _ (hψ i)
        _ = s i := by simp
    _ = s.sum (fun i e => e) := by rfl
    _ ≤ G.totalDegree := MvPolynomial.le_totalDegree hs


open MvPolynomial Polynomial Finset
private noncomputable def poly41 (G : MvPolynomial (Fin 2) ℝ) (a b : EuclideanSpace ℝ (Fin 2)) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C ((b -ᵥ a) i) * Polynomial.X) G
private theorem eval_poly41 (G : MvPolynomial (Fin 2) ℝ) (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (poly41 G a b).eval t = MvPolynomial.eval (fun i => (t • (b -ᵥ a) +ᵥ a) i) G := by
  simp only [poly41, MvPolynomial.polynomial_eval_eval₂]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hhom : ((Polynomial.evalRingHom t).comp Polynomial.C) = (RingHom.id ℝ) := by
    ext x
    simp
  rw [hhom]
  change MvPolynomial.eval₂ (RingHom.id ℝ)
    (fun s => a s + (b -ᵥ a) s * t) G =
    MvPolynomial.eval₂ (RingHom.id ℝ)
      (fun i => (t • (b -ᵥ a) +ᵥ a) i) G
  congr 1
  funext i
  simp only [vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, mul_comm, add_comm]
private theorem param41 (a b p : EuclideanSpace ℝ (Fin 2))
    (h : p ∈ line[ℝ,a,b]) : ∃ t : ℝ, t • (b -ᵥ a) +ᵥ a = p := by
  have hmem : (p -ᵥ a) +ᵥ a ∈ line[ℝ,a,b] := by simpa using h
  obtain ⟨t, ht⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp hmem
  exact ⟨t, by rw [ht, vsub_vadd]⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4.H1 := by
  intro G S a b hab hnonzero
  classical
  let E := S.filter (fun p => p ∈ line[ℝ,a,b] ∧ MvPolynomial.eval (fun i => p i) G=0)
  let f : Polynomial ℝ := poly41 G a b
  have hψ : ∀ i : Fin 2, (Polynomial.C (a i) + Polynomial.C ((b -ᵥ a) i) * Polynomial.X).natDegree ≤ 1 := by
    intro i
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · calc
       (Polynomial.C ((b-ᵥa) i)*Polynomial.X).natDegree
           ≤ (Polynomial.C ((b-ᵥa) i)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
       _ = 1 := by simp
  have hdeg : f.natDegree ≤ G.totalDegree := eval₂_degree41 G _ hψ
  have hfne : f ≠ 0 := by
    obtain ⟨p,hpl,hpz⟩ := hnonzero
    obtain ⟨t,ht⟩ := param41 a b p hpl
    intro hz
    have hz' : f.eval t = 0 := by simp [hz]
    rw [eval_poly41 G a b t, ht] at hz'
    exact hpz hz'
  let tau (p : EuclideanSpace ℝ (Fin 2)) : ℝ := if hp : p ∈ E then Classical.choose (param41 a b p (Finset.mem_filter.mp hp).2.1) else 0
  have htau (p : EuclideanSpace ℝ (Fin 2)) (hp : p∈E) : tau p • (b-ᵥa) +ᵥ a = p := by
    dsimp [tau]
    simp only [dif_pos hp]
    exact Classical.choose_spec (param41 a b p (Finset.mem_filter.mp hp).2.1)
  have hinj : Set.InjOn tau (E : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p hp q hq heq
    have hp' := htau p hp
    have hq' := htau q hq
    rw [heq] at hp'
    exact hp'.symm.trans hq'
  have hroot : E.image tau ⊆ f.roots.toFinset := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    have hpz := (Finset.mem_filter.mp hp).2.2
    have heval : f.eval (tau p)=0 := by
      rw [eval_poly41 G a b, htau p hp]
      exact hpz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfne).mpr ((Polynomial.IsRoot.def).mpr heval))
  calc
    E.card = (E.image tau).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ f.roots.toFinset.card := Finset.card_le_card hroot
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' _
    _ ≤ G.totalDegree := hdeg
