import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2

-- Credit: @jaredwilder
-- Same-witness codegree <= 4 via four-point-line geometry. Cap lemma adapted from @barislabs.
-- Separates coordinate-sharing (four distinct collinear points) and both-coordinate-distinct (two moving chords) cases.
namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1
open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

private theorem capFour (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (a b : ℝ²) : (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  classical
  by_contra h
  have large : 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card := by omega
  obtain ⟨U, sub, five⟩ := Finset.exists_subset_card_eq large
  apply cap (U : Set ℝ²) (Finset.coe_subset.mpr (sub.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (sub hp)).2
  exact ⟨u, hu.symm⟩

private lemma others_card (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²))
    {a b : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (((S.filter (fun p => p ∈ line[ℝ,a,b])).erase a).erase b).card ≤ 2 := by
  classical
  have ha' : a ∈ S.filter (fun p => p ∈ line[ℝ, a, b]) :=
    Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ..⟩
  have hb' : b ∈ (S.filter (fun p => p ∈ line[ℝ, a, b])).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_filter.mpr ⟨hb, right_mem_affineSpan_pair ..⟩⟩
  have hc := capFour S cap a b
  rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha']
  omega

theorem first_ne_commonWitness_le_four
    (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (a b c : ℝ²) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hac : a ≠ c) :
    ((S ×ˢ S).filter (fun u => ∃ z ∈ S,
      u.1 ≠ a ∧ u.1 ≠ c ∧ z ≠ a ∧ z ≠ c ∧ u.1 ≠ z ∧
      u.2 ≠ b ∧ u.2 ≠ z ∧ z ≠ b ∧
      z ∈ line[ℝ, u.1, a] ∧ z ∈ line[ℝ, u.1, c] ∧
      z ∈ line[ℝ, u.2, b])).card ≤ 4 := by
  classical
  let U := ((S.filter (fun p => p ∈ line[ℝ,a,c])).erase a).erase c
  let P := U.offDiag.filter (fun q => q.2 ≠ b)
  let V (q : ℝ² × ℝ²) := (((S.filter (fun p => p ∈ line[ℝ,b,q.2])).erase b).erase q.2).image (fun y => (q.1,y))
  have hU : U.card ≤ 2 := others_card S cap ha hc hac
  have hP : P.card ≤ 2 := by
    have h := Finset.card_filter_le (s := U.offDiag) (p := fun q => q.2 ≠ b)
    rw [Finset.offDiag_card] at h
    change P.card ≤ U.card * U.card - U.card at h
    have cases : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
    rcases cases with e|e|e <;> rw [e] at h <;> omega
  have hV (q : ℝ² × ℝ²) (hq : q ∈ P) : (V q).card ≤ 2 := by
    obtain ⟨hq₁, hqb⟩ := Finset.mem_filter.mp hq
    have hz : q.2 ∈ U := (Finset.mem_offDiag.mp hq₁).2.1
    have hzS : q.2 ∈ S := by
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).1
    exact Finset.card_image_le.trans (others_card S cap hb hzS hqb.symm)
  have hincl : (S ×ˢ S).filter (fun u => ∃ z ∈ S,
      u.1 ≠ a ∧ u.1 ≠ c ∧ z ≠ a ∧ z ≠ c ∧ u.1 ≠ z ∧
      u.2 ≠ b ∧ u.2 ≠ z ∧ z ≠ b ∧
      z ∈ line[ℝ, u.1, a] ∧ z ∈ line[ℝ, u.1, c] ∧
      z ∈ line[ℝ, u.2, b]) ⊆ P.biUnion V := by
    intro u hu
    obtain ⟨huS,z,hz,uxa,uxc,za,zc,uxz,uyb,uyz,zb,hza,hzc,hzb⟩ := Finset.mem_filter.mp hu
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp huS
    have ea : line[ℝ, u.1,z] = line[ℝ,u.1,a] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hza uxz
    have ec : line[ℝ,u.1,z] = line[ℝ,u.1,c] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hzc uxz
    have aL : a ∈ line[ℝ,u.1,z] := by rw [ea]; exact right_mem_affineSpan_pair ..
    have cL : c ∈ line[ℝ,u.1,z] := by rw [ec]; exact right_mem_affineSpan_pair ..
    have el : line[ℝ,a,c] = line[ℝ,u.1,z] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne aL cL hac
    have xL : u.1 ∈ line[ℝ,a,c] := by rw [el]; exact left_mem_affineSpan_pair ..
    have zL : z ∈ line[ℝ,a,c] := by rw [el]; exact right_mem_affineSpan_pair ..
    have xu : u.1 ∈ U := Finset.mem_erase.mpr ⟨uxc, Finset.mem_erase.mpr ⟨uxa,Finset.mem_filter.mpr ⟨hx,xL⟩⟩⟩
    have zu : z ∈ U := Finset.mem_erase.mpr ⟨zc, Finset.mem_erase.mpr ⟨za,Finset.mem_filter.mpr ⟨hz,zL⟩⟩⟩
    have eb : line[ℝ,b,z] = line[ℝ,u.2,b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) hzb zb.symm
    have yL : u.2 ∈ line[ℝ,b,z] := by rw [eb]; exact left_mem_affineSpan_pair ..
    refine Finset.mem_biUnion.mpr ⟨(u.1,z), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨xu,zu,uxz⟩,zb⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨u.2, Finset.mem_erase.mpr ⟨uyz,Finset.mem_erase.mpr ⟨uyb,Finset.mem_filter.mpr ⟨hy,yL⟩⟩⟩,rfl⟩
  calc
    _ ≤ (P.biUnion V).card := Finset.card_le_card hincl
    _ ≤ ∑ q ∈ P, (V q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ P, 2 := Finset.sum_le_sum hV
    _ = P.card * 2 := by simp
    _ ≤ 4 := by omega

private theorem sameFirstBound
    (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (v w : ℝ² × ℝ²) (hv : v ∈ S ×ˢ S) (hw : w ∈ S ×ˢ S)
    (hfirst : v.1 ≠ w.1) :
    let W := fun (u v : ℝ² × ℝ²) (z : ℝ²) =>
      u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ,u.1,v.1] ≠ line[ℝ,u.2,v.2] ∧
      z ∈ line[ℝ,u.1,v.1] ∧ z ∈ line[ℝ,u.2,v.2]
    ((S ×ˢ S).filter (fun u => ∃ z ∈ S, W u v z ∧ W u w z)).card ≤ 4 := by
  classical
  dsimp only
  have hA := first_ne_commonWitness_le_four S cap v.1 v.2 w.1
    (Finset.mem_product.mp hv).1 (Finset.mem_product.mp hv).2
    (Finset.mem_product.mp hw).1 hfirst
  refine (Finset.card_le_card ?_).trans hA
  intro u hu
  obtain ⟨huS,z,hz,hzv,hzw⟩ := Finset.mem_filter.mp hu
  obtain ⟨uv1,uv2,zx,za,zy,zb,_,hza,hzb⟩ := hzv
  obtain ⟨uw1,_,_,zc,_,_,_,hzc,_⟩ := hzw
  exact Finset.mem_filter.mpr ⟨huS,z,hz,uv1,uw1,za,zc,zx.symm,uv2,zy.symm,zb,hza,hzc,hzb⟩

private theorem sameWitnessBound
    (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (v w : ℝ² × ℝ²) (hv : v ∈ S ×ˢ S) (hw : w ∈ S ×ˢ S) (hvw : v ≠ w) :
    let W := fun (u v : ℝ² × ℝ²) (z : ℝ²) =>
      u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ,u.1,v.1] ≠ line[ℝ,u.2,v.2] ∧
      z ∈ line[ℝ,u.1,v.1] ∧ z ∈ line[ℝ,u.2,v.2]
    ((S ×ˢ S).filter (fun u => ∃ z ∈ S, W u v z ∧ W u w z)).card ≤ 4 := by
  classical
  by_cases h : v.1 = w.1
  · have hn : v.2 ≠ w.2 := fun e => hvw (Prod.ext h e)
    have hv' : v.swap ∈ S ×ˢ S :=
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hv).2,(Finset.mem_product.mp hv).1⟩
    have hw' : w.swap ∈ S ×ˢ S :=
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hw).2,(Finset.mem_product.mp hw).1⟩
    have bound := sameFirstBound S cap v.swap w.swap hv' hw' hn
    dsimp only at bound ⊢
    refine (Finset.card_le_card_of_injOn Prod.swap ?_ ?_).trans bound
    · intro u hu
      obtain ⟨huS,z,hz,hzv,hzw⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
      obtain ⟨uv1,uv2,zx,za,zy,zb,sep,hza,hzb⟩ := hzv
      obtain ⟨uw1,uw2,zx',zc,zy',zd,sep',hzc,hzd⟩ := hzw
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp huS).2,(Finset.mem_product.mp huS).1⟩,
          z,hz,⟨uv2,uv1,zy,zb,zx,za,sep.symm,hzb,hza⟩,
          ⟨uw2,uw1,zy',zd,zx',zc,sep'.symm,hzd,hzc⟩⟩)
    · exact Prod.swap_injective.injOn
  · exact sameFirstBound S cap v w hv hw h


def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ M N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∃ Bad : Finset (ℝ² × ℝ²), Bad ⊆ S ×ˢ S ∧ (Bad.card : ℝ) ≤ η * (n : ℝ) ^ 2 ∧
          ∀ v ∈ (S ×ˢ S) \ Bad,
            let W := fun (u v : ℝ² × ℝ²) (z : ℝ²) =>
              u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
              line[ℝ,u.1,v.1] ≠ line[ℝ,u.2,v.2] ∧ z ∈ line[ℝ,u.1,v.1] ∧ z ∈ line[ℝ,u.2,v.2]
            (((S ×ˢ S) \ Bad).filter (fun w => w ≠ v ∧ (v.1 = w.1 ∨ v.2 = w.2) ∧
              M < ((S ×ˢ S).filter (fun u => ∃ z ∈ S, ∃ y ∈ S, z ≠ y ∧ W u v z ∧ W u w y)).card)).card ≤ M

def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ M N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∃ Bad : Finset (ℝ² × ℝ²), Bad ⊆ S ×ˢ S ∧ (Bad.card : ℝ) ≤ η * (n : ℝ) ^ 2 ∧
          ∀ v ∈ (S ×ˢ S) \ Bad,
            let W := fun (u v : ℝ² × ℝ²) (z : ℝ²) =>
              u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
              line[ℝ,u.1,v.1] ≠ line[ℝ,u.2,v.2] ∧ z ∈ line[ℝ,u.1,v.1] ∧ z ∈ line[ℝ,u.2,v.2]
            (((S ×ˢ S) \ Bad).filter (fun w => v.1 ≠ w.1 ∧ v.2 ≠ w.2 ∧
              M < ((S ×ˢ S).filter (fun u => ∃ z ∈ S, ∃ y ∈ S, z ≠ y ∧ W u v z ∧ W u w y)).card)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H1 := by
  classical
  intro h1 h2 d η hη
  obtain ⟨M1,N1,hM1⟩ := h1 d (η/2) (by positivity)
  obtain ⟨M2,N2,hM2⟩ := h2 d (η/2) (by positivity)
  let M := M1+M2+5
  refine ⟨M,max N1 N2,?_⟩
  intro n hn S hs cap F irr hdeg hdeg' hF
  obtain ⟨B1,hB1sub,hB1size,hB1⟩ := hM1 n (le_trans (le_max_left _ _) hn) S hs cap F irr hdeg hdeg' hF
  obtain ⟨B2,hB2sub,hB2size,hB2⟩ := hM2 n (le_trans (le_max_right _ _) hn) S hs cap F irr hdeg hdeg' hF
  let Bad := B1 ∪ B2
  refine ⟨Bad,Finset.union_subset hB1sub hB2sub,?_,?_⟩
  · have h := Finset.card_union_le B1 B2
    have hR : ((Bad.card : ℕ) : ℝ) ≤ (B1.card : ℝ)+(B2.card : ℝ) := by exact_mod_cast h
    linarith
  intro v hv
  have hv' := Finset.mem_sdiff.mp hv
  have hv1 : v ∈ (S ×ˢ S) \ B1 := Finset.mem_sdiff.mpr ⟨hv'.1,fun h => hv'.2 (Finset.mem_union_left _ h)⟩
  have hv2 : v ∈ (S ×ˢ S) \ B2 := Finset.mem_sdiff.mpr ⟨hv'.1,fun h => hv'.2 (Finset.mem_union_right _ h)⟩
  let W := fun (u v : ℝ² × ℝ²) (z : ℝ²) =>
    u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
    line[ℝ,u.1,v.1] ≠ line[ℝ,u.2,v.2] ∧ z ∈ line[ℝ,u.1,v.1] ∧ z ∈ line[ℝ,u.2,v.2]
  let C (w : ℝ² × ℝ²) := (S ×ˢ S).filter (fun u =>
    (∃ z ∈ S, W u v z) ∧ (∃ z ∈ S, W u w z))
  let D (w : ℝ² × ℝ²) := (S ×ˢ S).filter (fun u =>
    ∃ z ∈ S, ∃ y ∈ S, z ≠ y ∧ W u v z ∧ W u w y)
  let E (w : ℝ² × ℝ²) := (S ×ˢ S).filter (fun u =>
    ∃ z ∈ S, W u v z ∧ W u w z)
  have hcount (w : ℝ² × ℝ²) (hw : w ∈ S ×ˢ S) (hne : v ≠ w) :
      (C w).card ≤ (D w).card + 4 := by
    have he := sameWitnessBound S cap v w hv'.1 hw hne
    change (E w).card ≤ 4 at he
    have cover : C w ⊆ D w ∪ E w := by
      intro u hu
      obtain ⟨huS,⟨z,hz,hvz⟩,⟨y,hy,hwy⟩⟩ := Finset.mem_filter.mp hu
      by_cases h : z = y
      · subst y
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huS,z,hz,hvz,hwy⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huS,z,hz,y,hy,h,hvz,hwy⟩)
    exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left he _))
  let L1 := ((S ×ˢ S) \ B1).filter (fun w =>
    w ≠ v ∧ (v.1 = w.1 ∨ v.2 = w.2) ∧ M1 < (D w).card)
  let L2 := ((S ×ˢ S) \ B2).filter (fun w =>
    v.1 ≠ w.1 ∧ v.2 ≠ w.2 ∧ M2 < (D w).card)
  have hL1 : L1.card ≤ M1 := hB1 v hv1
  have hL2 : L2.card ≤ M2 := hB2 v hv2
  change (((S ×ˢ S) \ Bad).filter (fun w => M < (C w).card)).card ≤ M
  have cover : ((S ×ˢ S) \ Bad).filter (fun w => M < (C w).card) ⊆ insert v (L1 ∪ L2) := by
    intro w hw
    obtain ⟨hwGood,hheavy⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwS,hwBad⟩ := Finset.mem_sdiff.mp hwGood
    by_cases h : w = v
    · subst w
      exact Finset.mem_insert_self _ _
    have hd := hcount w hwS (fun e => h e.symm)
    have hD1 : M1 < (D w).card := by dsimp [M] at hheavy; omega
    have hD2 : M2 < (D w).card := by dsimp [M] at hheavy; omega
    apply Finset.mem_insert_of_mem
    by_cases hc : v.1 = w.1 ∨ v.2 = w.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hwS,fun h => hwBad (Finset.mem_union_left _ h)⟩,h,hc,hD1⟩)
    · have hc1 : v.1 ≠ w.1 := fun he => hc (Or.inl he)
      have hc2 : v.2 ≠ w.2 := fun he => hc (Or.inr he)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hwS,fun h => hwBad (Finset.mem_union_right _ h)⟩,hc1,hc2,hD2⟩)
  calc
    _ ≤ (insert v (L1 ∪ L2)).card := Finset.card_le_card cover
    _ ≤ (L1 ∪ L2).card + 1 := Finset.card_insert_le ..
    _ ≤ L1.card + L2.card + 1 := Nat.add_le_add_right (Finset.card_union_le ..) 1
    _ ≤ M := by dsimp [M]; omega

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1
