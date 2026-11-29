import OMAReductions.R_oeis_a223734_R1

-- CI retry: prior GitHub runner received a shutdown signal before producing a Lean verdict.
-- Requeue after upstream runner termination (exit 143 at 2026-11-29T01:25:58Z); no proof changes.
-- Upstream run 46211841182 exited 143 after runner shutdown; retry unchanged proof.
-- Proof and original contributor attribution are unchanged.
namespace TripleCertificate

abbrev Triple := ℕ × ℕ × ℕ
def weight (t : Triple) := t.1^2+t.2.1^2+t.2.2^2
def valid (B : ℕ) (t : Triple) : Bool := decide (0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t≤B ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1)
def triples (B R : ℕ) : List Triple := ((List.range (R+1)) ×ˢ ((List.range (R+1)) ×ˢ (List.range (R+1)))).filter (valid B)
lemma triples_nodup (B R : ℕ) : (triples B R).Nodup :=
  (List.nodup_range.product (List.nodup_range.product List.nodup_range)).filter _
lemma mem_triples (B R : ℕ) (t : Triple) : t ∈ triples B R ↔
  t.1≤R ∧ t.2.1≤R ∧ t.2.2≤R ∧ 0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t≤B ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1 := by
  rcases t with ⟨x,y,z⟩
  simp [triples,valid,List.mem_product, Nat.lt_succ_iff, and_assoc]
def weights (B R : ℕ) := (triples B R).map weight
def reps (n : ℕ) : Set Triple := {t | 0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t=n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1}
lemma reps_eq (B R n : ℕ) (hn : n≤B) (hB : B<(R+1)^2) :
    reps n = ↑(((triples B R).filter (fun t => weight t == n)).toFinset) := by
  ext t
  simp only [reps,Set.mem_setOf_eq,Finset.mem_coe,List.mem_toFinset,List.mem_filter,beq_iff_eq,mem_triples]
  constructor
  · rintro ⟨hx,hxy,hyz,hw,hg⟩
    have hz : t.2.2≤R := by
      by_contra! h
      have hp := Nat.pow_le_pow_left (show R+1≤t.2.2 by omega) 2
      unfold weight at hw
      omega
    exact ⟨⟨by omega,by omega,hz,hx,hxy,hyz,by omega,hg⟩,hw⟩
  · rintro ⟨⟨_,_,_,hx,hxy,hyz,_,hg⟩,hw⟩
    exact ⟨hx,hxy,hyz,hw,hg⟩
lemma reps_count (B R n : ℕ) (hn : n≤B) (hB : B<(R+1)^2) :
    (reps n).encard = ((weights B R).count n : ℕ∞) := by
  rw [reps_eq B R n hn hB, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup ((triples_nodup B R).filter _)]
  simp [weights,List.count_eq_length_filter,List.filter_map,Function.comp_def]

inductive Tree where
 | nil
 | node (v : Nat) (l r : Tree)
deriving DecidableEq

def Tree.v : Tree → Nat | .nil => 0 | .node v _ _ => v
def Tree.l : Tree → Tree | .nil => .nil | .node _ l _ => l
def Tree.r : Tree → Tree | .nil => .nil | .node _ _ r => r
def get : Nat → Tree → Nat → Nat
 | 0,t,_ => t.v
 | d+1,t,n => if n%2=0 then get d t.l (n/2) else get d t.r (n/2)
def bump : Nat → Tree → Nat → Tree
 | 0,t,_ => .node (t.v+1) t.l t.r
 | d+1,t,n => if n%2=0 then .node t.v (bump d t.l (n/2)) t.r else .node t.v t.l (bump d t.r (n/2))
lemma get_nil (d n : Nat) : get d .nil n = 0 := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp [get,Tree.l,Tree.r,ih]
lemma get_bump (d : Nat) (t : Tree) (a b : Nat) (ha : a<2^d) (hb : b<2^d) :
    get d (bump d t a) b = get d t b + if a=b then 1 else 0 := by
  induction d generalizing t a b with
  | zero =>
    have : a=b := by simp at ha hb; omega
    simp [get,bump,Tree.v,this]
  | succ d ih =>
    have ha' : a/2<2^d := by rw [Nat.pow_succ] at ha; omega
    have hb' : b/2<2^d := by rw [Nat.pow_succ] at hb; omega
    by_cases hA : a%2=0 <;> by_cases hB : b%2=0 <;> simp only [bump,get,hA,hB,if_true,if_false,Tree.l,Tree.r]
    · rw [ih _ _ _ ha' hb']
      have he : (a/2=b/2) ↔ a=b := by omega
      rw [if_congr he rfl rfl]
    · have he : a≠b := by omega
      simp [he]
    · have he : a≠b := by omega
      simp [he]
    · rw [ih _ _ _ ha' hb']
      have he : (a/2=b/2) ↔ a=b := by omega
      rw [if_congr he rfl rfl]
lemma fold_count (d : Nat) (xs : List Nat) (t : Tree) (n : Nat)
    (hn : n<2^d) (hx : ∀ a ∈ xs, a<2^d) :
    get d (xs.foldl (bump d) t) n = get d t n + xs.count n := by
  induction xs generalizing t with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih _ (fun x h => hx x (List.mem_cons_of_mem _ h)),
      get_bump d t a n (hx a (by simp)) hn,List.count_cons]
    simp [beq_iff_eq]
    omega
def hist (B R d : Nat) : Tree := (weights B R).foldl (bump d) .nil
lemma hist_count (B R d n : Nat) (hB : B<2^d) (hn : n≤B) :
    get d (hist B R d) n = (weights B R).count n := by
  unfold hist
  rw [fold_count _ _ _ _ (by omega),get_nil,zero_add]
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  have h := (mem_triples B R t).mp ht
  omega

def result (B R d k : Nat) : Nat := ((List.range (B+1)).filter (fun n => (0<n) && (get d (hist B R d) n == k))).length
lemma result_eq (B R d k : Nat) (hB : B<(R+1)^2) (hd : B<2^d) :
    {n : ℕ | n≤B ∧ 0<n ∧ (reps n).encard=k}.ncard = result B R d k := by
  have hs : {n : ℕ | n≤B ∧ 0<n ∧ (reps n).encard=k} =
      ↑(((List.range (B+1)).filter (fun n => (0<n) && (get d (hist B R d) n == k))).toFinset) := by
    ext n
    simp only [Set.mem_setOf_eq,Finset.mem_coe,List.mem_toFinset,List.mem_filter,List.mem_range,
      Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Nat.lt_succ_iff]
    by_cases h : n≤B
    · simp [h,reps_count B R n h hB,hist_count B R d n hd h]
    · simp [h]
  rw [hs,Set.ncard_coe_finset,List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rfl

def keys : Nat → Tree → Nat → List Nat
 | 0,t,k => if t.v=k then [0] else []
 | d+1,t,k => (keys d t.l k).map (2*·) ++ (keys d t.r k).map (fun n => 2*n+1)
lemma keys_mem (d : Nat) (t : Tree) (k n : Nat) :
    n ∈ keys d t k ↔ n<2^d ∧ get d t n=k := by
  induction d generalizing t n with
  | zero =>
    simp only [keys,get,pow_zero]
    split <;> simp_all <;> omega
  | succ d ih =>
    simp only [keys,List.mem_append,List.mem_map,ih,get,Nat.pow_succ]
    by_cases h : n%2=0
    · simp only [h,if_true]
      constructor
      · rintro (⟨x,⟨hx,hk⟩,he⟩ | ⟨x,⟨hx,hk⟩,he⟩)
        · have hh : x=n/2 := by omega
          subst x
          exact ⟨by omega,hk⟩
        · omega
      · rintro ⟨hn,hk⟩
        exact Or.inl ⟨n/2,⟨by omega,hk⟩,by omega⟩
    · simp only [h,if_false]
      constructor
      · rintro (⟨x,⟨hx,hk⟩,he⟩ | ⟨x,⟨hx,hk⟩,he⟩)
        · omega
        · have hh : x=n/2 := by omega
          subst x
          exact ⟨by omega,hk⟩
      · rintro ⟨hn,hk⟩
        exact Or.inr ⟨n/2,⟨by omega,hk⟩,by omega⟩
lemma keys_nodup (d : Nat) (t : Tree) (k : Nat) : (keys d t k).Nodup := by
  induction d generalizing t with
  | zero => simp [keys]; split <;> simp
  | succ d ih =>
    simp only [keys,List.nodup_append']
    refine ⟨(ih _).map (by intro a b h; dsimp at h; omega), (ih _).map (by intro a b h; dsimp at h; omega),?_⟩
    intro a ha hb
    obtain ⟨x,hx,he⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,hf⟩ := List.mem_map.mp hb
    omega
def fastResult (B R d k : Nat) := ((keys d (hist B R d) k).filter (fun n => (0<n) && n≤B)).length
lemma fast_eq (B R d k : Nat) (hB : B<(R+1)^2) (hd : B<2^d) :
    {n : ℕ | n≤B ∧ 0<n ∧ (reps n).encard=k}.ncard = fastResult B R d k := by
  have hs : {n : ℕ | n≤B ∧ 0<n ∧ (reps n).encard=k} =
      ↑(((keys d (hist B R d) k).filter (fun n => (0<n) && n≤B)).toFinset) := by
    ext n
    simp only [Set.mem_setOf_eq,Finset.mem_coe,List.mem_toFinset,List.mem_filter,
      Bool.and_eq_true,decide_eq_true_eq,keys_mem]
    by_cases h : n≤B
    · have hn : n<2^d := by omega
      simp [h,hn,reps_count B R n h hB,hist_count B R d n hd h,and_comm]
    · simp [h]
  rw [hs,Set.ncard_coe_finset,List.toFinset_card_of_nodup ((keys_nodup _ _ _).filter _)]
  rfl
end TripleCertificate

open TripleCertificate

private lemma repsSame (n : ℕ) :
    TripleCertificate.reps n = OMA.S_oeis_a223734.reps n := by
  rfl

theorem H2_from_certificate
    (hc : fastResult 4075 63 12 3 = 185) :
    {n : ℕ | n ≤ 4075 ∧ OMA.S_oeis_a223734.IsTerm n}.ncard = 185 := by
  have h := fast_eq 4075 63 12 3 (by norm_num) (by norm_num)
  have hc3 : ((3 : ℕ) : ℕ∞) = 3 := by norm_num
  simpa only [OMA.S_oeis_a223734.IsTerm, ← repsSame, hc3, and_assoc] using h.trans hc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a223734_R1.H2 := by
  apply H2_from_certificate
  decide +kernel
