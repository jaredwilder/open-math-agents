import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
import Mathlib.NumberTheory.Fermat

/-! Residual balance: whole-interval support branching, verified odd-part family cache and exact arithmetic gap cutoff. The underlying prime-forest tail estimate uses the merged reduction by @aroth01 and the window-search soundness adapted from @ryansolves CoreHighSearch.lean. The residual target reduction is by @GodParticle72774. This proof adds the exact residual bridge and certified family-cache search. -/


/-! Odd-exponent frontier for the repeated odd core 243. Adapted from @ryansolves CoreHighSearch.lean at 540284089b2b912df1895455e5aa2ded79b72a0b, itself adapting @aroth01 PR 42246. The odd seed consumes at least one of seven factors of three; the fixed 61,137,23 chain consumes two more. -/

namespace Core243Residual
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => let ds := subProdsLe N t; ds ++ (ds.map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 2 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => if e = 0 then 1 % v else (powMod v f b (e / 2)) ^ 2 * b ^ (e % 2) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 80) &&
      (powMod v 80 2 (v - 1) != 1 % v || ((Nat.blt 3 v && powMod v 80 3 (v - 1) != 1 % v) || (Nat.blt 5 v && powMod v 80 5 (v - 1) != 1 % v))))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 5).filter (fun j => (3 ^ j * S) % 3 ^ 5 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m
  no5503 : 5503 ∉ P

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 2 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 2 < 2 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    split
    · rename_i he
      simp [he]
    rw [powMod_eq v f b (e / 2) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 2, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 80
    · right
      have hfuel : p - 1 < 2 ^ 80 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 80 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.or_eq_false_iff]
      constructor
      · rw [Bool.and_eq_false_iff]
        by_cases h3 : 3 < p
        · right
          rw [powMod_eq p 80 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
          exact bne_self_eq_false' ..
        · left
          by_contra hb
          rw [Bool.not_eq_false, Nat.blt_eq] at hb
          exact h3 hb
      · rw [Bool.and_eq_false_iff]
        by_cases h5 : 5 < p
        · right
          rw [powMod_eq p 80 5 (p - 1) hfuel, hfermat 5 (by decide) (by omega)]
          exact bne_self_eq_false' ..
        · left
          by_contra hb
          rw [Bool.not_eq_false, Nat.blt_eq] at hb
          exact h5 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def reserveOk (X : List ℕ) (_S : ℕ) : Bool := memB 5503 X

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem reserve_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk X (succProd X) = true) : False :=
  C.no5503 (h.1 5503 ((memB_iff 5503 X).mp hc))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 64 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 64 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def search (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA O S Pi N || reserveOk X S || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
      | some (y, r) =>
        search holes f (y :: X) [] (y + 1) (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) (y + 1)) &&
          search holes f X (y :: Y) N O S Pi r

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · exact reserve_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun _v hv _ => hv)
          (fun _v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        by_cases hy : y ∈ P
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) (y + 1) = cands (y :: X) (y + 1) := by
            unfold cands
            rw [opens_cons]
            rfl
          have hi := incl hs' hy hyX
          have hnext : St P (y :: X) [] (y + 1) := by
            refine ⟨hi.1,hi.2.1,by simp,?_⟩
            intro p hp hpN
            by_cases heq : p = y
            · simp [heq]
            · exact hi.2.2.2 p hp (by omega)
          exact sound C holes hh f (y :: X) [] (y + 1) _ _ _ _ (opens_cons y X).symm rfl rfl (by omega)
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 hnext
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun _v hv _ => hv) (fun _v hv => hv) h







end Core243Residual

/-! Certified exponent-family cache for the residual prime-support search. -/
namespace Core243Residual
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
structure Fam where
  d : ℕ
  cap : ℕ
  ps : List ℕ

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def Fam.valid (F : Fam) : Bool :=
  (List.range F.cap).all (fun i => let p := F.d * 2^i - 1; comp p || memB p F.ps)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
inductive FT where
  | nil
  | node (l : FT) (v : Fam) (r : FT)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def FT.valid : FT → Bool
  | .nil => true
  | .node l v r => v.valid && l.valid && r.valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def FT.find : FT → ℕ → Option Fam
  | .nil, _ => none
  | .node l v r, d =>
    if d == v.d then some v else if Nat.blt d v.d then l.find d else r.find d

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem FT.find_valid : ∀ T : FT, T.valid = true → ∀ d F, T.find d = some F → F.d = d ∧ F.valid = true := by
  intro T
  induction T with
  | nil => simp [FT.find]
  | node l v r ihl ihr =>
    intro hv d F hf
    simp only [FT.valid, Bool.and_eq_true] at hv
    unfold FT.find at hf
    split at hf
    · rename_i he
      have h : d = v.d := beq_iff_eq.mp he
      cases hf
      exact ⟨h.symm,hv.1.1⟩
    · split at hf
      · exact ihl hv.1.2 d F hf
      · exact ihr hv.2 d F hf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def famCands (T : FT) (d N M : ℕ) : List ℕ :=
  let K := Nat.log2 (M / d) + 1
  let ps := match T.find d with
    | none => (List.range K).map (fun i => d*2^i-1)
    | some F => if K ≤ F.cap then F.ps else (List.range K).map (fun i => d*2^i-1)
  ps.filter (fun p => Nat.ble N p && Nat.blt p M)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fam_mem (T : FT) (hT : T.valid = true) {d i p N M : ℕ} (hd : 0 < d)
    (h : d*2^i-1 = p) (hpp : p.Prime) (hp2 : p ≠ 2) (hpN : N ≤ p) (hpM : p < M) :
    p ∈ famCands T d N M := by
  have hpos : 0 < d*2^i := Nat.mul_pos hd (by positivity)
  have hle : 2^i ≤ M/d := (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; omega)
  have hk : i < Nat.log2 (M/d)+1 := by
    have hz : M/d ≠ 0 := Nat.ne_of_gt ((show 0 < 2^i by positivity).trans_le hle)
    exact Nat.lt_succ_of_le ((Nat.le_log2 hz).2 hle)
  have hraw : p ∈ (List.range (Nat.log2 (M/d)+1)).map (fun i => d*2^i-1) :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hk,h⟩
  unfold famCands
  apply List.mem_filter.mpr
  refine ⟨?_,by simp [Nat.ble_eq,Nat.blt_eq,hpN,hpM]⟩
  split
  · exact hraw
  · rename_i F hf
    split
    · rename_i hcap
      obtain ⟨hd',hv⟩ := T.find_valid hT d F hf
      have hi : i < F.cap := hk.trans_le hcap
      have hc := List.all_eq_true.mp hv i (List.mem_range.mpr hi)
      dsimp only at hc
      rw [hd',h,not_comp hpp hp2,Bool.false_or] at hc
      exact (memB_iff p F.ps).mp hc
    · exact hraw

end Core243Residual

/-! Finite compositeness family certificates. -/
namespace Core243Residual
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft0 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1, 49, [0, 1, 3, 7, 31, 127, 8191, 131071, 524287, 2147483647]⟩ FT.nil) ⟨3, 39, [5, 11, 23, 47, 191, 383, 6143, 786431, 51539607551, 824633720831]⟩ FT.nil) ⟨11, 14, [43]⟩ (FT.node FT.nil ⟨13, 36, [103, 1663, 109051903]⟩ FT.nil)) ⟨19, 11, [37, 151, 607]⟩ (FT.node (FT.node FT.nil ⟨33, 8, [131, 263, 2111]⟩ FT.nil) ⟨37, 30, [73]⟩ (FT.node FT.nil ⟨39, 9, [311]⟩ FT.nil))) ⟨43, 37, [5503, 92341796863]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨47, 18, [751, 770047]⟩ FT.nil) ⟨57, 6, [113, 227, 911, 1823]⟩ FT.nil) ⟨73, 29, [9343, 149503, 38273023]⟩ (FT.node FT.nil ⟨103, 37, [823, 13183, 210943, 54001663]⟩ FT.nil)) ⟨111, 17, [443, 887, 7103, 14207]⟩ (FT.node (FT.node FT.nil ⟨113, 5, []⟩ FT.nil) ⟨127, 39, [4261412863]⟩ (FT.node FT.nil ⟨129, 29, [257, 1031, 2063, 4127, 33023, 66047, 528383, 8454143, 34628173823]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft0v : ft0.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft1 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨143, 7, [571, 2287, 9151]⟩ FT.nil) ⟨151, 7, [4831]⟩ FT.nil) ⟨191, 20, []⟩ (FT.node FT.nil ⟨209, 4, []⟩ FT.nil)) ⟨219, 7, []⟩ (FT.node (FT.node FT.nil ⟨227, 4, [907]⟩ FT.nil) ⟨247, 5, []⟩ (FT.node FT.nil ⟨257, 19, [4111, 16447, 263167, 16842751]⟩ FT.nil))) ⟨263, 6, [1051]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨309, 22, [617, 4943, 9887, 39551, 79103]⟩ FT.nil) ⟨311, 8, []⟩ FT.nil) ⟨367, 38, [733, 11743, 12314476543]⟩ (FT.node FT.nil ⟨381, 29, [761, 1523, 48767, 195071, 780287, 49938431, 799014911, 51136954367]⟩ FT.nil)) ⟨383, 27, [1531, 98047, 1568767, 25100287]⟩ (FT.node (FT.node FT.nil ⟨407, 9, [1627]⟩ FT.nil) ⟨429, 3, [857]⟩ (FT.node FT.nil ⟨443, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft1v : ft1.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft2 : FT := FT.node ft0 ⟨131, 10, [523]⟩ ft1
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft2v : ft2.valid = true := by
  simp only [ft2,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft0v⟩,ft1v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft3 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨481, 5, [3847]⟩ FT.nil) ⟨517, 8, [1033]⟩ FT.nil) ⟨523, 26, [66943, 17137663, 4387241983]⟩ (FT.node FT.nil ⟨559, 27, [1117, 71551, 4579327, 73269247, 4689231871]⟩ FT.nil)) ⟨571, 7, [4567]⟩ (FT.node (FT.node FT.nil ⟨607, 13, [1213, 19423]⟩ FT.nil) ⟨611, 4, []⟩ (FT.node FT.nil ⟨617, 4, [2467]⟩ FT.nil))) ⟨733, 33, [384303103]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨751, 20, [6007, 6152191]⟩ FT.nil) ⟨761, 4, []⟩ FT.nil) ⟨803, 6, []⟩ (FT.node FT.nil ⟨817, 6, []⟩ FT.nil)) ⟨823, 16, [1685503]⟩ (FT.node (FT.node FT.nil ⟨857, 2, []⟩ FT.nil) ⟨887, 4, [3547]⟩ (FT.node FT.nil ⟨893, 4, [3571]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft3v : ft3.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft4 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨911, 2, []⟩ FT.nil) ⟨949, 21, [7591, 30367]⟩ FT.nil) ⟨1031, 6, []⟩ (FT.node FT.nil ⟨1033, 11, [8263]⟩ FT.nil)) ⟨1051, 5, []⟩ (FT.node (FT.node FT.nil ⟨1101, 30, [8807, 36077567]⟩ FT.nil) ⟨1117, 11, [571903]⟩ (FT.node FT.nil ⟨1133, 8, [18127]⟩ FT.nil))) ⟨1213, 7, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨1397, 7, []⟩ FT.nil) ⟨1443, 3, []⟩ (FT.node FT.nil ⟨1523, 3, [6091]⟩ FT.nil)) ⟨1531, 13, [3061, 48991, 195967, 3135487]⟩ (FT.node (FT.node FT.nil ⟨1591, 23, [3181, 834142207, 3336568831]⟩ FT.nil) ⟨1627, 19, [3253, 833023]⟩ (FT.node FT.nil ⟨1651, 3, [3301]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft4v : ft4.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft5 : FT := FT.node ft3 ⟨907, 2, []⟩ ft4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft5v : ft5.valid = true := by
  simp only [ft5,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft3v⟩,ft4v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft6 : FT := FT.node ft2 ⟨453, 3, [1811]⟩ ft5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft6v : ft6.valid = true := by
  simp only [ft6,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft2v⟩,ft5v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft7 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1677, 3, []⟩ FT.nil) ⟨1703, 2, []⟩ FT.nil) ⟨1739, 6, [27823]⟩ (FT.node FT.nil ⟨1957, 3, []⟩ FT.nil)) ⟨1963, 2, []⟩ (FT.node (FT.node FT.nil ⟨2021, 6, []⟩ FT.nil) ⟨2063, 4, []⟩ (FT.node FT.nil ⟨2101, 5, [4201]⟩ FT.nil))) ⟨2111, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2199, 4, [4397]⟩ FT.nil) ⟨2287, 3, []⟩ FT.nil) ⟨2409, 2, [4817]⟩ (FT.node FT.nil ⟨2413, 4, []⟩ FT.nil)) ⟨2467, 3, [4933]⟩ (FT.node (FT.node FT.nil ⟨2469, 2, [4937]⟩ FT.nil) ⟨2483, 3, [9931]⟩ (FT.node FT.nil ⟨2847, 3, [5693]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft7v : ft7.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft8 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3139, 10, [6277, 25111, 100447]⟩ FT.nil) ⟨3181, 22, [6361, 25447, 6514687, 416940031]⟩ FT.nil) ⟨3253, 19, []⟩ (FT.node FT.nil ⟨3301, 3, []⟩ FT.nil)) ⟨3341, 12, []⟩ (FT.node (FT.node FT.nil ⟨3351, 3, [6701]⟩ FT.nil) ⟨3431, 2, []⟩ (FT.node FT.nil ⟨3547, 2, []⟩ FT.nil))) ⟨3571, 3, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3811, 11, [7621, 121951]⟩ FT.nil) ⟨3847, 3, []⟩ FT.nil) ⟨4037, 6, [64591]⟩ (FT.node FT.nil ⟨4111, 26, [8221, 32887, 8621391871]⟩ FT.nil)) ⟨4127, 14, [264127]⟩ (FT.node (FT.node FT.nil ⟨4201, 4, []⟩ FT.nil) ⟨4213, 2, []⟩ (FT.node FT.nil ⟨4397, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft8v : ft8.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft9 : FT := FT.node ft7 ⟨3061, 11, [6121]⟩ ft8
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft9v : ft9.valid = true := by
  simp only [ft9,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft7v⟩,ft8v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft10 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨4567, 4, [9133]⟩ FT.nil) ⟨4699, 22, [9397, 37591, 153976831]⟩ FT.nil) ⟨4771, 14, [38167, 152671, 9771007]⟩ (FT.node FT.nil ⟨4773, 11, [38183, 76367, 305471]⟩ FT.nil)) ⟨4831, 2, [9661]⟩ (FT.node (FT.node FT.nil ⟨4841, 7, [309823]⟩ FT.nil) ⟨4933, 2, []⟩ (FT.node FT.nil ⟨4943, 18, [79087, 323944447]⟩ FT.nil))) ⟨4979, 19, [20393983]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨4989, 2, []⟩ FT.nil) ⟨5461, 22, [699007, 11184127]⟩ FT.nil) ⟨5693, 2, []⟩ (FT.node FT.nil ⟨5969, 11, []⟩ FT.nil)) ⟨6007, 21, [49209343]⟩ (FT.node (FT.node FT.nil ⟨6121, 23, [12241, 783487, 12535807, 3209166847]⟩ FT.nil) ⟨6143, 35, [24571, 1572607, 25161727, 100646911]⟩ (FT.node FT.nil ⟨6277, 16, [12553]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft10v : ft10.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft11 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨6493, 2, []⟩ FT.nil) ⟨6701, 2, []⟩ FT.nil) ⟨7067, 6, []⟩ (FT.node FT.nil ⟨7103, 15, [28411, 113647]⟩ FT.nil)) ⟨7519, 20, [240607, 962431]⟩ (FT.node (FT.node FT.nil ⟨7591, 20, [60727, 242911]⟩ FT.nil) ⟨7621, 30, [15241, 243871, 3901951]⟩ (FT.node FT.nil ⟨8063, 4, [32251]⟩ FT.nil))) ⟨8191, 31, [16381, 262111, 1048447]⟩ (FT.node (FT.node (FT.node FT.nil ⟨8213, 5, []⟩ FT.nil) ⟨8221, 3, []⟩ (FT.node FT.nil ⟨8261, 5, []⟩ FT.nil)) ⟨8263, 4, [66103]⟩ (FT.node (FT.node FT.nil ⟨8807, 22, [35227, 9018367]⟩ FT.nil) ⟨9053, 4, []⟩ (FT.node FT.nil ⟨9133, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft11v : ft11.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft12 : FT := FT.node ft10 ⟨6361, 4, [12721]⟩ ft11
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft12v : ft12.valid = true := by
  simp only [ft12,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft10v⟩,ft11v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft13 : FT := FT.node ft9 ⟨4429, 29, [566911, 2322071551]⟩ ft12
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft13v : ft13.valid = true := by
  simp only [ft13,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft9v⟩,ft12v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft14 : FT := FT.node ft6 ⟨1663, 16, [3405823, 54493183]⟩ ft13
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft14v : ft14.valid = true := by
  simp only [ft14,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft6v⟩,ft13v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft15 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨9343, 26, [306151423]⟩ FT.nil) ⟨9397, 20, [18793, 4811263]⟩ FT.nil) ⟨9509, 2, []⟩ (FT.node FT.nil ⟨9529, 25, [76231, 312246271]⟩ FT.nil)) ⟨9543, 17, [76343, 1221503, 625410047]⟩ (FT.node (FT.node FT.nil ⟨9563, 4, []⟩ FT.nil) ⟨9887, 24, [10124287, 647954431, 2591817727, 10367270911]⟩ (FT.node FT.nil ⟨11433, 7, [91463, 182927, 731711]⟩ FT.nil))) ⟨11743, 33, [98507423743]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨12241, 16, [24481, 97927, 391711, 1566847, 100278271]⟩ FT.nil) ⟨12553, 24, [1606783]⟩ FT.nil) ⟨12721, 3, []⟩ (FT.node FT.nil ⟨13081, 25, [26161, 1714552831]⟩ FT.nil)) ⟨13183, 30, []⟩ (FT.node (FT.node FT.nil ⟨13287, 14, [26573, 53147, 3401471, 13605887]⟩ FT.nil) ⟨13373, 3, []⟩ (FT.node FT.nil ⟨13493, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft15v : ft15.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft16 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨13927, 2, []⟩ FT.nil) ⟨13943, 2, []⟩ FT.nil) ⟨14097, 8, [451103]⟩ (FT.node FT.nil ⟨14207, 22, [56827, 909247, 3636991, 14897119231]⟩ FT.nil)) ⟨14269, 2, [28537]⟩ (FT.node (FT.node FT.nil ⟨15241, 32, [124854271]⟩ FT.nil) ⟨15637, 2, []⟩ (FT.node FT.nil ⟨15781, 27, [504991, 2019967, 32319487]⟩ FT.nil))) ⟨16381, 29, [33548287]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨16383, 19, [131063, 262127, 2097023, 16776191, 1073676287]⟩ FT.nil) ⟨16447, 16, []⟩ FT.nil) ⟨16469, 14, [263503, 4216063]⟩ (FT.node FT.nil ⟨16637, 3, []⟩ FT.nil)) ⟨17249, 5, []⟩ (FT.node (FT.node FT.nil ⟨18127, 4, []⟩ FT.nil) ⟨18541, 15, [2373247, 9492991, 151887871]⟩ (FT.node FT.nil ⟨18761, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft16v : ft16.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft17 : FT := FT.node ft15 ⟨13579, 16, [108631]⟩ ft16
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft17v : ft17.valid = true := by
  simp only [ft17,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft15v⟩,ft16v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft18 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨19129, 2, []⟩ FT.nil) ⟨19423, 8, [155383]⟩ FT.nil) ⟨19673, 2, []⟩ (FT.node FT.nil ⟨19903, 3, []⟩ FT.nil)) ⟨22703, 2, []⟩ (FT.node (FT.node FT.nil ⟨22863, 19, [5852927, 23411711]⟩ FT.nil) ⟨24481, 15, [12534271, 200548351]⟩ (FT.node FT.nil ⟨24571, 20, [786271]⟩ FT.nil))) ⟨24573, 22, [196583, 1610416127]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨25111, 20, [50221, 205709311]⟩ FT.nil) ⟨25447, 12, [50893, 13028863]⟩ FT.nil) ⟨26101, 7, [52201, 208807]⟩ (FT.node FT.nil ⟨26161, 16, [52321, 13394431]⟩ FT.nil)) ⟨26573, 12, [106291]⟩ (FT.node (FT.node FT.nil ⟨26791, 20, [14046199807]⟩ FT.nil) ⟨27121, 4, [216967]⟩ (FT.node FT.nil ⟨27787, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft18v : ft18.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft19 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨27959, 6, []⟩ FT.nil) ⟨28191, 15, [225527, 14433791]⟩ FT.nil) ⟨28411, 16, [56821, 909151]⟩ (FT.node FT.nil ⟨30367, 8, [60733]⟩ FT.nil)) ⟨30451, 5, [60901]⟩ (FT.node (FT.node FT.nil ⟨31519, 23, [252151, 1008607, 1032814591]⟩ FT.nil) ⟨32251, 2, []⟩ (FT.node FT.nil ⟨32293, 5, []⟩ FT.nil))) ⟨32887, 8, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨33023, 32, [2113471]⟩ FT.nil) ⟨34451, 8, [137803, 2204863]⟩ (FT.node FT.nil ⟨35227, 24, [1127263]⟩ FT.nil)) ⟨35229, 21, [70457, 563663, 1154383871, 4617535487, 18470141951]⟩ (FT.node (FT.node FT.nil ⟨35389, 7, [283111, 1132447]⟩ FT.nil) ⟨37591, 26, [75181, 4811647, 307945471, 315336163327]⟩ (FT.node FT.nil ⟨37801, 25, [1209631]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft19v : ft19.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft20 : FT := FT.node ft18 ⟨27823, 2, []⟩ ft19
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft20v : ft20.valid = true := by
  simp only [ft20,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft18v⟩,ft19v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft21 : FT := FT.node ft17 ⟨18793, 26, [150343]⟩ ft20
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft21v : ft21.valid = true := by
  simp only [ft21,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft17v⟩,ft20v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft22 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨38179, 19, [78190591, 312762367]⟩ FT.nil) ⟨38183, 12, []⟩ FT.nil) ⟨38221, 4, [76441]⟩ (FT.node FT.nil ⟨38681, 6, [154723]⟩ FT.nil)) ⟨39243, 14, [156971, 10046207, 40184831]⟩ (FT.node (FT.node FT.nil ⟨39549, 22, [316391]⟩ FT.nil) ⟨39551, 23, [165888917503]⟩ (FT.node FT.nil ⟨39793, 3, []⟩ FT.nil))) ⟨40737, 5, [162947]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨40807, 5, []⟩ FT.nil) ⟨41921, 2, []⟩ FT.nil) ⟨45723, 14, [731567, 2926271]⟩ (FT.node FT.nil ⟨46609, 27, [372871, 381820927]⟩ FT.nil)) ⟨47343, 17, [757487, 6059903]⟩ (FT.node (FT.node FT.nil ⟨48767, 10, [3121087]⟩ FT.nil) ⟨48991, 12, [25083391]⟩ (FT.node FT.nil ⟨49143, 17, [393143]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft22v : ft22.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft23 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨51689, 2, []⟩ FT.nil) ⟨52159, 2, []⟩ FT.nil) ⟨52201, 11, [26726911]⟩ (FT.node FT.nil ⟨52321, 19, [1674271, 6697087, 26788351, 6857818111]⟩ FT.nil)) ⟨53147, 13, [212587, 850351, 54422527, 217690111]⟩ (FT.node (FT.node FT.nil ⟨53443, 17, []⟩ FT.nil) ⟨53509, 5, []⟩ (FT.node FT.nil ⟨53869, 17, [1723807]⟩ FT.nil))) ⟨56379, 10, [112757]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨56821, 16, [7273087, 29092351]⟩ FT.nil) ⟨56827, 14, []⟩ FT.nil) ⟨60727, 12, [121453]⟩ (FT.node FT.nil ⟨60733, 13, [124381183]⟩ FT.nil)) ⟨60901, 5, []⟩ (FT.node (FT.node FT.nil ⟨64591, 2, []⟩ FT.nil) ⟨65833, 5, []⟩ (FT.node FT.nil ⟨66047, 21, [4328456191]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft23v : ft23.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft24 : FT := FT.node ft22 ⟨50221, 22, [411410431, 6582566911]⟩ ft23
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft24v : ft24.valid = true := by
  simp only [ft24,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft22v⟩,ft23v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft25 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨66421, 17, [2125471, 136030207]⟩ FT.nil) ⟨66943, 19, []⟩ FT.nil) ⟨70457, 14, [1127311, 72147967]⟩ (FT.node FT.nil ⟨71509, 7, [2288287]⟩ FT.nil)) ⟨71551, 12, []⟩ (FT.node (FT.node FT.nil ⟨74167, 9, []⟩ FT.nil) ⟨75181, 22, [2405791, 9623167, 39416496127]⟩ (FT.node FT.nil ⟨75499, 3, []⟩ FT.nil))) ⟨76231, 24, [152461]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨76333, 20, [9770623]⟩ FT.nil) ⟨76367, 11, []⟩ FT.nil) ⟨76441, 4, []⟩ (FT.node FT.nil ⟨76469, 7, []⟩ FT.nil)) ⟨77089, 6, []⟩ (FT.node (FT.node FT.nil ⟨77353, 12, [618823, 158418943]⟩ FT.nil) ⟨78483, 7, [313931]⟩ (FT.node FT.nil ⟨79087, 11, [2530783]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft25v : ft25.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft26 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨79573, 7, []⟩ FT.nil) ⟨81541, 4, []⟩ FT.nil) ⟨81601, 12, [41779711]⟩ (FT.node FT.nil ⟨91463, 4, [365851]⟩ FT.nil)) ⟨93091, 9, [744727]⟩ (FT.node (FT.node FT.nil ⟨94319, 7, []⟩ FT.nil) ⟨95377, 10, [190753]⟩ (FT.node FT.nil ⟨97927, 21, [50138623]⟩ FT.nil))) ⟨98047, 23, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨100447, 6, []⟩ FT.nil) ⟨104521, 8, []⟩ (FT.node FT.nil ⟨106291, 7, [3401311]⟩ FT.nil)) ⟨106483, 12, [851863]⟩ (FT.node (FT.node FT.nil ⟨108631, 9, []⟩ FT.nil) ⟨111763, 3, []⟩ (FT.node FT.nil ⟨112757, 6, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft26v : ft26.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft27 : FT := FT.node ft25 ⟨79103, 10, [5062591, 20250367]⟩ ft26
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft27v : ft27.valid = true := by
  simp only [ft27,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft25v⟩,ft26v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft28 : FT := FT.node ft24 ⟨66077, 2, []⟩ ft27
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft28v : ft28.valid = true := by
  simp only [ft28,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft24v⟩,ft27v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft29 : FT := FT.node ft21 ⟨38167, 15, [76333]⟩ ft28
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft29v : ft29.valid = true := by
  simp only [ft29,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft21v⟩,ft28v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft30 : FT := FT.node ft14 ⟨9271, 20, [18541, 74167, 303792127]⟩ ft29
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft30v : ft30.valid = true := by
  simp only [ft30,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft14v⟩,ft29v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft31 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨113403, 14, [907223, 14515583, 232249343, 464498687]⟩ FT.nil) ⟨113647, 13, []⟩ FT.nil) ⟨121399, 5, [242797]⟩ (FT.node FT.nil ⟨121453, 16, [248735743]⟩ FT.nil)) ⟨121459, 20, [63679496191]⟩ (FT.node (FT.node FT.nil ⟨121951, 8, []⟩ FT.nil) ⟨131063, 14, [134208511]⟩ (FT.node FT.nil ⟨131071, 29, [4194271, 67108351, 68718952447, 1099503239167]⟩ FT.nil))) ⟨131191, 3, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨131623, 5, []⟩ FT.nil) ⟨137803, 8, []⟩ FT.nil) ⟨139827, 20, [143182847, 572731391]⟩ (FT.node FT.nil ⟨140003, 10, []⟩ FT.nil)) ⟨149503, 15, []⟩ (FT.node (FT.node FT.nil ⟨150343, 21, [1202743]⟩ FT.nil) ⟨152461, 15, [19515007]⟩ (FT.node FT.nil ⟨152659, 15, [78161407, 312645631]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft31v : ft31.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft32 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨152699, 9, [2443183, 39090943]⟩ FT.nil) ⟨152891, 4, []⟩ FT.nil) ⟨154723, 4, [1237783]⟩ (FT.node FT.nil ⟨155383, 5, []⟩ FT.nil)) ⟨156963, 3, []⟩ (FT.node (FT.node FT.nil ⟨156971, 8, [10046143]⟩ FT.nil) ⟨157193, 9, [40241407]⟩ (FT.node FT.nil ⟨159133, 8, []⟩ FT.nil))) ⟨162947, 3, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨163189, 11, [1305511]⟩ FT.nil) ⟨163873, 5, []⟩ FT.nil) ⟨167581, 7, [335161]⟩ (FT.node FT.nil ⟨182891, 4, []⟩ FT.nil)) ⟨182927, 4, []⟩ (FT.node (FT.node FT.nil ⟨190753, 17, []⟩ FT.nil) ⟨191941, 18, [25158090751]⟩ (FT.node FT.nil ⟨195071, 12, [12484543]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft32v : ft32.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft33 : FT := FT.node ft31 ⟨152671, 18, [312670207]⟩ ft32
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft33v : ft33.valid = true := by
  simp only [ft33,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft31v⟩,ft32v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft34 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨196583, 13, [3145327, 805203967]⟩ FT.nil) ⟨202057, 16, [404113, 1655250943]⟩ FT.nil) ⟨205153, 3, []⟩ (FT.node FT.nil ⟨206629, 7, [1653031, 6612127]⟩ FT.nil)) ⟨208807, 5, []⟩ (FT.node (FT.node FT.nil ⟨210943, 23, []⟩ FT.nil) ⟨212549, 12, [54412543]⟩ (FT.node FT.nil ⟨212587, 13, [108844543]⟩ FT.nil))) ⟨212953, 16, [27257983]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨213811, 11, [427621, 6841951]⟩ FT.nil) ⟨214097, 6, []⟩ FT.nil) ⟨223453, 4, []⟩ (FT.node FT.nil ⟨225527, 16, [230939647]⟩ FT.nil)) ⟨225543, 8, []⟩ (FT.node (FT.node FT.nil ⟨227291, 6, []⟩ FT.nil) ⟨240607, 11, [7699423]⟩ (FT.node FT.nil ⟨242797, 4, [485593]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft34v : ft34.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft35 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨243871, 15, [487741, 31215487, 499447807, 1997791231]⟩ FT.nil) ⟨243893, 2, []⟩ FT.nil) ⟨252151, 10, [8068831, 129101311]⟩ (FT.node FT.nil ⟨258301, 5, []⟩ FT.nil)) ⟨262111, 22, [524221, 549686607871]⟩ (FT.node (FT.node FT.nil ⟨262127, 8, [1048507]⟩ FT.nil) ⟨263167, 7, []⟩ (FT.node FT.nil ⟨263203, 2, []⟩ FT.nil))) ⟨263503, 9, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨264127, 17, []⟩ FT.nil) ⟨264149, 24, []⟩ (FT.node FT.nil ⟨275617, 8, [551233]⟩ FT.nil)) ⟨280739, 14, []⟩ (FT.node (FT.node FT.nil ⟨283111, 4, []⟩ FT.nil) ⟨300103, 14, []⟩ (FT.node FT.nil ⟨302041, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft35v : ft35.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft36 : FT := FT.node ft34 ⟨242911, 8, []⟩ ft35
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft36v : ft36.valid = true := by
  simp only [ft36,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft34v⟩,ft35v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft37 : FT := FT.node ft33 ⟨195967, 8, []⟩ ft36
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft37v : ft37.valid = true := by
  simp only [ft37,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft33v⟩,ft36v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft38 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨305429, 10, [4886863, 78189823]⟩ FT.nil) ⟨305471, 7, []⟩ FT.nil) ⟨313931, 7, []⟩ (FT.node FT.nil ⟨316391, 21, [82940002303]⟩ FT.nil)) ⟨318253, 6, []⟩ (FT.node (FT.node FT.nil ⟨325859, 16, []⟩ FT.nil) ⟨325893, 2, []⟩ (FT.node FT.nil ⟨326413, 12, [41780863]⟩ FT.nil))) ⟨326443, 5, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨327643, 12, [671012863]⟩ FT.nil) ⟨327703, 17, [41945983]⟩ FT.nil) ⟨335059, 10, [2680471]⟩ (FT.node FT.nil ⟨335161, 7, [670321]⟩ FT.nil)) ⟨352213, 24, [45083263, 2954576789503]⟩ (FT.node (FT.node FT.nil ⟨363467, 2, []⟩ FT.nil) ⟨365819, 15, []⟩ (FT.node FT.nil ⟨365851, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft38v : ft38.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft39 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨372871, 15, [745741]⟩ FT.nil) ⟨378701, 17, []⟩ FT.nil) ⟨379111, 2, []⟩ (FT.node FT.nil ⟨391711, 10, [783421]⟩ FT.nil)) ⟨393143, 17, []⟩ (FT.node (FT.node FT.nil ⟨393213, 14, [402650111]⟩ FT.nil) ⟨401749, 21, [803497, 12855967, 205695487]⟩ (FT.node FT.nil ⟨403987, 14, [807973]⟩ FT.nil))) ⟨404071, 13, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨404113, 12, []⟩ FT.nil) ⟨409747, 17, [819493]⟩ FT.nil) ⟨409939, 3, []⟩ (FT.node FT.nil ⟨413131, 8, [3305047, 13220191]⟩ FT.nil)) ⟨425081, 2, []⟩ (FT.node (FT.node FT.nil ⟨425141, 17, [1700563, 435344383]⟩ FT.nil) ⟨427621, 6, [855241]⟩ (FT.node FT.nil ⟨434491, 17, [889837567]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft39v : ft39.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft40 : FT := FT.node ft38 ⟨365853, 2, []⟩ ft39
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft40v : ft40.valid = true := by
  simp only [ft40,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft38v⟩,ft39v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft41 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨451029, 4, []⟩ FT.nil) ⟨451103, 3, []⟩ FT.nil) ⟨483997, 4, []⟩ (FT.node FT.nil ⟨485593, 3, []⟩ FT.nil)) ⟨487741, 13, [249723391]⟩ (FT.node (FT.node FT.nil ⟨487771, 15, [3902167, 998955007]⟩ FT.nil) ⟨491619, 2, []⟩ (FT.node FT.nil ⟨499561, 4, []⟩ FT.nil))) ⟨504949, 22, [16158367]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨504991, 25, []⟩ FT.nil) ⟨524129, 7, []⟩ FT.nil) ⟨524221, 25, [274842779647]⟩ (FT.node FT.nil ⟨524287, 28, [1048573, 16777183]⟩ FT.nil)) ⟨526363, 5, []⟩ (FT.node (FT.node FT.nil ⟨528383, 14, [33816511]⟩ FT.nil) ⟨551233, 8, []⟩ (FT.node FT.nil ⟨551921, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft41v : ft41.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft42 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨562483, 8, [4499863]⟩ FT.nil) ⟨563663, 24, [36074431]⟩ FT.nil) ⟨566869, 19, [4534951, 290236927]⟩ (FT.node FT.nil ⟨566911, 24, [290258431]⟩ FT.nil)) ⟨571903, 3, []⟩ (FT.node (FT.node FT.nil ⟨583897, 3, []⟩ FT.nil) ⟨597109, 5, []⟩ (FT.node FT.nil ⟨597943, 9, []⟩ FT.nil))) ⟨603259, 7, [4826071]⟩ (FT.node (FT.node (FT.node FT.nil ⟨606097, 8, []⟩ FT.nil) ⟨606171, 2, []⟩ (FT.node FT.nil ⟨610321, 6, []⟩ FT.nil)) ⟨610901, 11, []⟩ (FT.node (FT.node FT.nil ⟨618721, 5, [1237441]⟩ FT.nil) ⟨618823, 12, []⟩ (FT.node FT.nil ⟨619601, 4, [2478403]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft42v : ft42.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft43 : FT := FT.node ft41 ⟨561877, 4, []⟩ ft42
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft43v : ft43.valid = true := by
  simp only [ft43,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft41v⟩,ft42v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft44 : FT := FT.node ft40 ⟨444931, 4, [3559447]⟩ ft43
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft44v : ft44.valid = true := by
  simp only [ft44,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft40v⟩,ft43v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft45 : FT := FT.node ft37 ⟨303067, 15, [155170303]⟩ ft44
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft45v : ft45.valid = true := by
  simp only [ft45,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft37v⟩,ft44v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft46 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨632729, 15, [2591657983]⟩ FT.nil) ⟨632829, 11, [1265657]⟩ FT.nil) ⟨652873, 17, []⟩ (FT.node FT.nil ⟨655363, 11, [5242903]⟩ FT.nil)) ⟨670321, 8, []⟩ (FT.node (FT.node FT.nil ⟨699007, 13, [22368223]⟩ FT.nil) ⟨704383, 22, [1442576383]⟩ (FT.node FT.nil ⟨731567, 8, []⟩ FT.nil))) ⟨731613, 9, [11705807, 93646463]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨744727, 7, []⟩ FT.nil) ⟨745741, 13, [23863711, 1527277567]⟩ FT.nil) ⟨757487, 9, [3029947]⟩ (FT.node FT.nil ⟨762889, 6, [24412447]⟩ FT.nil)) ⟨769907, 4, [3079627]⟩ (FT.node (FT.node FT.nil ⟨770047, 4, []⟩ FT.nil) ⟨780161, 4, [3120643]⟩ (FT.node FT.nil ⟨780287, 9, [199753471]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft46v : ft46.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft47 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨783487, 14, []⟩ FT.nil) ⟨786271, 16, [1610283007]⟩ FT.nil) ⟨786333, 9, [100650623]⟩ (FT.node FT.nil ⟨786431, 13, []⟩ FT.nil)) ⟨803497, 13, []⟩ (FT.node (FT.node FT.nil ⟨807973, 8, []⟩ FT.nil) ⟨808099, 9, [25859167]⟩ (FT.node FT.nil ⟨819493, 9, []⟩ FT.nil))) ⟨833023, 12, [106626943]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨835189, 2, []⟩ FT.nil) ⟨843673, 17, [6749383]⟩ FT.nil) ⟨850351, 14, [108844927]⟩ (FT.node FT.nil ⟨851863, 9, []⟩ FT.nil)) ⟨855241, 5, [6841927]⟩ (FT.node (FT.node FT.nil ⟨857239, 12, [1714477, 438906367]⟩ FT.nil) ⟨902081, 3, [3608323]⟩ (FT.node FT.nil ⟨907121, 3, [3628483]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft47v : ft47.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft48 : FT := FT.node ft46 ⟨783421, 13, [6267367]⟩ ft47
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft48v : ft48.valid = true := by
  simp only [ft48,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft46v⟩,ft47v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft49 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨909127, 3, []⟩ FT.nil) ⟨909151, 10, []⟩ FT.nil) ⟨909201, 2, []⟩ (FT.node FT.nil ⟨909247, 23, [465534463]⟩ FT.nil)) ⟨954913, 12, [122228863, 1955661823]⟩ (FT.node (FT.node FT.nil ⟨962359, 4, []⟩ FT.nil) ⟨962431, 12, [1924861]⟩ (FT.node FT.nil ⟨967867, 14, []⟩ FT.nil))) ⟨967891, 10, [1935781]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨967957, 8, []⟩ FT.nil) ⟨982929, 11, [31453727]⟩ FT.nil) ⟨983109, 13, [31459487]⟩ (FT.node FT.nil ⟨983201, 4, []⟩ FT.nil)) ⟨1008607, 8, [32275423]⟩ (FT.node (FT.node FT.nil ⟨1040257, 14, []⟩ FT.nil) ⟨1048447, 22, [2096893, 8588877823, 137422045183]⟩ (FT.node FT.nil ⟨1048507, 11, [2097013, 536835583]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft49v : ft49.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft50 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1052683, 8, [8421463]⟩ FT.nil) ⟨1056553, 15, []⟩ FT.nil) ⟨1056639, 16, [16906223, 135249791, 4327993343, 34623946751]⟩ (FT.node FT.nil ⟨1118489, 14, []⟩ FT.nil)) ⟨1118613, 8, [17897807]⟩ (FT.node (FT.node FT.nil ⟨1123387, 2, []⟩ FT.nil) ⟨1124923, 8, [8999383]⟩ (FT.node FT.nil ⟨1127263, 15, []⟩ FT.nil))) ⟨1127311, 8, [9018487]⟩ (FT.node (FT.node (FT.node FT.nil ⟨1132447, 2, []⟩ FT.nil) ⟨1167427, 11, []⟩ (FT.node FT.nil ⟨1186561, 8, []⟩ FT.nil)) ⟨1192591, 3, [2385181]⟩ (FT.node (FT.node FT.nil ⟨1193851, 7, []⟩ FT.nil) ⟨1195813, 14, [153064063]⟩ (FT.node FT.nil ⟨1200631, 5, [2401261, 9605047]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft50v : ft50.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft51 : FT := FT.node ft49 ⟨1048573, 20, [2147477503]⟩ ft50
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft51v : ft51.valid = true := by
  simp only [ft51,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft49v⟩,ft50v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft52 : FT := FT.node ft48 ⟨907223, 4, []⟩ ft51
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft52v : ft52.valid = true := by
  simp only [ft52,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft48v⟩,ft51v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft53 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1209529, 10, [2419057, 154819711]⟩ FT.nil) ⟨1209631, 17, [9677047, 38708191, 619331071, 2477324287, 39637188607]⟩ FT.nil) ⟨1211961, 10, [9695687, 155131007]⟩ (FT.node FT.nil ⟨1212213, 9, []⟩ FT.nil)) ⟨1221503, 13, [78176191, 1250819071]⟩ (FT.node (FT.node FT.nil ⟨1221673, 9, []⟩ FT.nil) ⟨1221851, 15, []⟩ (FT.node FT.nil ⟨1221877, 4, []⟩ FT.nil))) ⟨1237441, 5, [2474881]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1255649, 14, []⟩ FT.nil) ⟨1265657, 14, [1296032767]⟩ FT.nil) ⟨1273051, 7, [2546101]⟩ (FT.node FT.nil ⟨1274611, 17, [10196887]⟩ FT.nil)) ⟨1303399, 9, []⟩ (FT.node (FT.node FT.nil ⟨1303473, 3, [5213891]⟩ FT.nil) ⟨1305511, 11, [41776351, 668421631]⟩ (FT.node FT.nil ⟨1305781, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft53v : ft53.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft54 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1463223, 10, [187292543]⟩ FT.nil) ⟨1463387, 2, []⟩ FT.nil) ⟨1491361, 25, [763576831, 195475668991]⟩ (FT.node FT.nil ⟨1514609, 6, []⟩ FT.nil)) ⟨1514761, 12, [12118087]⟩ (FT.node (FT.node FT.nil ⟨1514847, 16, [24819253247]⟩ FT.nil) ⟨1514973, 18, [6059891, 6205329407]⟩ (FT.node FT.nil ⟨1566847, 7, []⟩ FT.nil))) ⟨1568767, 13, [50200543]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1572607, 19, [12882796543]⟩ FT.nil) ⟨1572663, 17, []⟩ FT.nil) ⟨1572861, 18, [3145721, 805304831, 3221219327]⟩ (FT.node FT.nil ⟨1606783, 15, [205668223]⟩ FT.nil)) ⟨1616413, 20, []⟩ (FT.node (FT.node FT.nil ⟨1625443, 20, []⟩ FT.nil) ⟨1653031, 4, []⟩ (FT.node FT.nil ⟨1674241, 15, [3348481, 13393927]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft54v : ft54.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft55 : FT := FT.node ft53 ⟨1398637, 2, [2797273]⟩ ft54
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft55v : ft55.valid = true := by
  simp only [ft55,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft53v⟩,ft54v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft56 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1685503, 6, []⟩ FT.nil) ⟨1687243, 18, [55287578623]⟩ FT.nil) ⟨1700563, 13, [3482753023]⟩ (FT.node FT.nil ⟨1700607, 8, [3401213, 6802427, 27209711]⟩ FT.nil)) ⟨1700693, 7, []⟩ (FT.node (FT.node FT.nil ⟨1700733, 6, [13605863]⟩ FT.nil) ⟨1703923, 11, [13631383]⟩ (FT.node FT.nil ⟨1714477, 7, []⟩ FT.nil))) ⟨1723807, 10, [55161823]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1724533, 8, []⟩ FT.nil) ⟨1804379, 5, []⟩ FT.nil) ⟨1814081, 4, []⟩ (FT.node FT.nil ⟨1818291, 3, []⟩ FT.nil)) ⟨1909723, 8, [15277783]⟩ (FT.node (FT.node FT.nil ⟨1909753, 8, [15278023]⟩ FT.nil) ⟨1924861, 7, [61595551]⟩ (FT.node FT.nil ⟨1935607, 25, [15856492543]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft56v : ft56.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft57 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1935781, 21, [1014906748927]⟩ FT.nil) ⟨1935877, 5, []⟩ FT.nil) ⟨1943539, 10, [15548311]⟩ (FT.node FT.nil ⟨1950887, 2, []⟩ FT.nil)) ⟨1966089, 8, [62914847, 251659391]⟩ (FT.node (FT.node FT.nil ⟨2004187, 12, []⟩ FT.nil) ⟨2019967, 23, [16547569663]⟩ (FT.node FT.nil ⟨2080387, 20, [66572383, 17042530303]⟩ FT.nil))) ⟨2096893, 19, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨2096981, 5, []⟩ FT.nil) ⟨2097013, 7, []⟩ (FT.node FT.nil ⟨2097021, 8, [16776167]⟩ FT.nil)) ⟨2097023, 7, [8388091, 33552367]⟩ (FT.node (FT.node FT.nil ⟨2106613, 2, []⟩ FT.nil) ⟨2113149, 10, [4226297, 270483071]⟩ (FT.node FT.nil ⟨2113471, 19, [16907767, 67631071]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft57v : ft57.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft58 : FT := FT.node ft56 ⟨1935679, 15, [991067647]⟩ ft57
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft58v : ft58.valid = true := by
  simp only [ft58,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft56v⟩,ft57v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft59 : FT := FT.node ft55 ⟨1674271, 16, []⟩ ft58
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft59v : ft59.valid = true := by
  simp only [ft59,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft55v⟩,ft58v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft60 : FT := FT.node ft52 ⟨1202743, 17, [9621943]⟩ ft59
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft60v : ft60.valid = true := by
  simp only [ft60,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft52v⟩,ft59v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft61 : FT := FT.node ft45 ⟨627761, 2, []⟩ ft60
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft61v : ft61.valid = true := by
  simp only [ft61,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft45v⟩,ft60v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft62 : FT := FT.node ft30 ⟨112773, 13, [14434943, 461918207]⟩ ft61
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft62v : ft62.valid = true := by
  simp only [ft62,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft30v⟩,ft61v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft63 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2204569, 4, []⟩ FT.nil) ⟨2204863, 2, []⟩ FT.nil) ⟨2237223, 5, []⟩ (FT.node FT.nil ⟨2249803, 8, []⟩ FT.nil)) ⟨2254481, 14, [144286783]⟩ (FT.node (FT.node FT.nil ⟨2288287, 2, []⟩ FT.nil) ⟨2303659, 4, []⟩ (FT.node FT.nil ⟨2373247, 13, [4746493]⟩ FT.nil))) ⟨2385181, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2401151, 6, []⟩ FT.nil) ⟨2401261, 5, [4802521]⟩ FT.nil) ⟨2405791, 18, [4811581, 1231764991, 19708239871]⟩ (FT.node FT.nil ⟨2419057, 20, [1238557183]⟩ FT.nil)) ⟨2423919, 4, []⟩ (FT.node (FT.node FT.nil ⟨2424297, 4, []⟩ FT.nil) ⟨2443003, 8, [19544023]⟩ (FT.node FT.nil ⟨2443183, 6, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft63v : ft63.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft64 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2443561, 4, []⟩ FT.nil) ⟨2443739, 6, []⟩ FT.nil) ⟨2474881, 4, []⟩ (FT.node FT.nil ⟨2478403, 2, []⟩ FT.nil)) ⟨2530783, 8, [323940223]⟩ (FT.node (FT.node FT.nil ⟨2530813, 8, [323944063]⟩ FT.nil) ⟨2531019, 7, [40496303]⟩ (FT.node FT.nil ⟨2546053, 2, []⟩ FT.nil))) ⟨2546101, 7, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2606801, 7, []⟩ FT.nil) ⟨2606909, 4, []⟩ FT.nil) ⟨2611261, 2, []⟩ (FT.node FT.nil ⟨2611519, 7, [5223037]⟩ FT.nil)) ⟨2680471, 9, [5360941, 21443767, 343100287]⟩ (FT.node (FT.node FT.nil ⟨2759473, 11, []⟩ FT.nil) ⟨2785897, 2, []⟩ (FT.node FT.nil ⟨2796907, 14, [89501023]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft64v : ft64.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft65 : FT := FT.node ft63 ⟨2443303, 7, []⟩ ft64
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft65v : ft65.valid = true := by
  simp only [ft65,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft63v⟩,ft64v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft66 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2903673, 6, [23229383]⟩ FT.nil) ⟨2903871, 2, [5807741]⟩ FT.nil) ⟨2926271, 8, [187281343]⟩ (FT.node FT.nil ⟨2926333, 3, []⟩ FT.nil)) ⟨3006097, 14, [96195103]⟩ (FT.node (FT.node FT.nil ⟨3017951, 2, []⟩ FT.nil) ⟨3029651, 8, []⟩ (FT.node FT.nil ⟨3029947, 11, []⟩ FT.nil))) ⟨3079627, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3120643, 2, []⟩ FT.nil) ⟨3120771, 8, [24966167]⟩ FT.nil) ⟨3121087, 4, []⟩ (FT.node FT.nil ⟨3135487, 2, []⟩ FT.nil)) ⟨3137153, 6, []⟩ (FT.node (FT.node FT.nil ⟨3145327, 9, []⟩ FT.nil) ⟨3145341, 10, [6290681, 402603647]⟩ (FT.node FT.nil ⟨3145719, 8, [6291437]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft66v : ft66.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft67 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3232783, 11, []⟩ FT.nil) ⟨3277933, 14, []⟩ FT.nil) ⟨3277963, 6, []⟩ (FT.node FT.nil ⟨3282319, 2, []⟩ FT.nil)) ⟨3305047, 5, []⟩ (FT.node (FT.node FT.nil ⟨3348481, 16, [1714422271]⟩ FT.nil) ⟨3374769, 2, []⟩ (FT.node FT.nil ⟨3374771, 2, []⟩ FT.nil))) ⟨3400741, 5, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨3401213, 8, [217677631]⟩ FT.nil) ⟨3401311, 3, []⟩ (FT.node FT.nil ⟨3401369, 11, []⟩ FT.nil)) ⟨3401429, 5, []⟩ (FT.node (FT.node FT.nil ⟨3401471, 10, [13605883]⟩ FT.nil) ⟨3402457, 12, []⟩ (FT.node FT.nil ⟨3405823, 7, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft67v : ft67.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft68 : FT := FT.node ft66 ⟨3145721, 10, [201326143]⟩ ft67
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft68v : ft68.valid = true := by
  simp only [ft68,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft66v⟩,ft67v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft69 : FT := FT.node ft65 ⟨2903601, 11, [92915231]⟩ ft68
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft69v : ft69.valid = true := by
  simp only [ft69,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft65v⟩,ft68v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft70 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3421171, 3, []⟩ FT.nil) ⟨3425539, 4, []⟩ FT.nil) ⟨3428881, 9, []⟩ (FT.node FT.nil ⟨3448699, 8, [27589591]⟩ FT.nil)) ⟨3502281, 9, [14009123, 28018247]⟩ (FT.node (FT.node FT.nil ⟨3578369, 6, []⟩ FT.nil) ⟨3608197, 5, []⟩ (FT.node FT.nil ⟨3628381, 4, []⟩ FT.nil))) ⟨3628529, 7, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3628587, 6, []⟩ FT.nil) ⟨3628893, 2, []⟩ FT.nil) ⟨3636991, 19, []⟩ (FT.node FT.nil ⟨3649607, 9, [934299391]⟩ FT.nil)) ⟨3819433, 7, [30555463]⟩ (FT.node (FT.node FT.nil ⟨3871873, 19, []⟩ FT.nil) ⟨3901339, 9, []⟩ (FT.node FT.nil ⟨3901951, 12, [124862431]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft70v : ft70.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft71 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3932437, 10, [2013407743]⟩ FT.nil) ⟨3932767, 2, []⟩ FT.nil) ⟨4193921, 24, []⟩ (FT.node FT.nil ⟨4194271, 24, [33554167, 137437872127]⟩ FT.nil)) ⟨4209917, 5, []⟩ (FT.node (FT.node FT.nil ⟨4210861, 8, [134747551]⟩ FT.nil) ⟨4216021, 17, [134912671, 539650687]⟩ (FT.node FT.nil ⟨4216063, 8, [33728503]⟩ FT.nil))) ⟨4226297, 6, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨4250941, 8, []⟩ FT.nil) ⟨4283893, 8, [34271143, 548338303]⟩ FT.nil) ⟨4403131, 3, [8806261]⟩ (FT.node FT.nil ⟨4499863, 5, [35998903]⟩ FT.nil)) ⟨4534951, 10, []⟩ (FT.node (FT.node FT.nil ⟨4578769, 5, []⟩ FT.nil) ⟨4579327, 12, []⟩ (FT.node FT.nil ⟨4606951, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft71v : ft71.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft72 : FT := FT.node ft70 ⟨3902167, 12, [7804333, 124869343, 1997909503]⟩ ft71
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft72v : ft72.valid = true := by
  simp only [ft72,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft70v⟩,ft71v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft73 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨4800727, 16, []⟩ FT.nil) ⟨4802521, 5, [9605041]⟩ FT.nil) ⟨4807799, 4, []⟩ (FT.node FT.nil ⟨4811263, 22, []⟩ FT.nil)) ⟨4811581, 12, [9623161, 153970591]⟩ (FT.node (FT.node FT.nil ⟨4811647, 25, []⟩ FT.nil) ⟨4826071, 4, []⟩ (FT.node FT.nil ⟨4838161, 10, [9676321, 154821151, 619284607]⟩ FT.nil))) ⟨4848733, 11, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨4849239, 6, []⟩ FT.nil) ⟨4849241, 4, []⟩ FT.nil) ⟨4849627, 12, []⟩ (FT.node FT.nil ⟨4860377, 4, [19441507]⟩ FT.nil)) ⟨4886389, 8, [39091111]⟩ (FT.node (FT.node FT.nil ⟨4886821, 7, [9773641]⟩ FT.nil) ⟨4886839, 6, [156378847]⟩ (FT.node FT.nil ⟨4886863, 8, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft73v : ft73.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft74 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨5061729, 2, [10123457]⟩ FT.nil) ⟨5062591, 5, []⟩ FT.nil) ⟨5092243, 6, []⟩ (FT.node FT.nil ⟨5213969, 8, []⟩ FT.nil)) ⟨5222479, 8, [10444957, 668477311]⟩ (FT.node (FT.node FT.nil ⟨5222737, 13, []⟩ FT.nil) ⟨5223037, 12, []⟩ (FT.node FT.nil ⟨5242903, 17, []⟩ FT.nil))) ⟨5360941, 5, [10721881, 42887527]⟩ (FT.node (FT.node (FT.node FT.nil ⟨5593447, 9, []⟩ FT.nil) ⟨5636053, 15, []⟩ (FT.node FT.nil ⟨5806821, 6, [23227283, 46454567]⟩ FT.nil)) ⟨5807343, 14, [371669951, 11893438463]⟩ (FT.node (FT.node FT.nil ⟨5852563, 7, []⟩ FT.nil) ⟨5852927, 4, []⟩ (FT.node FT.nil ⟨6004003, 10, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft74v : ft74.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft75 : FT := FT.node ft73 ⟨4943761, 3, []⟩ ft74
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft75v : ft75.valid = true := by
  simp only [ft75,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft73v⟩,ft74v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft76 : FT := FT.node ft72 ⟨4746493, 11, [607551103]⟩ ft75
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft76v : ft76.valid = true := by
  simp only [ft76,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft72v⟩,ft75v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft77 : FT := FT.node ft69 ⟨3407443, 5, []⟩ ft76
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft77v : ft77.valid = true := by
  simp only [ft77,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft69v⟩,ft76v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft78 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨6012561, 9, [48100487]⟩ FT.nil) ⟨6036049, 5, []⟩ FT.nil) ⟨6059891, 10, []⟩ (FT.node FT.nil ⟨6059901, 6, []⟩ FT.nil)) ⟨6059903, 8, []⟩ (FT.node (FT.node FT.nil ⟨6152191, 5, [49217527]⟩ FT.nil) ⟨6241161, 9, [12482321, 49929287]⟩ (FT.node FT.nil ⟨6267367, 16, [200555743]⟩ FT.nil))) ⟨6273923, 12, [100382767]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨6290679, 9, [12581357]⟩ FT.nil) ⟨6290681, 10, []⟩ FT.nil) ⟨6291437, 11, [402651967, 6442431487]⟩ (FT.node FT.nil ⟨6464749, 5, []⟩ FT.nil)) ⟨6514687, 7, []⟩ (FT.node (FT.node FT.nil ⟨6555823, 5, []⟩ FT.nil) ⟨6564337, 7, []⟩ (FT.node FT.nil ⟨6612127, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft78v : ft78.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft79 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨6697087, 18, [214306783]⟩ FT.nil) ⟨6749383, 18, [53995063]⟩ FT.nil) ⟨6802427, 13, [108838831]⟩ (FT.node FT.nil ⟨6802841, 3, []⟩ FT.nil)) ⟨6804547, 6, []⟩ (FT.node (FT.node FT.nil ⟨6814873, 6, []⟩ FT.nil) ⟨6815731, 10, [872413567, 3489654271]⟩ (FT.node FT.nil ⟨6841363, 9, []⟩ FT.nil))) ⟨6841927, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨6841951, 7, []⟩ FT.nil) ⟨6842719, 2, []⟩ FT.nil) ⟨6848419, 13, [219149407]⟩ (FT.node FT.nil ⟨6894709, 5, [13789417]⟩ FT.nil)) ⟨6895129, 9, []⟩ (FT.node (FT.node FT.nil ⟨6897031, 13, [882819967]⟩ FT.nil) ⟨7216267, 7, []⟩ (FT.node FT.nil ⟨7217373, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft79v : ft79.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft80 : FT := FT.node ft78 ⟨6629527, 3, [13259053]⟩ ft79
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft80v : ft80.valid = true := by
  simp only [ft80,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft78v⟩,ft79v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft81 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨7257171, 7, [58057367, 232229471]⟩ FT.nil) ⟨7273087, 11, []⟩ FT.nil) ⟨7699423, 7, [61595383]⟩ (FT.node FT.nil ⟨7743643, 4, []⟩ FT.nil)) ⟨7804333, 16, [998954623]⟩ (FT.node (FT.node FT.nil ⟨8068831, 6, []⟩ FT.nil) ⟨8388053, 5, [134208847]⟩ (FT.node FT.nil ⟨8388091, 6, [268418911]⟩ FT.nil))) ⟨8390721, 9, [16781441, 268503071]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨8421463, 9, []⟩ FT.nil) ⟨8453069, 8, []⟩ FT.nil) ⟨8454143, 18, [33816571, 8657042431, 34628169727, 138512678911]⟩ (FT.node FT.nil ⟨8501761, 4, [17003521, 68014087]⟩ FT.nil)) ⟨8567263, 10, [68538103]⟩ (FT.node (FT.node FT.nil ⟨8806261, 2, []⟩ FT.nil) ⟨8984527, 3, [17969053]⟩ (FT.node FT.nil ⟨8999383, 8, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft81v : ft81.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft82 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨9018291, 7, [18036581, 577170623]⟩ FT.nil) ⟨9018367, 12, [288587743]⟩ FT.nil) ⟨9018487, 6, []⟩ (FT.node FT.nil ⟨9070549, 10, [72564391, 290257567]⟩ FT.nil)) ⟨9156979, 6, [293023327]⟩ (FT.node (FT.node FT.nil ⟨9201349, 5, []⟩ FT.nil) ⟨9492991, 14, []⟩ (FT.node FT.nil ⟨9568183, 12, []⟩ FT.nil))) ⟨9601087, 7, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨9605041, 5, [76840327]⟩ FT.nil) ⟨9605047, 3, []⟩ (FT.node FT.nil ⟨9617513, 11, []⟩ FT.nil)) ⟨9621943, 14, []⟩ (FT.node (FT.node FT.nil ⟨9623161, 14, [76985287, 1231764607, 78832934911]⟩ FT.nil) ⟨9623167, 14, [78832984063]⟩ (FT.node FT.nil ⟨9676321, 11, [4954276351]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft82v : ft82.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft83 : FT := FT.node ft81 ⟨9017557, 8, []⟩ ft82
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft83v : ft83.valid = true := by
  simp only [ft83,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft81v⟩,ft82v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft84 : FT := FT.node ft80 ⟨7257071, 2, []⟩ ft83
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft84v : ft84.valid = true := by
  simp only [ft84,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft80v⟩,ft83v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft85 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨9695687, 10, [38782747]⟩ FT.nil) ⟨9696943, 4, []⟩ FT.nil) ⟨9697661, 6, [38790643]⟩ (FT.node FT.nil ⟨9698107, 11, [19396213, 310339423]⟩ FT.nil)) ⟨9698349, 2, [19396697]⟩ (FT.node (FT.node FT.nil ⟨9752291, 3, []⟩ FT.nil) ⟨9770623, 7, []⟩ (FT.node FT.nil ⟨9771007, 3, []⟩ FT.nil))) ⟨9772699, 9, [312726367]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨9773389, 6, []⟩ FT.nil) ⟨9773641, 7, [78189127]⟩ FT.nil) ⟨10046143, 2, []⟩ (FT.node FT.nil ⟨10124287, 10, [5183634943]⟩ FT.nil)) ⟨10184473, 5, []⟩ (FT.node (FT.node FT.nil ⟨10196887, 7, [20393773]⟩ FT.nil) ⟨10346097, 2, [20692193]⟩ (FT.node FT.nil ⟨10426837, 2, [20853673]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft85v : ft85.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft86 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨10444957, 13, []⟩ FT.nil) ⟨10445173, 3, []⟩ FT.nil) ⟨10445461, 5, []⟩ (FT.node FT.nil ⟨10486453, 4, [83891623]⟩ FT.nil)) ⟨10721881, 5, []⟩ (FT.node (FT.node FT.nil ⟨11144107, 7, [22288213]⟩ FT.nil) ⟨11184127, 12, [22368253]⟩ (FT.node FT.nil ⟨11270773, 16, [90166183, 23082543103]⟩ FT.nil))) ⟨11615447, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨11705807, 7, []⟩ FT.nil) ⟨11705853, 4, [46823411]⟩ FT.nil) ⟨12007273, 19, []⟩ (FT.node FT.nil ⟨12118087, 13, []⟩ FT.nil)) ⟨12119441, 9, []⟩ (FT.node (FT.node FT.nil ⟨12482321, 5, []⟩ FT.nil) ⟨12484543, 19, []⟩ (FT.node FT.nil ⟨12534271, 8, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft86v : ft86.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft87 : FT := FT.node ft85 ⟨10438651, 2, [20877301]⟩ ft86
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft87v : ft87.valid = true := by
  simp only [ft87,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft85v⟩,ft86v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft88 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨12581357, 10, []⟩ FT.nil) ⟨12582813, 15, [1610600063, 3221200127]⟩ FT.nil) ⟨12855967, 12, []⟩ (FT.node FT.nil ⟨13028863, 4, []⟩ FT.nil)) ⟨13031881, 7, []⟩ (FT.node (FT.node FT.nil ⟨13111891, 4, [104895127]⟩ FT.nil) ⟨13220191, 3, []⟩ (FT.node FT.nil ⟨13259053, 2, []⟩ FT.nil))) ⟨13393927, 12, [428605663]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨13394431, 9, []⟩ FT.nil) ⟨13481563, 2, []⟩ FT.nil) ⟨13499033, 2, []⟩ (FT.node FT.nil ⟨13500313, 12, [27648641023]⟩ FT.nil)) ⟨13604813, 9, [870708031]⟩ (FT.node (FT.node FT.nil ⟨13604853, 5, [54419411]⟩ FT.nil) ⟨13605863, 4, []⟩ (FT.node FT.nil ⟨13605883, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft88v : ft88.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft89 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨13629811, 4, [109038487]⟩ FT.nil) ⟨13631383, 15, [1744817023]⟩ FT.nil) ⟨13631449, 7, [436206367]⟩ (FT.node FT.nil ⟨13789417, 4, []⟩ FT.nil)) ⟨13795897, 17, [27591793]⟩ (FT.node (FT.node FT.nil ⟨14009123, 9, []⟩ FT.nil) ⟨14011693, 10, [1793496703]⟩ (FT.node FT.nil ⟨14011937, 10, [224190991]⟩ FT.nil))) ⟨14402181, 6, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨14433169, 4, []⟩ FT.nil) ⟨14433789, 14, [461881247]⟩ (FT.node FT.nil ⟨14433791, 11, [57735163, 14780201983]⟩ FT.nil)) ⟨14434743, 3, []⟩ (FT.node (FT.node FT.nil ⟨14434941, 5, [28869881]⟩ FT.nil) ⟨14434943, 8, [230959087, 923836351]⟩ (FT.node FT.nil ⟨14514483, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft89v : ft89.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft90 : FT := FT.node ft88 ⟨13605887, 5, []⟩ ft89
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft90v : ft90.valid = true := by
  simp only [ft90,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft88v⟩,ft89v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft91 : FT := FT.node ft87 ⟨12535807, 3, []⟩ ft90
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft91v : ft91.valid = true := by
  simp only [ft91,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft87v⟩,ft90v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft92 : FT := FT.node ft84 ⟨9677047, 13, []⟩ ft91
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft92v : ft92.valid = true := by
  simp only [ft92,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft84v⟩,ft91v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft93 : FT := FT.node ft77 ⟨6011827, 17, []⟩ ft92
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft93v : ft93.valid = true := by
  simp only [ft93,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft77v⟩,ft92v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft94 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨14515583, 9, []⟩ FT.nil) ⟨15277783, 6, []⟩ FT.nil) ⟨15278023, 5, []⟩ (FT.node FT.nil ⟨15398809, 3, [30797617]⟩ FT.nil)) ⟨15398839, 5, [30797677]⟩ (FT.node (FT.node FT.nil ⟨15485329, 14, [126855815167]⟩ FT.nil) ⟨15545569, 2, []⟩ (FT.node FT.nil ⟨15548311, 5, []⟩ FT.nil))) ⟨15608203, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨15728709, 8, []⟩ FT.nil) ⟨15730217, 10, [4026935551]⟩ FT.nil) ⟨16033453, 6, []⟩ (FT.node FT.nil ⟨16158367, 16, []⟩ FT.nil)) ⟨16646017, 12, [33292033, 8522760703]⟩ (FT.node (FT.node FT.nil ⟨16776167, 7, [1073674687]⟩ FT.nil) ⟨16776191, 10, []⟩ (FT.node FT.nil ⟨16777183, 19, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft94v : ft94.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft95 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨16781441, 9, []⟩ FT.nil) ⟨16842751, 3, []⟩ FT.nil) ⟨16843573, 3, []⟩ (FT.node FT.nil ⟨16905149, 7, [270482383]⟩ FT.nil)) ⟨16906223, 7, []⟩ (FT.node (FT.node FT.nil ⟨16907767, 13, []⟩ FT.nil) ⟨16908159, 7, []⟩ (FT.node FT.nil ⟨17003521, 3, []⟩ FT.nil))) ⟨17137663, 20, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨17897807, 5, []⟩ FT.nil) ⟨17969053, 2, []⟩ FT.nil) ⟨18035481, 8, [36070961, 144283847, 2308541567]⟩ (FT.node FT.nil ⟨18036581, 7, []⟩ FT.nil)) ⟨18652651, 2, []⟩ (FT.node (FT.node FT.nil ⟨18683113, 10, []⟩ FT.nil) ⟨18986881, 4, [151895047]⟩ (FT.node FT.nil ⟨19105861, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft95v : ft95.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft96 : FT := FT.node ft94 ⟨16780341, 6, []⟩ ft95
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft96v : ft96.valid = true := by
  simp only [ft96,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft94v⟩,ft95v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft97 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨19201807, 5, []⟩ FT.nil) ⟨19234643, 8, [76938571, 307754287]⟩ FT.nil) ⟨19396177, 11, [620677663]⟩ (FT.node FT.nil ⟨19396213, 9, []⟩ FT.nil)) ⟨19398619, 10, []⟩ (FT.node (FT.node FT.nil ⟨19441507, 3, []⟩ FT.nil) ⟨19504949, 3, []⟩ (FT.node FT.nil ⟨19515007, 11, []⟩ FT.nil))) ⟨19528609, 3, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨19544023, 6, []⟩ FT.nil) ⟨19544061, 4, [156352487]⟩ FT.nil) ⟨19617581, 2, []⟩ (FT.node FT.nil ⟨19647559, 3, []⟩ FT.nil)) ⟨19769923, 8, []⟩ (FT.node (FT.node FT.nil ⟨20092313, 3, []⟩ FT.nil) ⟨20248049, 4, []⟩ (FT.node FT.nil ⟨20248149, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft97v : ft97.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft98 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨20393773, 11, []⟩ FT.nil) ⟨20393971, 4, []⟩ FT.nil) ⟨20393983, 10, []⟩ (FT.node FT.nil ⟨20853307, 6, [667305823]⟩ FT.nil)) ⟨20888179, 4, []⟩ (FT.node (FT.node FT.nil ⟨20972863, 4, []⟩ FT.nil) ⟨20974153, 9, []⟩ (FT.node FT.nil ⟨21443767, 10, [10979208703]⟩ FT.nil))) ⟨22286809, 3, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨22288201, 3, [44576401]⟩ FT.nil) ⟨22288213, 8, []⟩ (FT.node FT.nil ⟨22368223, 14, [2863132543]⟩ FT.nil)) ⟨22368253, 9, []⟩ (FT.node (FT.node FT.nil ⟨22541503, 11, []⟩ FT.nil) ⟨22544341, 18, []⟩ (FT.node FT.nil ⟨23227283, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft98v : ft98.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft99 : FT := FT.node ft97 ⟨20250367, 3, []⟩ ft98
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft99v : ft99.valid = true := by
  simp only [ft99,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft97v⟩,ft98v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft100 : FT := FT.node ft96 ⟨19134103, 10, [2449165183]⟩ ft99
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft100v : ft100.valid = true := by
  simp only [ft100,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft96v⟩,ft99v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft101 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨23229383, 3, []⟩ FT.nil) ⟨23411711, 9, []⟩ FT.nil) ⟨23863711, 6, []⟩ (FT.node FT.nil ⟨24237509, 13, []⟩ FT.nil)) ⟨24239249, 8, []⟩ (FT.node (FT.node FT.nil ⟨24376507, 9, []⟩ FT.nil) ⟨24568081, 11, [49136161]⟩ (FT.node FT.nil ⟨24966167, 6, [399458671]⟩ FT.nil))) ⟨25034561, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨25083391, 4, []⟩ FT.nil) ⟨25100287, 14, [50200573]⟩ FT.nil) ⟨25161727, 24, []⟩ (FT.node FT.nil ⟨25859167, 5, [51718333]⟩ FT.nil)) ⟨25863259, 6, []⟩ (FT.node (FT.node FT.nil ⟨26062171, 3, [52124341]⟩ FT.nil) ⟨26726911, 2, []⟩ (FT.node FT.nil ⟨26788351, 17, [3428908927, 13715635711]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft101v : ft101.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft102 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨26997433, 9, []⟩ FT.nil) ⟨27207347, 10, [108829387, 1741270207, 6965080831]⟩ FT.nil) ⟨27209711, 5, []⟩ (FT.node FT.nil ⟨27211647, 6, []⟩ FT.nil)) ⟨27219583, 2, []⟩ (FT.node (FT.node FT.nil ⟨27241603, 2, []⟩ FT.nil) ⟨27257983, 14, [55824349183]⟩ (FT.node FT.nil ⟨27259609, 14, [13956919807]⟩ FT.nil))) ⟨27363883, 4, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨27404033, 2, []⟩ FT.nil) ⟨27589591, 5, []⟩ FT.nil) ⟨27591427, 5, []⟩ (FT.node FT.nil ⟨27591793, 13, []⟩ FT.nil)) ⟨28018247, 8, [448291951]⟩ (FT.node (FT.node FT.nil ⟨28869483, 3, []⟩ FT.nil) ⟨28869881, 5, []⟩ (FT.node FT.nil ⟨29024929, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft102v : ft102.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft103 : FT := FT.node ft101 ⟨26789761, 6, []⟩ ft102
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft103v : ft103.valid = true := by
  simp only [ft103,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft101v⟩,ft102v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft104 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨29092351, 6, [930955231]⟩ FT.nil) ⟨29196473, 3, []⟩ FT.nil) ⟨30555463, 5, []⟩ (FT.node FT.nil ⟨30557089, 2, [61114177]⟩ FT.nil)) ⟨30797617, 2, []⟩ (FT.node (FT.node FT.nil ⟨30797677, 4, []⟩ FT.nil) ⟨30971617, 8, []⟩ (FT.node FT.nil ⟨31215487, 8, []⟩ FT.nil))) ⟨31216393, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨31453727, 6, [125814907]⟩ FT.nil) ⟨31457381, 3, []⟩ FT.nil) ⟨31459359, 2, []⟩ (FT.node FT.nil ⟨31459487, 9, [125837947, 503351791]⟩ FT.nil)) ⟨32066863, 5, []⟩ (FT.node (FT.node FT.nil ⟨32275423, 4, []⟩ FT.nil) ⟨32319487, 16, []⟩ (FT.node FT.nil ⟨33288097, 9, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft104v : ft104.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft105 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨33544129, 8, [67088257]⟩ FT.nil) ⟨33548287, 18, []⟩ FT.nil) ⟨33552341, 3, []⟩ (FT.node FT.nil ⟨33552367, 4, []⟩ FT.nil)) ⟨33552381, 4, []⟩ (FT.node (FT.node FT.nil ⟨33554167, 15, [1073733343]⟩ FT.nil) ⟨33687103, 4, [269496823]⟩ (FT.node FT.nil ⟨33728503, 5, []⟩ FT.nil))) ⟨33809653, 11, [270477223]⟩ (FT.node (FT.node (FT.node FT.nil ⟨33812319, 3, []⟩ FT.nil) ⟨33816511, 7, [1082128351]⟩ (FT.node FT.nil ⟨33816533, 7, []⟩ FT.nil)) ⟨33816571, 13, []⟩ (FT.node (FT.node FT.nil ⟨34271143, 9, []⟩ FT.nil) ⟨35998903, 3, []⟩ (FT.node FT.nil ⟨36070961, 15, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft105v : ft105.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft106 : FT := FT.node ft104 ⟨33292033, 10, []⟩ ft105
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft106v : ft106.valid = true := by
  simp only [ft106,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft104v⟩,ft105v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft107 : FT := FT.node ft103 ⟨29028963, 2, []⟩ ft106
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft107v : ft107.valid = true := by
  simp only [ft107,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft103v⟩,ft106v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft108 : FT := FT.node ft100 ⟨23229281, 5, []⟩ ft107
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft108v : ft108.valid = true := by
  simp only [ft108,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft100v⟩,ft107v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft109 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨36077567, 15, []⟩ FT.nil) ⟨36277939, 8, [72555877, 290223511, 1160894047]⟩ FT.nil) ⟨36630109, 3, []⟩ (FT.node FT.nil ⟨36811993, 11, [4711935103]⟩ FT.nil)) ⟨38268133, 4, []⟩ (FT.node (FT.node FT.nil ⟨38272951, 7, [1224734431]⟩ FT.nil) ⟨38273023, 14, []⟩ (FT.node FT.nil ⟨38405713, 5, []⟩ FT.nil))) ⟨38489509, 5, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨38708191, 14, []⟩ FT.nil) ⟨38790643, 4, []⟩ FT.nil) ⟨38792539, 9, [77585077]⟩ (FT.node FT.nil ⟨38797201, 10, [310377607, 4966041727]⟩ FT.nil)) ⟨39091111, 9, [312728887]⟩ (FT.node (FT.node FT.nil ⟨39093493, 4, []⟩ FT.nil) ⟨39097621, 6, [312780967]⟩ (FT.node FT.nil ⟨40184831, 5, [160739323]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft109v : ft109.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft110 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨40496303, 3, []⟩ FT.nil) ⟨40500939, 4, []⟩ FT.nil) ⟨41384093, 9, []⟩ (FT.node FT.nil ⟨41610661, 5, [83221321]⟩ FT.nil)) ⟨41618281, 7, [332946247, 1331784991]⟩ (FT.node (FT.node FT.nil ⟨41619313, 4, []⟩ FT.nil) ⟨41622151, 2, []⟩ (FT.node FT.nil ⟨41708449, 4, []⟩ FT.nil))) ⟨41710507, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨41776351, 9, [83552701]⟩ FT.nil) ⟨41779711, 3, []⟩ FT.nil) ⟨41780863, 6, []⟩ (FT.node FT.nil ⟨41945983, 16, [335567863]⟩ FT.nil)) ⟨42887527, 3, []⟩ (FT.node (FT.node FT.nil ⟨44517289, 3, [89034577]⟩ FT.nil) ⟨44576401, 2, []⟩ (FT.node FT.nil ⟨44731051, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft110v : ft110.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft111 : FT := FT.node ft109 ⟨40493729, 8, [647899663]⟩ ft110
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft111v : ft111.valid = true := by
  simp only [ft111,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft109v⟩,ft110v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft112 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨45083263, 24, []⟩ FT.nil) ⟨45088639, 14, []⟩ FT.nil) ⟨46454567, 3, [185818267]⟩ (FT.node FT.nil ⟨46459013, 8, [2973376831]⟩ FT.nil)) ⟨46823411, 2, []⟩ (FT.node (FT.node FT.nil ⟨48095027, 8, []⟩ FT.nil) ⟨48100121, 5, []⟩ (FT.node FT.nil ⟨48100487, 10, [12313724671]⟩ FT.nil))) ⟨48103057, 20, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨48275473, 10, [6179260543]⟩ FT.nil) ⟨48472309, 9, []⟩ FT.nil) ⟨48474373, 2, []⟩ (FT.node FT.nil ⟨48475101, 5, []⟩ FT.nil)) ⟨49136161, 12, [1572357151]⟩ (FT.node (FT.node FT.nil ⟨49209343, 5, []⟩ FT.nil) ⟨49217527, 3, [98435053]⟩ (FT.node FT.nil ⟨49929161, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft112v : ft112.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft113 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨49938051, 7, [3196035263]⟩ FT.nil) ⟨49938431, 13, []⟩ FT.nil) ⟨50138623, 11, []⟩ (FT.node FT.nil ⟨50200193, 5, [200800771]⟩ FT.nil)) ⟨50200543, 15, []⟩ (FT.node (FT.node FT.nil ⟨50200573, 17, []⟩ FT.nil) ⟨50317313, 12, []⟩ (FT.node FT.nil ⟨50331549, 6, [100663097]⟩ FT.nil))) ⟨51717949, 2, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨51718333, 4, []⟩ FT.nil) ⟨52009747, 4, [104019493]⟩ (FT.node FT.nil ⟨52014073, 13, [416112583]⟩ FT.nil)) ⟨52014133, 9, []⟩ (FT.node (FT.node FT.nil ⟨52124341, 2, []⟩ FT.nil) ⟨52446883, 2, []⟩ (FT.node FT.nil ⟨53992907, 8, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft113v : ft113.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft114 : FT := FT.node ft112 ⟨49929287, 11, [3195474367]⟩ ft113
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft114v : ft114.valid = true := by
  simp only [ft114,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft112v⟩,ft113v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft115 : FT := FT.node ft111 ⟨45083221, 15, []⟩ ft114
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft115v : ft115.valid = true := by
  simp only [ft115,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft111v⟩,ft114v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft116 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨53995063, 15, []⟩ FT.nil) ⟨54001561, 9, [108003121]⟩ FT.nil) ⟨54001663, 23, [28312423890943]⟩ (FT.node FT.nil ⟨54412543, 4, [435300343]⟩ FT.nil)) ⟨54419411, 3, [217677643]⟩ (FT.node (FT.node FT.nil ⟨54422527, 3, []⟩ FT.nil) ⟨54423251, 9, []⟩ (FT.node FT.nil ⟨54423449, 2, []⟩ FT.nil))) ⟨54439093, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨54525523, 13, [436204183]⟩ FT.nil) ⟨54808273, 11, []⟩ FT.nil) ⟨54867601, 6, [1755763231]⟩ (FT.node FT.nil ⟨55161823, 5, []⟩ FT.nil)) ⟨55175881, 10, []⟩ (FT.node (FT.node FT.nil ⟨55180357, 8, []⟩ FT.nil) ⟨56046157, 3, [112092313]⟩ (FT.node FT.nil ⟨57735163, 6, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft116v : ft116.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft117 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨58057367, 5, []⟩ FT.nil) ⟨58060867, 2, []⟩ FT.nil) ⟨58392563, 6, [233570251]⟩ (FT.node FT.nil ⟨61595383, 5, []⟩ FT.nil)) ⟨61595551, 2, []⟩ (FT.node (FT.node FT.nil ⟨61943107, 2, []⟩ FT.nil) ⟨61946917, 8, []⟩ (FT.node FT.nil ⟨61948027, 7, []⟩ FT.nil))) ⟨62432773, 2, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨62914847, 3, []⟩ FT.nil) ⟨64128523, 9, []⟩ (FT.node FT.nil ⟨64133857, 4, []⟩ FT.nil)) ⟨66572383, 9, []⟩ (FT.node (FT.node FT.nil ⟨66576067, 8, [2130434143]⟩ FT.nil) ⟨66584449, 20, []⟩ (FT.node FT.nil ⟨67088257, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft117v : ft117.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft118 : FT := FT.node ft116 ⟨58045649, 4, []⟩ ft117
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft118v : ft118.valid = true := by
  simp only [ft118,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft116v⟩,ft117v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft119 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨67104759, 4, []⟩ FT.nil) ⟨67108351, 17, [536866807, 2199006445567]⟩ FT.nil) ⟨67456981, 6, []⟩ (FT.node FT.nil ⟨67622101, 7, [135244201]⟩ FT.nil)) ⟨67624509, 3, []⟩ (FT.node (FT.node FT.nil ⟨67631071, 11, [541048567, 2164194271]⟩ FT.nil) ⟨67633023, 4, [270532091]⟩ (FT.node FT.nil ⟨68538103, 7, []⟩ FT.nil))) ⟨68550133, 7, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨70006351, 8, [140012701]⟩ FT.nil) ⟨70540201, 7, []⟩ FT.nil) ⟨71868451, 12, [36796646911]⟩ (FT.node FT.nil ⟨71992363, 7, []⟩ FT.nil)) ⟨71993653, 4, []⟩ (FT.node (FT.node FT.nil ⟨71997697, 2, []⟩ FT.nil) ⟨72138137, 5, []⟩ (FT.node FT.nil ⟨72147967, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft119v : ft119.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft120 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨72564391, 9, [2322060511]⟩ FT.nil) ⟨73268689, 2, []⟩ FT.nil) ⟨73269247, 6, [146538493]⟩ (FT.node FT.nil ⟨73710811, 2, [147421621]⟩ FT.nil)) ⟨76528513, 4, [612228103]⟩ (FT.node (FT.node FT.nil ⟨76536631, 8, []⟩ FT.nil) ⟨76545829, 8, [612366631]⟩ (FT.node FT.nil ⟨76811323, 7, []⟩ FT.nil))) ⟨76836913, 8, [614695303, 9835124863]⟩ (FT.node (FT.node (FT.node FT.nil ⟨76840327, 2, []⟩ FT.nil) ⟨76938571, 9, [615508567, 2462034271]⟩ (FT.node FT.nil ⟨76970827, 4, []⟩ FT.nil)) ⟨76985287, 10, []⟩ (FT.node (FT.node FT.nil ⟨77416081, 13, [2477314591]⟩ FT.nil) ⟨77585041, 8, []⟩ (FT.node FT.nil ⟨77585077, 6, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft120v : ft120.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft121 : FT := FT.node ft119 ⟨72555877, 7, []⟩ ft120
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft121v : ft121.valid = true := by
  simp only [ft121,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft119v⟩,ft120v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft122 : FT := FT.node ft118 ⟨67104669, 4, [134209337]⟩ ft121
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft122v : ft122.valid = true := by
  simp only [ft122,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft118v⟩,ft121v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft123 : FT := FT.node ft115 ⟨53994763, 13, []⟩ ft122
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft123v : ft123.valid = true := by
  simp only [ft123,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft115v⟩,ft122v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft124 : FT := FT.node ft108 ⟨36074431, 17, [295521738751]⟩ ft123
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft124v : ft124.valid = true := by
  simp only [ft124,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft108v⟩,ft123v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft125 : FT := FT.node ft93 ⟨14515217, 4, [58060867]⟩ ft124
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft125v : ft125.valid = true := by
  simp only [ft125,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft93v⟩,ft124v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft126 : FT := FT.node ft62 ⟨2125471, 9, [4250941, 272060287]⟩ ft125
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft126v : ft126.valid = true := by
  simp only [ft126,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft62v⟩,ft125v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft127 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨78052039, 2, [156104077]⟩ FT.nil) ⟨78161407, 12, [156322813]⟩ FT.nil) ⟨78176191, 3, [156352381]⟩ (FT.node FT.nil ⟨78189127, 5, []⟩ FT.nil)) ⟨78189823, 2, []⟩ (FT.node (FT.node FT.nil ⟨78190069, 3, [156380137]⟩ FT.nil) ⟨78190591, 7, []⟩ (FT.node FT.nil ⟨78198427, 5, []⟩ FT.nil))) ⟨80369283, 3, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨80985913, 3, []⟩ FT.nil) ⟨81002393, 2, []⟩ FT.nil) ⟨81475771, 6, []⟩ (FT.node FT.nil ⟨81560999, 3, []⟩ FT.nil)) ⟨83221321, 5, []⟩ (FT.node (FT.node FT.nil ⟨83231101, 4, []⟩ FT.nil) ⟨83238583, 15, []⟩ (FT.node FT.nil ⟨83552701, 6, [167105401]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft127v : ft127.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft128 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨89029447, 8, []⟩ FT.nil) ⟨89034577, 2, []⟩ FT.nil) ⟨89141113, 6, []⟩ (FT.node FT.nil ⟨89456641, 6, [178913281]⟩ FT.nil)) ⟨89500657, 3, []⟩ (FT.node (FT.node FT.nil ⟨89501023, 7, []⟩ FT.nil) ⟨90166183, 12, [721329463]⟩ (FT.node FT.nil ⟨90166399, 13, []⟩ FT.nil))) ⟨92914851, 2, [185829701]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨92915231, 6, []⟩ FT.nil) ⟨93646461, 3, []⟩ FT.nil) ⟨93646463, 3, []⟩ (FT.node FT.nil ⟨96075043, 7, []⟩ FT.nil)) ⟨96186913, 12, []⟩ (FT.node (FT.node FT.nil ⟨96194737, 8, []⟩ FT.nil) ⟨96195103, 13, []⟩ (FT.node FT.nil ⟨96200849, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft128v : ft128.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft129 : FT := FT.node ft127 ⟨88302769, 2, []⟩ ft128
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft129v : ft129.valid = true := by
  simp only [ft129,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft127v⟩,ft128v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft130 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨96942683, 9, [24817326847]⟩ FT.nil) ⟨96958461, 7, []⟩ FT.nil) ⟨98435053, 2, []⟩ (FT.node FT.nil ⟨99876099, 7, []⟩ FT.nil)) ⟨99876737, 2, []⟩ (FT.node (FT.node FT.nil ⟨100266031, 3, []⟩ FT.nil) ⟨100268101, 5, []⟩ (FT.node FT.nil ⟨100278271, 4, []⟩ FT.nil))) ⟨100382767, 12, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨100644861, 14, [6441271103]⟩ FT.nil) ⟨100646911, 17, [12882804607]⟩ FT.nil) ⟨100650623, 2, []⟩ (FT.node FT.nil ⟨100662501, 4, [201325001, 805300007]⟩ FT.nil)) ⟨100663097, 6, []⟩ (FT.node (FT.node FT.nil ⟨102821623, 3, []⟩ FT.nil) ⟨103449013, 8, []⟩ (FT.node FT.nil ⟨104019451, 7, [3328622431]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft130v : ft130.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft131 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨104894803, 2, []⟩ FT.nil) ⟨106626943, 7, [853015543]⟩ FT.nil) ⟨107981953, 5, []⟩ (FT.node FT.nil ⟨107990041, 15, [13822725247]⟩ FT.nil)) ⟨108003019, 10, []⟩ (FT.node (FT.node FT.nil ⟨108003121, 10, [55297597951]⟩ FT.nil) ⟨108823669, 2, []⟩ (FT.node FT.nil ⟨108829387, 15, [217658773]⟩ FT.nil))) ⟨108838831, 5, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨108844543, 5, [870756343]⟩ FT.nil) ⟨108844927, 5, []⟩ (FT.node FT.nil ⟨109051903, 16, [3573412757503]⟩ FT.nil)) ⟨109714849, 6, [219429697, 3510875167]⟩ (FT.node (FT.node FT.nil ⟨110323189, 4, []⟩ FT.nil) ⟨110348971, 3, [220697941]⟩ (FT.node FT.nil ⟨112092313, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft131v : ft131.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft132 : FT := FT.node ft130 ⟨104019493, 4, []⟩ ft131
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft132v : ft132.valid = true := by
  simp only [ft132,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft130v⟩,ft131v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft133 : FT := FT.node ft129 ⟨96934609, 4, []⟩ ft132
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft133v : ft133.valid = true := by
  simp only [ft133,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft129v⟩,ft132v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft134 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨116103041, 9, [464412163]⟩ FT.nil) ⟨116108089, 6, []⟩ FT.nil) ⟨116115497, 12, [1857847951]⟩ (FT.node FT.nil ⟨119617537, 2, []⟩ FT.nil)) ⟨120244981, 4, [240489961]⟩ (FT.node (FT.node FT.nil ⟨120267001, 9, []⟩ FT.nil) ⟨122221783, 5, []⟩ (FT.node FT.nil ⟨122228863, 5, []⟩ FT.nil))) ⟨123168739, 5, [246337477]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨123168769, 3, []⟩ FT.nil) ⟨123880651, 6, [991045207]⟩ FT.nil) ⟨123882529, 3, [247765057]⟩ (FT.node FT.nil ⟨123893797, 7, []⟩ FT.nil)) ⟨124381183, 2, []⟩ (FT.node (FT.node FT.nil ⟨124386379, 4, []⟩ FT.nil) ⟨124831983, 3, [499327931]⟩ (FT.node FT.nil ⟨124839031, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft134v : ft134.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft135 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨124854271, 8, [3995336671]⟩ FT.nil) ⟨124854843, 5, []⟩ FT.nil) ⟨124862431, 4, [249724861]⟩ (FT.node FT.nil ⟨124869343, 6, []⟩ FT.nil)) ⟨125814809, 6, []⟩ (FT.node (FT.node FT.nil ⟨125814907, 5, [251629813]⟩ FT.nil) ⟨125829653, 2, []⟩ (FT.node FT.nil ⟨125837947, 6, []⟩ FT.nil))) ⟨125837949, 14, [1006703591, 4026814367, 515432239103]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨129262171, 7, []⟩ FT.nil) ⟨133152769, 9, [4260888607]⟩ FT.nil) ⟨133168771, 5, []⟩ (FT.node FT.nil ⟨134208511, 4, [268417021]⟩ FT.nil)) ⟨134209337, 4, []⟩ (FT.node (FT.node FT.nil ⟨134747551, 4, []⟩ FT.nil) ⟨134912671, 5, []⟩ (FT.node FT.nil ⟨135244201, 9, [270488401, 4327814431]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft135v : ft135.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft136 : FT := FT.node ft134 ⟨124839601, 10, [249679201, 3994867231]⟩ ft135
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft136v : ft136.valid = true := by
  simp only [ft136,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft134v⟩,ft135v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft137 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨135249789, 3, []⟩ FT.nil) ⟨135249791, 3, []⟩ FT.nil) ⟨135265917, 2, []⟩ (FT.node FT.nil ⟨135266003, 4, []⟩ FT.nil)) ⟨136030207, 9, []⟩ (FT.node (FT.node FT.nil ⟨137084053, 6, []⟩ FT.nil) ⟨140012701, 3, []⟩ (FT.node FT.nil ⟨143182847, 6, [572731387]⟩ FT.nil))) ⟨144283847, 6, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨144286783, 12, [295499331583]⟩ FT.nil) ⟨144309171, 5, []⟩ FT.nil) ⟨146538493, 6, []⟩ (FT.node FT.nil ⟨148263229, 3, [296526457]⟩ FT.nil)) ⟨148294057, 2, []⟩ (FT.node (FT.node FT.nil ⟨151868251, 6, []⟩ FT.nil) ⟨151869331, 2, []⟩ (FT.node FT.nil ⟨151887871, 2, [303775741]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft137v : ft137.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft138 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨153064063, 10, [1224512503, 19592200063]⟩ FT.nil) ⟨153073189, 5, []⟩ FT.nil) ⟨153661273, 2, []⟩ (FT.node FT.nil ⟨153664321, 3, []⟩ FT.nil)) ⟨153933463, 13, [315255732223]⟩ (FT.node (FT.node FT.nil ⟨153970591, 6, [1231764727]⟩ FT.nil) ⟨153976831, 13, []⟩ (FT.node FT.nil ⟨154807969, 10, [309615937]⟩ FT.nil))) ⟨154819711, 3, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨154821151, 10, [19817107327]⟩ FT.nil) ⟨155131007, 3, [620524027]⟩ (FT.node FT.nil ⟨155170303, 9, [19861798783]⟩ FT.nil)) ⟨155175077, 3, [620700307]⟩ (FT.node (FT.node FT.nil ⟨155188027, 7, []⟩ FT.nil) ⟨156094549, 6, [1248756391]⟩ (FT.node FT.nil ⟨156322813, 8, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft138v : ft138.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft139 : FT := FT.node ft137 ⟨153047683, 4, []⟩ ft138
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft139v : ft139.valid = true := by
  simp only [ft139,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft137v⟩,ft138v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft140 : FT := FT.node ft136 ⟨135249061, 2, [270498121]⟩ ft139
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft140v : ft140.valid = true := by
  simp only [ft140,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft136v⟩,ft139v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft141 : FT := FT.node ft133 ⟨116102681, 9, []⟩ ft140
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft141v : ft141.valid = true := by
  simp only [ft141,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft133v⟩,ft140v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft142 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨156380137, 3, []⟩ FT.nil) ⟨156390613, 14, []⟩ FT.nil) ⟨160738439, 2, []⟩ (FT.node FT.nil ⟨160739323, 4, []⟩ FT.nil)) ⟨161978521, 5, [1295828167]⟩ (FT.node (FT.node FT.nil ⟨161985189, 3, []⟩ FT.nil) ⟨162004989, 4, [324009977, 1296039911]⟩ (FT.node FT.nil ⟨166490539, 14, []⟩ FT.nil))) ⟨167105401, 6, [334210801]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨167127571, 4, []⟩ FT.nil) ⟨167783893, 2, []⟩ FT.nil) ⟨178913281, 6, []⟩ (FT.node FT.nil ⟨178975063, 18, []⟩ FT.nil)) ⟨179000947, 3, []⟩ (FT.node (FT.node FT.nil ⟨180353653, 14, []⟩ FT.nil) ⟨185812313, 3, []⟩ (FT.node FT.nil ⟨185835271, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft142v : ft142.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft143 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨187292543, 3, []⟩ FT.nil) ⟨192362083, 7, [1538896663]⟩ FT.nil) ⟨192389107, 6, []⟩ (FT.node FT.nil ⟨192413329, 13, [384826657]⟩ FT.nil)) ⟨193916561, 4, []⟩ (FT.node (FT.node FT.nil ⟨199717149, 6, [399434297]⟩ FT.nil) ⟨199753347, 2, []⟩ (FT.node FT.nil ⟨200548351, 3, []⟩ FT.nil))) ⟨200555743, 9, [1604445943]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨200800771, 3, []⟩ FT.nil) ⟨201325001, 3, [805300003]⟩ FT.nil) ⟨201325053, 13, [805300211, 824627417087]⟩ (FT.node FT.nil ⟨201326143, 4, []⟩ FT.nil)) ⟨205630693, 4, []⟩ (FT.node (FT.node FT.nil ⟨205668223, 6, []⟩ FT.nil) ⟨205695487, 13, []⟩ (FT.node FT.nil ⟨205709311, 5, [1645674487]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft143v : ft143.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft144 : FT := FT.node ft142 ⟨187281343, 2, []⟩ ft143
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft144v : ft144.valid = true := by
  simp only [ft144,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft142v⟩,ft143v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft145 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨206897983, 4, []⟩ FT.nil) ⟨206900821, 15, []⟩ FT.nil) ⟨208040923, 2, []⟩ (FT.node FT.nil ⟨208056337, 7, []⟩ FT.nil)) ⟨208056601, 6, [6657811231]⟩ (FT.node (FT.node FT.nil ⟨208533961, 6, [6673086751]⟩ FT.nil) ⟨210058771, 7, [420117541, 1680470167]⟩ (FT.node FT.nil ⟨214279861, 11, [428559721]⟩ FT.nil))) ⟨214306783, 8, [27431268223]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨215950723, 5, []⟩ FT.nil) ⟨215979979, 3, []⟩ FT.nil) ⟨217658773, 6, []⟩ (FT.node FT.nil ⟨217677631, 2, []⟩ FT.nil)) ⟨217687513, 8, [27864001663]⟩ (FT.node (FT.node FT.nil ⟨217693173, 4, [1741545383]⟩ FT.nil) ⟨218103379, 12, [1744827031]⟩ (FT.node FT.nil ⟨219149407, 11, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft145v : ft145.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft146 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨220697941, 2, []⟩ FT.nil) ⟨224190991, 7, [448381981]⟩ FT.nil) ⟨224200667, 3, [896802667]⟩ (FT.node FT.nil ⟨230912481, 2, []⟩ FT.nil)) ⟨230921513, 6, []⟩ (FT.node (FT.node FT.nil ⟨230939647, 7, []⟩ FT.nil) ⟨230959087, 4, [461918173]⟩ (FT.node FT.nil ⟨232211543, 7, []⟩ FT.nil))) ⟨232229471, 3, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨232248243, 2, []⟩ FT.nil) ⟨232249343, 2, []⟩ (FT.node FT.nil ⟨232724867, 4, []⟩ FT.nil)) ⟨233570251, 4, []⟩ (FT.node (FT.node FT.nil ⟨240489961, 2, []⟩ FT.nil) ⟨240518221, 3, []⟩ (FT.node FT.nil ⟨244444441, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft146v : ft146.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft147 : FT := FT.node ft145 ⟨219429697, 5, []⟩ ft146
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft147v : ft147.valid = true := by
  simp only [ft147,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft145v⟩,ft146v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft148 : FT := FT.node ft144 ⟨206884309, 9, [26481191551]⟩ ft147
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft148v : ft148.valid = true := by
  simp only [ft148,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft144v⟩,ft147v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft149 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨247748119, 2, []⟩ FT.nil) ⟨247765057, 2, []⟩ FT.nil) ⟨247796473, 2, []⟩ (FT.node FT.nil ⟨248735743, 6, []⟩ FT.nil)) ⟨249663963, 2, []⟩ (FT.node (FT.node FT.nil ⟨249679201, 6, []⟩ FT.nil) ⟨249715749, 9, [499431497]⟩ (FT.node FT.nil ⟨249723391, 5, [499446781]⟩ FT.nil))) ⟨249724861, 3, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨250050359, 3, []⟩ FT.nil) ⟨251629813, 5, []⟩ FT.nil) ⟨256535569, 2, [513071137]⟩ (FT.node FT.nil ⟨256535809, 6, []⟩ FT.nil)) ⟨258508561, 12, [517017121]⟩ (FT.node (FT.node FT.nil ⟨266305411, 2, [532610821]⟩ FT.nil) ⟨268369923, 3, [1073479691]⟩ (FT.node FT.nil ⟨268410817, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft149v : ft149.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft150 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨268503069, 4, []⟩ FT.nil) ⟨268503071, 6, []⟩ FT.nil) ⟨269496781, 3, []⟩ (FT.node FT.nil ⟨270477223, 14, []⟩ FT.nil)) ⟨270482383, 3, []⟩ (FT.node (FT.node FT.nil ⟨270483071, 3, []⟩ FT.nil) ⟨270488401, 12, [8655628831]⟩ (FT.node FT.nil ⟨270499197, 2, []⟩ FT.nil))) ⟨270499283, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨270531791, 4, []⟩ FT.nil) ⟨270532091, 2, []⟩ FT.nil) ⟨272060287, 2, []⟩ (FT.node FT.nil ⟨274167583, 5, []⟩ FT.nil)) ⟨274202101, 5, []⟩ (FT.node (FT.node FT.nil ⟨287974741, 13, [575949481]⟩ FT.nil) ⟨288537253, 2, []⟩ (FT.node FT.nil ⟨288560739, 8, [2308485911, 9233943647]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft150v : ft150.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft151 : FT := FT.node ft149 ⟨268417021, 4, []⟩ ft150
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft151v : ft151.valid = true := by
  simp only [ft151,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft149v⟩,ft150v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft152 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨288587743, 10, []⟩ FT.nil) ⟨290223469, 5, []⟩ FT.nil) ⟨290223511, 6, []⟩ (FT.node FT.nil ⟨290236927, 11, []⟩ FT.nil)) ⟨290257567, 7, [9288242143]⟩ (FT.node (FT.node FT.nil ⟨290258431, 12, [37153079167]⟩ FT.nil) ⟨293076433, 4, []⟩ (FT.node FT.nil ⟨294482017, 7, []⟩ FT.nil))) ⟨296526457, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨303792127, 7, []⟩ FT.nil) ⟨306151423, 16, []⟩ FT.nil) ⟨306181783, 6, []⟩ (FT.node FT.nil ⟨307754287, 4, []⟩ FT.nil)) ⟨307907881, 5, []⟩ (FT.node (FT.node FT.nil ⟨307945471, 21, [39417020287, 40363028774911]⟩ FT.nil) ⟨309615937, 8, []⟩ (FT.node FT.nil ⟨309627991, 6, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft152v : ft152.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft153 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨310377607, 7, []⟩ FT.nil) ⟨312078817, 5, []⟩ FT.nil) ⟨312246271, 10, [39967522687]⟩ (FT.node FT.nil ⟨312625897, 2, []⟩ FT.nil)) ⟨312645631, 5, []⟩ (FT.node (FT.node FT.nil ⟨312670207, 9, []⟩ FT.nil) ⟨312726367, 5, [625452733]⟩ (FT.node FT.nil ⟨312728887, 10, []⟩ FT.nil))) ⟨312742741, 2, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨312762367, 9, []⟩ FT.nil) ⟨312780967, 3, []⟩ (FT.node FT.nil ⟨314292247, 5, []⟩ FT.nil)) ⟨323944447, 3, []⟩ (FT.node (FT.node FT.nil ⟨323962241, 10, []⟩ FT.nil) ⟨324009977, 3, []⟩ (FT.node FT.nil ⟨326303731, 9, [2610429847, 10441719391]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft153v : ft153.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft154 : FT := FT.node ft152 ⟨310339423, 7, []⟩ ft153
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft154v : ft154.valid = true := by
  simp only [ft154,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft152v⟩,ft153v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft155 : FT := FT.node ft151 ⟨288585309, 2, []⟩ ft154
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft155v : ft155.valid = true := by
  simp only [ft155,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft151v⟩,ft154v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft156 : FT := FT.node ft148 ⟨246337477, 4, [492674953]⟩ ft155
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft156v : ft156.valid = true := by
  simp only [ft156,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft148v⟩,ft155v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft157 : FT := FT.node ft141 ⟨156352381, 2, []⟩ ft156
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft157v : ft157.valid = true := by
  simp only [ft157,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft141v⟩,ft156v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft158 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨333693649, 3, []⟩ FT.nil) ⟨334210801, 6, []⟩ FT.nil) ⟨335567863, 6, []⟩ (FT.node FT.nil ⟨343100287, 2, []⟩ FT.nil)) ⟨343204261, 2, [686408521]⟩ (FT.node (FT.node FT.nil ⟨350453071, 3, []⟩ FT.nil) ⟨355207189, 3, []⟩ (FT.node FT.nil ⟨358023877, 4, []⟩ FT.nil))) ⟨360734943, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨360801003, 4, []⟩ FT.nil) ⟨374518803, 4, []⟩ FT.nil) ⟨374598619, 3, []⟩ (FT.node FT.nil ⟨381820927, 9, []⟩ FT.nil)) ⟨384302371, 4, []⟩ (FT.node (FT.node FT.nil ⟨384303103, 11, []⟩ FT.nil) ⟨384780049, 12, [3078240391, 49251846271]⟩ (FT.node FT.nil ⟨384802069, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft158v : ft158.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft159 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨384826291, 11, []⟩ FT.nil) ⟨384826657, 12, [197031248383]⟩ FT.nil) ⟨387789089, 18, []⟩ (FT.node FT.nil ⟨390022543, 2, []⟩ FT.nil)) ⟨399434297, 6, [1597737187]⟩ (FT.node (FT.node FT.nil ⟨399458307, 3, []⟩ FT.nil) ⟨399458671, 2, [798917341]⟩ (FT.node FT.nil ⟨402603647, 3, []⟩ FT.nil))) ⟨402650111, 5, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨402651967, 7, []⟩ FT.nil) ⟨411343291, 6, [822686581]⟩ FT.nil) ⟨411410431, 14, [822820861, 3291283447, 13165133791]⟩ (FT.node FT.nil ⟨413795923, 6, [3310367383]⟩ FT.nil)) ⟨413796181, 2, []⟩ (FT.node (FT.node FT.nil ⟨413812699, 2, []⟩ FT.nil) ⟨416081803, 6, []⟩ (FT.node FT.nil ⟨416112583, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft159v : ft159.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft160 : FT := FT.node ft158 ⟨384803269, 4, []⟩ ft159
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft160v : ft160.valid = true := by
  simp only [ft160,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft158v⟩,ft159v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft161 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨416936851, 4, [3335494807]⟩ FT.nil) ⟨416940031, 6, [3335520247]⟩ FT.nil) ⟨417018601, 5, []⟩ (FT.node FT.nil ⟨420117541, 7, [3360940327]⟩ FT.nil)) ⟨428559721, 3, []⟩ (FT.node (FT.node FT.nil ⟨428605663, 11, []⟩ FT.nil) ⟨432009913, 11, []⟩ (FT.node FT.nil ⟨435342209, 2, []⟩ FT.nil))) ⟨435344383, 9, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨436127731, 8, []⟩ FT.nil) ⟨436204171, 5, []⟩ FT.nil) ⟨436204183, 10, [3489633463]⟩ (FT.node FT.nil ⟨436206367, 2, []⟩ FT.nil)) ⟨438863371, 5, [877726741]⟩ (FT.node (FT.node FT.nil ⟨438906367, 3, []⟩ FT.nil) ⟨441406681, 8, []⟩ (FT.node FT.nil ⟨441431113, 6, [3531448903]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft161v : ft161.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft162 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨448291951, 4, []⟩ FT.nil) ⟨448369219, 4, [3586953751]⟩ FT.nil) ⟨448381981, 8, []⟩ (FT.node FT.nil ⟨461881247, 3, []⟩ FT.nil)) ⟨461918173, 4, [3695345383]⟩ (FT.node (FT.node FT.nil ⟨464412163, 11, []⟩ FT.nil) ⟨464498687, 2, []⟩ (FT.node FT.nil ⟨465420811, 3, [930841621]⟩ FT.nil))) ⟨465534463, 7, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨467234293, 6, []⟩ FT.nil) ⟨478555909, 7, []⟩ (FT.node FT.nil ⟨488887351, 5, []⟩ FT.nil)) ⟨488888779, 2, []⟩ (FT.node (FT.node FT.nil ⟨492674953, 3, []⟩ FT.nil) ⟨495560089, 4, []⟩ (FT.node FT.nil ⟨495562153, 7, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft162v : ft162.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft163 : FT := FT.node ft161 ⟨444789687, 2, []⟩ ft162
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft163v : ft163.valid = true := by
  simp only [ft163,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft161v⟩,ft162v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft164 : FT := FT.node ft160 ⟨416113021, 5, []⟩ ft163
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft164v : ft164.valid = true := by
  simp only [ft164,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft160v⟩,ft163v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft165 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨495575299, 6, []⟩ FT.nil) ⟨495599641, 5, [991199281]⟩ FT.nil) ⟨497548363, 2, []⟩ (FT.node FT.nil ⟨497549299, 4, [995098597]⟩ FT.nil)) ⟨499419499, 3, []⟩ (FT.node (FT.node FT.nil ⟨499446781, 4, []⟩ FT.nil) ⟨499447807, 4, []⟩ (FT.node FT.nil ⟨503303543, 17, []⟩ FT.nil))) ⟨503351413, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨503351791, 6, []⟩ FT.nil) ⟨517017121, 4, [4136136967]⟩ FT.nil) ⟨532672417, 17, []⟩ (FT.node FT.nil ⟨536835583, 2, []⟩ FT.nil)) ⟨536866807, 14, []⟩ (FT.node (FT.node FT.nil ⟨538832881, 4, [4310663047]⟩ FT.nil) ⟨539650687, 15, []⟩ (FT.node FT.nil ⟨540949763, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft165v : ft165.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft166 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨541048567, 10, []⟩ FT.nil) ⟨541060959, 7, [4328487671, 8656975343]⟩ FT.nil) ⟨548330113, 6, []⟩ (FT.node FT.nil ⟨548337781, 2, []⟩ FT.nil)) ⟨548403679, 2, []⟩ (FT.node (FT.node FT.nil ⟨572731387, 5, []⟩ FT.nil) ⟨572731391, 4, []⟩ (FT.node FT.nil ⟨575949481, 2, []⟩ FT.nil))) ⟨577146769, 4, [1154293537]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨580513459, 4, []⟩ FT.nil) ⟨588963301, 3, [1177926601]⟩ FT.nil) ⟨593223571, 11, [18983154271]⟩ (FT.node FT.nil ⟨597859579, 5, []⟩ FT.nil)) ⟨607551103, 4, []⟩ (FT.node (FT.node FT.nil ⟨612366631, 7, []⟩ FT.nil) ⟨614405503, 4, []⟩ (FT.node FT.nil ⟨614457457, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft166v : ft166.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft167 : FT := FT.node ft165 ⟨540998351, 3, []⟩ ft166
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft167v : ft167.valid = true := by
  simp only [ft167,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft165v⟩,ft166v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft168 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨614695303, 7, []⟩ FT.nil) ⟨615508567, 11, [1231017133]⟩ FT.nil) ⟨615902629, 5, [4927221031]⟩ (FT.node FT.nil ⟨619218181, 9, [79259927167]⟩ FT.nil)) ⟨619284607, 4, []⟩ (FT.node (FT.node FT.nil ⟨619331071, 7, [1238662141]⟩ FT.nil) ⟨620601239, 3, []⟩ (FT.node FT.nil ⟨620653013, 5, []⟩ FT.nil))) ⟨620677663, 8, [4965421303]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨620755771, 5, []⟩ FT.nil) ⟨624408121, 4, []⟩ FT.nil) ⟨625410199, 2, [1250820397]⟩ (FT.node FT.nil ⟨625452733, 4, []⟩ FT.nil)) ⟨627581149, 3, []⟩ (FT.node (FT.node FT.nil ⟨632637013, 2, []⟩ FT.nil) ⟨647899663, 4, []⟩ (FT.node FT.nil ⟨647954431, 8, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft168v : ft168.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft169 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨665848681, 3, []⟩ FT.nil) ⟨668421631, 2, []⟩ FT.nil) ⟨710394193, 5, []⟩ (FT.node FT.nil ⟨712226233, 4, [5697809863]⟩ FT.nil)) ⟨715778731, 4, [1431557461]⟩ (FT.node (FT.node FT.nil ⟨721329463, 11, []⟩ FT.nil) ⟨721418869, 12, [369366460927]⟩ (FT.node FT.nil ⟨721601963, 3, []⟩ FT.nil))) ⟨743281943, 4, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨749037603, 4, [2996150411, 5992300823]⟩ FT.nil) ⟨749127961, 2, []⟩ (FT.node FT.nil ⟨763502029, 9, [24432064927, 97728259711]⟩ FT.nil)) ⟨763576831, 5, [6108614647]⟩ (FT.node (FT.node FT.nil ⟨768604009, 4, []⟩ FT.nil) ⟨769559731, 4, []⟩ (FT.node FT.nil ⟨775643857, 6, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft169v : ft169.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft170 : FT := FT.node ft168 ⟨652607449, 4, [5220859591]⟩ ft169
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft170v : ft170.valid = true := by
  simp only [ft170,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft168v⟩,ft169v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft171 : FT := FT.node ft167 ⟨614606833, 2, []⟩ ft170
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft171v : ft171.valid = true := by
  simp only [ft171,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft167v⟩,ft170v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft172 : FT := FT.node ft164 ⟨495575209, 5, [991150417]⟩ ft171
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft172v : ft172.valid = true := by
  simp only [ft172,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft164v⟩,ft171v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft173 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨799012499, 2, []⟩ FT.nil) ⟨799014911, 4, []⟩ FT.nil) ⟨802285591, 6, []⟩ (FT.node FT.nil ⟨805169153, 8, [3220676611]⟩ FT.nil)) ⟨805300211, 4, []⟩ (FT.node (FT.node FT.nil ⟨822670201, 8, [1645340401]⟩ FT.nil) ⟨822686581, 6, []⟩ (FT.node FT.nil ⟨822820861, 13, []⟩ FT.nil))) ⟨827624251, 4, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨827625361, 2, []⟩ FT.nil) ⟨834037159, 3, []⟩ FT.nil) ⟨834140617, 2, []⟩ (FT.node FT.nil ⟨834142207, 4, []⟩ FT.nil)) ⟨853015543, 4, []⟩ (FT.node (FT.node FT.nil ⟨870697601, 3, []⟩ FT.nil) ⟨870708031, 3, []⟩ (FT.node FT.nil ⟨870756343, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft173v : ft173.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft174 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨872408563, 7, []⟩ FT.nil) ⟨872413567, 3, []⟩ FT.nil) ⟨875643733, 3, []⟩ (FT.node FT.nil ⟨877726741, 4, [1755453481]⟩ FT.nil)) ⟨882428089, 2, []⟩ (FT.node (FT.node FT.nil ⟨882819967, 7, []⟩ FT.nil) ⟨882850483, 6, []⟩ (FT.node FT.nil ⟨889837567, 8, []⟩ FT.nil))) ⟨916053121, 10, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨923682049, 4, []⟩ FT.nil) ⟨923836351, 2, []⟩ FT.nil) ⟨930841621, 2, []⟩ (FT.node FT.nil ⟨934289863, 8, []⟩ FT.nil)) ⟨958208149, 5, [1916416297, 7665665191]⟩ (FT.node (FT.node FT.nil ⟨977778073, 7, []⟩ FT.nil) ⟨991045207, 3, []⟩ (FT.node FT.nil ⟨991060129, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft174v : ft174.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft175 : FT := FT.node ft173 ⟨870981649, 4, [1741963297]⟩ ft174
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft175v : ft175.valid = true := by
  simp only [ft175,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft173v⟩,ft174v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft176 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨991150417, 4, []⟩ FT.nil) ⟨991185583, 3, []⟩ FT.nil) ⟨991199281, 4, [7929594247]⟩ (FT.node FT.nil ⟨995098597, 3, [1990197193]⟩ FT.nil)) ⟨998838741, 2, []⟩ (FT.node (FT.node FT.nil ⟨998892091, 4, []⟩ FT.nil) ⟨998954623, 9, []⟩ (FT.node FT.nil ⟨998955007, 4, []⟩ FT.nil))) ⟨1006703573, 3, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1006703589, 3, []⟩ FT.nil) ⟨1006703591, 3, []⟩ FT.nil) ⟨1032814591, 8, []⟩ (FT.node FT.nil ⟨1065621567, 2, []⟩ FT.nil)) ⟨1073602561, 9, [2147205121]⟩ (FT.node (FT.node FT.nil ⟨1073676287, 3, []⟩ FT.nil) ⟨1073733343, 10, []⟩ (FT.node FT.nil ⟨1081915907, 7, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft176v : ft176.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft177 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1082128351, 3, []⟩ FT.nil) ⟨1088042401, 3, []⟩ FT.nil) ⟨1096675039, 3, []⟩ (FT.node FT.nil ⟨1145462781, 2, [2290925561]⟩ FT.nil)) ⟨1154293537, 3, []⟩ (FT.node (FT.node FT.nil ⟨1154342297, 5, []⟩ FT.nil) ⟨1154383871, 7, []⟩ (FT.node FT.nil ⟨1160894047, 3, []⟩ FT.nil))) ⟨1172163187, 6, [2344326373, 37509221983]⟩ (FT.node (FT.node (FT.node FT.nil ⟨1177926601, 2, []⟩ FT.nil) ⟨1186447099, 5, [2372894197, 9491576791]⟩ (FT.node FT.nil ⟨1224512503, 14, []⟩ FT.nil)) ⟨1224596353, 2, []⟩ (FT.node (FT.node FT.nil ⟨1224734431, 2, []⟩ FT.nil) ⟨1228892527, 7, []⟩ (FT.node FT.nil ⟨1228892767, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft177v : ft177.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft178 : FT := FT.node ft176 ⟨1081954261, 9, []⟩ ft177
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft178v : ft178.valid = true := by
  simp only [ft178,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft176v⟩,ft177v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft179 : FT := FT.node ft175 ⟨991067647, 8, []⟩ ft178
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft179v : ft179.valid = true := by
  simp only [ft179,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft175v⟩,ft178v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft180 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1231017133, 2, []⟩ FT.nil) ⟨1231459513, 8, []⟩ FT.nil) ⟨1231539961, 2, []⟩ (FT.node FT.nil ⟨1231659589, 4, []⟩ FT.nil)) ⟨1231764607, 13, []⟩ (FT.node (FT.node FT.nil ⟨1231764727, 3, []⟩ FT.nil) ⟨1231764991, 8, []⟩ (FT.node FT.nil ⟨1231805221, 2, [2463610441]⟩ FT.nil))) ⟨1238557183, 6, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1238662141, 7, [2477324281]⟩ FT.nil) ⟨1241132773, 2, []⟩ FT.nil) ⟨1241504179, 2, []⟩ (FT.node FT.nil ⟨1248302423, 2, []⟩ FT.nil)) ⟨1248756391, 3, []⟩ (FT.node (FT.node FT.nil ⟨1248975559, 2, []⟩ FT.nil) ⟨1250819071, 3, []⟩ (FT.node FT.nil ⟨1251049399, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft180v : ft180.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft181 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1295828167, 2, []⟩ FT.nil) ⟨1296032767, 5, []⟩ FT.nil) ⟨1331784991, 2, [2663569981]⟩ (FT.node FT.nil ⟨1334775697, 10, [2669551393]⟩ FT.nil)) ⟨1420977391, 10, []⟩ (FT.node (FT.node FT.nil ⟨1431388171, 3, []⟩ FT.nil) ⟨1431557419, 3, []⟩ (FT.node FT.nil ⟨1431557461, 3, []⟩ FT.nil))) ⟨1442576341, 10, [11540610727, 738599086591]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1442576383, 8, []⟩ FT.nil) ⟨1442829181, 9, []⟩ FT.nil) ⟨1442939669, 2, []⟩ (FT.node FT.nil ⟨1527277567, 3, []⟩ FT.nil)) ⟨1537022569, 9, [12296180551]⟩ (FT.node (FT.node FT.nil ⟨1538896663, 4, []⟩ FT.nil) ⟨1539166753, 5, []⟩ (FT.node FT.nil ⟨1539297457, 13, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft181v : ft181.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft182 : FT := FT.node ft180 ⟨1295822849, 4, []⟩ ft181
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft182v : ft182.valid = true := by
  simp only [ft182,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft180v⟩,ft181v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft183 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1597737187, 4, []⟩ FT.nil) ⟨1604445943, 9, []⟩ FT.nil) ⟨1606405793, 4, []⟩ (FT.node FT.nil ⟨1610147873, 5, []⟩ FT.nil)) ⟨1610283007, 6, []⟩ (FT.node (FT.node FT.nil ⟨1610416127, 8, [6441664507]⟩ FT.nil) ⟨1610600063, 8, []⟩ (FT.node FT.nil ⟨1610600421, 3, []⟩ FT.nil))) ⟨1645334263, 4, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1645340401, 5, []⟩ FT.nil) ⟨1645674487, 2, []⟩ FT.nil) ⟨1655250943, 3, []⟩ (FT.node FT.nil ⟨1664311801, 3, [3328623601]⟩ FT.nil)) ⟨1664452213, 3, []⟩ (FT.node (FT.node FT.nil ⟨1668079177, 3, []⟩ FT.nil) ⟨1680470167, 4, []⟩ (FT.node FT.nil ⟨1714422271, 7, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft183v : ft183.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft184 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1714552831, 2, [3429105661]⟩ FT.nil) ⟨1727834113, 3, []⟩ FT.nil) ⟨1727908993, 6, []⟩ (FT.node FT.nil ⟨1728049849, 13, []⟩ FT.nil)) ⟨1741270207, 4, []⟩ (FT.node (FT.node FT.nil ⟨1741500001, 7, [13932000007]⟩ FT.nil) ⟨1741963297, 3, []⟩ (FT.node FT.nil ⟨1744817023, 10, []⟩ FT.nil))) ⟨1744827031, 13, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨1755453481, 3, []⟩ FT.nil) ⟨1765179289, 9, []⟩ (FT.node FT.nil ⟨1765733521, 8, [3531467041, 14125868167]⟩ FT.nil)) ⟨1765874449, 10, []⟩ (FT.node (FT.node FT.nil ⟨1779158621, 2, []⟩ FT.nil) ⟨1779485011, 3, []⟩ (FT.node FT.nil ⟨1779515999, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft184v : ft184.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft185 : FT := FT.node ft183 ⟨1714539751, 2, []⟩ ft184
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft185v : ft185.valid = true := by
  simp only [ft185,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft183v⟩,ft184v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft186 : FT := FT.node ft182 ⟨1551335381, 2, []⟩ ft185
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft186v : ft186.valid = true := by
  simp only [ft186,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft182v⟩,ft185v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft187 : FT := FT.node ft179 ⟨1229277631, 7, []⟩ ft186
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft187v : ft187.valid = true := by
  simp only [ft187,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft179v⟩,ft186v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft188 : FT := FT.node ft172 ⟨798916487, 3, [3195665947]⟩ ft187
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft188v : ft188.valid = true := by
  simp only [ft188,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft172v⟩,ft187v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft189 : FT := FT.node ft157 ⟨332946247, 5, []⟩ ft188
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft189v : ft189.valid = true := by
  simp only [ft189,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft157v⟩,ft188v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft190 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1843479041, 2, []⟩ FT.nil) ⟨1857847951, 8, []⟩ FT.nil) ⟨1916416297, 4, [3832832593]⟩ (FT.node FT.nil ⟨1916479063, 5, []⟩ FT.nil)) ⟨1924145401, 7, [15393163207]⟩ (FT.node (FT.node FT.nil ⟨1990197193, 2, []⟩ FT.nil) ⟨1997737559, 3, []⟩ (FT.node FT.nil ⟨1997791231, 2, []⟩ FT.nil))) ⟨1997909503, 3, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2052112609, 5, [4104225217]⟩ FT.nil) ⟨2068431451, 5, []⟩ FT.nil) ⟨2130434143, 3, []⟩ (FT.node FT.nil ⟨2130702241, 5, []⟩ FT.nil)) ⟨2131243007, 2, []⟩ (FT.node (FT.node FT.nil ⟨2147074051, 4, [4294148101]⟩ FT.nil) ⟨2147205121, 13, [274842255487]⟩ (FT.node FT.nil ⟨2147286409, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft190v : ft190.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft191 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2147477503, 18, [70368542818303]⟩ FT.nil) ⟨2147483647, 17, []⟩ FT.nil) ⟨2155343857, 7, [4310687713]⟩ (FT.node FT.nil ⟨2158623349, 4, []⟩ FT.nil)) ⟨2163644459, 7, []⟩ (FT.node (FT.node FT.nil ⟨2164194271, 6, [4328388541]⟩ FT.nil) ⟨2176483201, 11, []⟩ (FT.node FT.nil ⟨2193603733, 2, []⟩ FT.nil))) ⟨2308485911, 6, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2321774809, 2, []⟩ FT.nil) ⟨2322060511, 5, []⟩ FT.nil) ⟨2322067123, 2, []⟩ (FT.node FT.nil ⟨2322071509, 8, [4644143017]⟩ FT.nil)) ⟨2322071551, 7, [18576572407]⟩ (FT.node (FT.node FT.nil ⟨2344326373, 7, []⟩ FT.nil) ⟨2344597489, 5, [4689194977]⟩ (FT.node FT.nil ⟨2372755351, 3, [4745510701]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft191v : ft191.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft192 : FT := FT.node ft190 ⟨2147352533, 5, []⟩ ft191
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft192v : ft192.valid = true := by
  simp only [ft192,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft190v⟩,ft191v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft193 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2449024951, 3, [4898049901]⟩ FT.nil) ⟨2449165183, 4, []⟩ FT.nil) ⟨2449454191, 3, [4898908381]⟩ (FT.node FT.nil ⟨2457830929, 9, [78650589727, 314602358911]⟩ FT.nil)) ⟨2462034271, 5, []⟩ (FT.node (FT.node FT.nil ⟨2463217303, 7, []⟩ FT.nil) ⟨2463314479, 3, []⟩ (FT.node FT.nil ⟨2463624613, 3, []⟩ FT.nil))) ⟨2477023561, 5, [4954047121, 19816188487]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2477314591, 6, []⟩ FT.nil) ⟨2477324281, 16, []⟩ FT.nil) ⟨2477324287, 11, []⟩ (FT.node FT.nil ⟨2502349627, 2, []⟩ FT.nil)) ⟨2591491457, 5, []⟩ (FT.node (FT.node FT.nil ⟨2591657881, 4, []⟩ FT.nil) ⟨2591657983, 3, []⟩ (FT.node FT.nil ⟨2591817727, 9, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft193v : ft193.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft194 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2610429847, 10, [83533755103]⟩ FT.nil) ⟨2648401087, 7, [84748834783]⟩ FT.nil) ⟨2663717431, 2, []⟩ (FT.node FT.nil ⟨2669551393, 9, []⟩ FT.nil)) ⟨2674041331, 6, [5348082661]⟩ (FT.node (FT.node FT.nil ⟨2841954679, 6, []⟩ FT.nil) ⟨2848942291, 5, []⟩ (FT.node FT.nil ⟨2863132543, 6, []⟩ FT.nil))) ⟨2885659093, 10, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨2973122441, 2, []⟩ FT.nil) ⟨2973376831, 2, []⟩ (FT.node FT.nil ⟨2996150411, 3, []⟩ FT.nil)) ⟨3074400643, 8, []⟩ (FT.node (FT.node FT.nil ⟨3077969473, 6, []⟩ FT.nil) ⟨3078240391, 10, []⟩ (FT.node FT.nil ⟨3090343393, 7, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft194v : ft194.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft195 : FT := FT.node ft193 ⟨2607224659, 3, []⟩ ft194
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft195v : ft195.valid = true := by
  simp only [ft195,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft193v⟩,ft194v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft196 : FT := FT.node ft192 ⟨2372894197, 5, []⟩ ft195
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft196v : ft196.valid = true := by
  simp only [ft196,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft192v⟩,ft195v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft197 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3144185521, 2, []⟩ FT.nil) ⟨3195474367, 6, [102255179743]⟩ FT.nil) ⟨3209160727, 4, []⟩ (FT.node FT.nil ⟨3209166847, 4, [6418333693]⟩ FT.nil)) ⟨3220289603, 2, []⟩ (FT.node (FT.node FT.nil ⟨3220676611, 8, [6441353221]⟩ FT.nil) ⟨3220695041, 16, []⟩ (FT.node FT.nil ⟨3221200127, 11, []⟩ FT.nil))) ⟨3221219327, 12, [12884877307, 206158036927]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3290279383, 5, []⟩ FT.nil) ⟨3291283447, 7, []⟩ FT.nil) ⟨3310367383, 3, []⟩ (FT.node FT.nil ⟨3328622431, 3, [6657244861]⟩ FT.nil)) ⟨3328623601, 2, []⟩ (FT.node (FT.node FT.nil ⟨3328891483, 2, []⟩ FT.nil) ⟨3335520247, 3, []⟩ (FT.node FT.nil ⟨3336568831, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft197v : ft197.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft198 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3360940327, 5, []⟩ FT.nil) ⟨3456079201, 2, []⟩ FT.nil) ⟨3482534273, 3, []⟩ (FT.node FT.nil ⟨3482753023, 3, []⟩ FT.nil)) ⟨3483927697, 4, []⟩ (FT.node (FT.node FT.nil ⟨3489633463, 8, []⟩ FT.nil) ⟨3511523161, 3, []⟩ (FT.node FT.nil ⟨3531253081, 4, []⟩ FT.nil))) ⟨3531448903, 3, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3531467041, 6, [28251736327]⟩ FT.nil) ⟨3558317129, 2, []⟩ FT.nil) ⟨3558915781, 2, []⟩ (FT.node FT.nil ⟨3828266221, 2, [7656532441]⟩ FT.nil)) ⟨3832832593, 4, []⟩ (FT.node (FT.node FT.nil ⟨3848543989, 2, []⟩ FT.nil) ⟨3942121369, 8, [31536970951]⟩ (FT.node FT.nil ⟨3942121399, 3, [7884242797]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft198v : ft198.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft199 : FT := FT.node ft197 ⟨3356646691, 2, []⟩ ft198
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft199v : ft199.valid = true := by
  simp only [ft199,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft197v⟩,ft198v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft200 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨3994867231, 6, [127835751391]⟩ FT.nil) ⟨3995336671, 4, []⟩ FT.nil) ⟨4026814367, 9, [257716119487]⟩ (FT.node FT.nil ⟨4026935551, 2, []⟩ FT.nil)) ⟨4104225217, 4, []⟩ (FT.node (FT.node FT.nil ⟨4104574849, 2, []⟩ FT.nil) ⟨4136037259, 7, [132353192287]⟩ (FT.node FT.nil ⟨4136373691, 2, [8272747381]⟩ FT.nil))) ⟨4136389429, 8, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨4260632449, 8, []⟩ FT.nil) ⟨4260888607, 4, []⟩ FT.nil) ⟨4261379209, 3, [8522758417]⟩ (FT.node FT.nil ⟨4261412863, 9, []⟩ FT.nil)) ⟨4294148101, 3, []⟩ (FT.node (FT.node FT.nil ⟨4294434817, 12, []⟩ FT.nil) ⟨4295799197, 2, []⟩ (FT.node FT.nil ⟨4310687713, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft200v : ft200.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft201 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨4327817173, 9, []⟩ FT.nil) ⟨4327993343, 5, []⟩ FT.nil) ⟨4328357633, 3, []⟩ (FT.node FT.nil ⟨4328388541, 6, []⟩ FT.nil)) ⟨4328456191, 6, []⟩ (FT.node (FT.node FT.nil ⟨4328487671, 5, [17313950683]⟩ FT.nil) ⟨4387241983, 4, []⟩ (FT.node FT.nil ⟨4581012047, 8, [18324048187]⟩ FT.nil))) ⟨4581851009, 8, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨4616678249, 3, []⟩ FT.nil) ⟨4617535487, 5, []⟩ (FT.node FT.nil ⟨4643571763, 9, []⟩ FT.nil)) ⟨4643576089, 5, []⟩ (FT.node (FT.node FT.nil ⟨4644143017, 6, []⟩ FT.nil) ⟨4689194977, 5, []⟩ (FT.node FT.nil ⟨4689231871, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft201v : ft201.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft202 : FT := FT.node ft200 ⟨4327814431, 6, []⟩ ft201
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft202v : ft202.valid = true := by
  simp only [ft202,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft200v⟩,ft201v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft203 : FT := FT.node ft199 ⟨3979968499, 8, [31839747991]⟩ ft202
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft203v : ft203.valid = true := by
  simp only [ft203,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft199v⟩,ft202v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft204 : FT := FT.node ft196 ⟨3102159713, 2, []⟩ ft203
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft204v : ft204.valid = true := by
  simp only [ft204,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft196v⟩,ft203v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft205 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨4745510701, 2, [9491021401]⟩ FT.nil) ⟨4860673921, 7, []⟩ FT.nil) ⟨4898049901, 3, [9796099801]⟩ (FT.node FT.nil ⟨4898908381, 3, []⟩ FT.nil)) ⟨4926652453, 2, []⟩ (FT.node (FT.node FT.nil ⟨4927089961, 4, [9854179921]⟩ FT.nil) ⟨4927221031, 2, []⟩ (FT.node FT.nil ⟨4954047121, 4, []⟩ FT.nil))) ⟨4954276351, 3, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨4965421303, 8, []⟩ FT.nil) ⟨4966041727, 3, []⟩ FT.nil) ⟨4992415283, 3, []⟩ (FT.node FT.nil ⟨4992430763, 3, []⟩ FT.nil)) ⟨4995940339, 4, [9991880677]⟩ (FT.node (FT.node FT.nil ⟨5061024583, 5, []⟩ FT.nil) ⟨5182973027, 5, []⟩ (FT.node FT.nil ⟨5183625569, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft205v : ft205.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft206 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨5348082661, 6, [171138645151]⟩ FT.nil) ⟨5348335603, 3, []⟩ FT.nil) ⟨5683115743, 3, []⟩ (FT.node FT.nil ⟨5946215993, 6, []⟩ FT.nil)) ⟨6108614647, 3, []⟩ (FT.node (FT.node FT.nil ⟨6155927203, 4, []⟩ FT.nil) ⟨6156702241, 13, []⟩ (FT.node FT.nil ⟨6157226161, 8, []⟩ FT.nil))) ⟨6179260543, 3, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨6204331669, 5, [49634653351]⟩ FT.nil) ⟨6205150489, 2, []⟩ FT.nil) ⟨6205329407, 7, []⟩ (FT.node FT.nil ⟨6289522321, 11, [805058857087]⟩ FT.nil)) ⟨6418333693, 4, []⟩ (FT.node (FT.node FT.nil ⟨6440609921, 3, []⟩ FT.nil) ⟨6441271103, 8, []⟩ (FT.node FT.nil ⟨6441353221, 11, [51530825767, 3297972849151]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft206v : ft206.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft207 : FT := FT.node ft205 ⟨5327139841, 8, [10654279681]⟩ ft206
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft207v : ft207.valid = true := by
  simp only [ft207,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft205v⟩,ft206v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft208 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨6442450941, 6, [206158430111]⟩ FT.nil) ⟨6581374711, 2, []⟩ FT.nil) ⟨6582566911, 7, []⟩ (FT.node FT.nil ⟨6621003733, 7, []⟩ FT.nil)) ⟨6657244861, 2, []⟩ (FT.node (FT.node FT.nil ⟨6657296353, 11, []⟩ FT.nil) ⟨6857818111, 2, []⟩ (FT.node FT.nil ⟨6858211201, 10, [54865689607]⟩ FT.nil))) ⟨6910805443, 11, [55286443543, 884583096703]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨6911675521, 10, []⟩ FT.nil) ⟨6912160153, 11, []⟩ FT.nil) ⟨6965080831, 2, []⟩ (FT.node FT.nil ⟨6966000313, 2, []⟩ FT.nil)) ⟨6979268491, 3, [13958536981]⟩ (FT.node (FT.node FT.nil ⟨7015458931, 7, []⟩ FT.nil) ⟨7022215801, 2, []⟩ (FT.node FT.nil ⟨7430763233, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft208v : ft208.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft209 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨7430889061, 6, []⟩ FT.nil) ⟨7474247681, 3, []⟩ FT.nil) ⟨7665665191, 3, []⟩ (FT.node FT.nil ⟨7869862489, 2, []⟩ FT.nil)) ⟨7884242797, 2, []⟩ (FT.node (FT.node FT.nil ⟨7929558313, 7, []⟩ FT.nil) ⟨7990658167, 13, []⟩ (FT.node FT.nil ⟨8271569569, 2, []⟩ FT.nil))) ⟨8522758417, 2, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨8522760577, 7, []⟩ FT.nil) ⟨8522760703, 3, []⟩ (FT.node FT.nil ⟨8588345347, 10, []⟩ FT.nil)) ⟨8588861443, 2, []⟩ (FT.node (FT.node FT.nil ⟨8588877823, 7, []⟩ FT.nil) ⟨8621391871, 6, []⟩ (FT.node FT.nil ⟨8655628831, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft209v : ft209.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft210 : FT := FT.node ft208 ⟨7430769329, 5, []⟩ ft209
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft210v : ft210.valid = true := by
  simp only [ft210,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft208v⟩,ft209v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft211 : FT := FT.node ft207 ⟨6441664507, 9, [206133264223]⟩ ft210
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft211v : ft211.valid = true := by
  simp only [ft211,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft207v⟩,ft210v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft212 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨8657042431, 4, []⟩ FT.nil) ⟨9233672729, 2, []⟩ FT.nil) ⟨9233943647, 4, [36935774587]⟩ (FT.node FT.nil ⟨9234353809, 13, [4727989150207]⟩ FT.nil)) ⟨9286569091, 2, []⟩ (FT.node (FT.node FT.nil ⟨9288242143, 2, []⟩ FT.nil) ⟨9378445297, 3, []⟩ (FT.node FT.nil ⟨9423423811, 2, []⟩ FT.nil))) ⟨9423424501, 5, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨9491576791, 2, []⟩ FT.nil) ⟨9796099801, 2, []⟩ FT.nil) ⟨9851685253, 3, []⟩ (FT.node FT.nil ⟨9852925591, 2, []⟩ FT.nil)) ⟨9854048851, 2, [19708097701]⟩ (FT.node (FT.node FT.nil ⟨9854179921, 3, [19708359841]⟩ FT.nil) ⟨9991803739, 5, []⟩ (FT.node FT.nil ⟨9991880677, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft212v : ft212.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft213 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨10366631833, 10, []⟩ FT.nil) ⟨10367270911, 6, []⟩ FT.nil) ⟨10441719391, 5, []⟩ (FT.node FT.nil ⟨10654279681, 8, []⟩ FT.nil)) ⟨10696671193, 4, []⟩ (FT.node (FT.node FT.nil ⟨11540610727, 7, []⟩ FT.nil) ⟨11893438463, 3, []⟩ (FT.node FT.nil ⟨11908690573, 2, []⟩ FT.nil))) ⟨12296180551, 11, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨12297675139, 6, [24595350277]⟩ FT.nil) ⟨12312221329, 8, []⟩ FT.nil) ⟨12313392739, 6, []⟩ (FT.node FT.nil ⟨12313724671, 3, []⟩ FT.nil)) ⟨12314379289, 6, [24628758577, 98515034311]⟩ (FT.node (FT.node FT.nil ⟨12314476543, 7, []⟩ FT.nil) ⟨12408111777, 3, [49632447107]⟩ (FT.node FT.nil ⟨12781897347, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft213v : ft213.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft214 : FT := FT.node ft212 ⟨10005042643, 3, []⟩ ft213
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft214v : ft214.valid = true := by
  simp only [ft214,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft212v⟩,ft213v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft215 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨12882796543, 8, []⟩ FT.nil) ⟨12882804607, 6, [412249747423]⟩ FT.nil) ⟨12884877307, 4, []⟩ (FT.node FT.nil ⟨13161155191, 4, []⟩ FT.nil)) ⟨13162736869, 3, [26325473737]⟩ (FT.node (FT.node FT.nil ⟨13164511189, 5, []⟩ FT.nil) ⟨13165133791, 5, []⟩ (FT.node FT.nil ⟨13241655253, 4, []⟩ FT.nil))) ⟨13426589653, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨13426589683, 3, []⟩ FT.nil) ⟨13715635711, 10, [27431271421]⟩ FT.nil) ⟨13821676801, 4, [27643353601, 110573414407]⟩ (FT.node FT.nil ⟨13822725247, 4, [27645450493]⟩ FT.nil)) ⟨13823337859, 3, []⟩ (FT.node (FT.node FT.nil ⟨13932000007, 5, []⟩ FT.nil) ⟨13956919807, 6, []⟩ (FT.node FT.nil ⟨13958536981, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft215v : ft215.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft216 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨14125868167, 5, []⟩ FT.nil) ⟨14348196293, 2, []⟩ FT.nil) ⟨14861538649, 3, [29723077297]⟩ (FT.node FT.nil ⟨14894375107, 9, [476620003423]⟩ FT.nil)) ⟨14897076611, 2, []⟩ (FT.node (FT.node FT.nil ⟨14897119231, 2, []⟩ FT.nil) ⟨14948635609, 2, []⟩ (FT.node FT.nil ⟨14950613017, 2, []⟩ FT.nil))) ⟨15393163207, 4, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨15394168507, 9, []⟩ FT.nil) ⟨15394175761, 7, []⟩ (FT.node FT.nil ⟨15855146689, 2, []⟩ FT.nil)) ⟨15855982171, 5, []⟩ (FT.node (FT.node FT.nil ⟨15858409531, 2, [31716819061]⟩ FT.nil) ⟨15858905683, 5, []⟩ (FT.node FT.nil ⟨15981419523, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft216v : ft216.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft217 : FT := FT.node ft215 ⟨14046199441, 5, []⟩ ft216
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft217v : ft217.valid = true := by
  simp only [ft217,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft215v⟩,ft216v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft218 : FT := FT.node ft214 ⟨12784238589, 7, []⟩ ft217
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft218v : ft218.valid = true := by
  simp only [ft218,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft214v⟩,ft217v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft219 : FT := FT.node ft211 ⟨8656975343, 4, []⟩ ft218
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft219v : ft219.valid = true := by
  simp only [ft219,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft211v⟩,ft218v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft220 : FT := FT.node ft204 ⟨4711935103, 4, []⟩ ft219
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft220v : ft220.valid = true := by
  simp only [ft220,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft204v⟩,ft219v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft221 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨16545542107, 7, []⟩ FT.nil) ⟨16545549697, 4, []⟩ FT.nil) ⟨16545557521, 13, [33091115041, 2117831362687]⟩ (FT.node FT.nil ⟨16547530513, 6, []⟩ FT.nil)) ⟨16547569663, 8, []⟩ (FT.node (FT.node FT.nil ⟨17042530303, 7, []⟩ FT.nil) ⟨17176674313, 6, []⟩ (FT.node FT.nil ⟨17311350083, 3, []⟩ FT.nil))) ⟨17311440961, 6, [553966110751]⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨17313529601, 12, []⟩ FT.nil) ⟨17313950683, 3, []⟩ FT.nil) ⟨18324048187, 3, []⟩ (FT.node FT.nil ⟨18327404177, 3, []⟩ FT.nil)) ⟨18398510371, 3, []⟩ (FT.node (FT.node FT.nil ⟨18469058149, 5, []⟩ FT.nil) ⟨18470141951, 3, []⟩ (FT.node FT.nil ⟨18576572407, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft221v : ft221.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft222 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨18983116681, 5, []⟩ FT.nil) ⟨18983154271, 9, []⟩ FT.nil) ⟨19439136001, 2, []⟩ (FT.node FT.nil ⟨19591271299, 5, []⟩ FT.nil)) ⟨19592200063, 3, []⟩ (FT.node (FT.node FT.nil ⟨19705991611, 5, [157647932887]⟩ FT.nil) ⟨19708239871, 6, [630663675871]⟩ (FT.node FT.nil ⟨19708359841, 2, [39416719681]⟩ FT.nil))) ⟨19814495887, 7, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨19816188121, 6, []⟩ FT.nil) ⟨19816188487, 2, []⟩ FT.nil) ⟨19817107327, 3, []⟩ (FT.node FT.nil ⟨19818610321, 12, []⟩ FT.nil)) ⟨19861798783, 3, []⟩ (FT.node (FT.node FT.nil ⟨19969723009, 5, []⟩ FT.nil) ⟨19971889059, 3, []⟩ (FT.node FT.nil ⟨19981293397, 4, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft222v : ft222.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft223 : FT := FT.node ft221 ⟨18756779869, 5, []⟩ ft222
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft223v : ft223.valid = true := by
  simp only [ft223,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft221v⟩,ft222v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft224 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨20735026563, 3, [82940106251]⟩ FT.nil) ⟨21188655833, 5, [339018493327]⟩ FT.nil) ⟨22729833001, 11, []⟩ (FT.node FT.nil ⟨22731876283, 7, [181855010263]⟩ FT.nil)) ⟨23082543103, 6, []⟩ (FT.node (FT.node FT.nil ⟨23085272701, 3, []⟩ FT.nil) ⟨24432064927, 4, []⟩ (FT.node FT.nil ⟨24590894371, 8, []⟩ FT.nil))) ⟨24595350277, 6, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨24623814499, 3, []⟩ FT.nil) ⟨24628758577, 7, []⟩ FT.nil) ⟨24628764817, 7, [788120474143]⟩ (FT.node FT.nil ⟨24819253247, 2, []⟩ FT.nil)) ⟨25568281731, 3, [51136563461]⟩ (FT.node (FT.node FT.nil ⟨25667743897, 2, []⟩ FT.nil) ⟨26325473737, 2, []⟩ (FT.node FT.nil ⟨26481191551, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft224v : ft224.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft225 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨27643353601, 3, []⟩ FT.nil) ⟨27645450493, 3, []⟩ FT.nil) ⟨27862040533, 2, []⟩ (FT.node FT.nil ⟨27917287411, 5, []⟩ FT.nil)) ⟨28251736327, 3, [56503472653]⟩ (FT.node (FT.node FT.nil ⟨29557947521, 13, []⟩ FT.nil) ⟨29723077297, 3, []⟩ (FT.node FT.nil ⟨31536970951, 6, [1009183070431]⟩ FT.nil))) ⟨31839747991, 5, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨31962839043, 4, []⟩ FT.nil) ⟨33089079427, 8, [66178158853]⟩ (FT.node FT.nil ⟨33090989161, 2, []⟩ FT.nil)) ⟨33091115041, 3, []⟩ (FT.node (FT.node FT.nil ⟨34355273761, 2, []⟩ FT.nil) ⟨34622273579, 3, []⟩ (FT.node FT.nil ⟨34627026179, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft225v : ft225.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft226 : FT := FT.node ft224 ⟨27643340419, 3, []⟩ ft225
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft226v : ft226.valid = true := by
  simp only [ft226,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft224v⟩,ft225v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft227 : FT := FT.node ft223 ⟨20732416329, 3, []⟩ ft226
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft227v : ft227.valid = true := by
  simp only [ft227,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft223v⟩,ft226v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft228 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨36797020009, 7, []⟩ FT.nil) ⟨36935774587, 2, [73871549173]⟩ FT.nil) ⟨36936663987, 5, [590986623791]⟩ (FT.node FT.nil ⟨36937416337, 6, [1181997322783]⟩ FT.nil)) ⟨36943429629, 4, []⟩ (FT.node (FT.node FT.nil ⟨37153079167, 7, []⟩ FT.nil) ⟨39187073953, 3, []⟩ (FT.node FT.nil ⟨39321212383, 2, []⟩ FT.nil))) ⟨39390284203, 4, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨39409055233, 6, []⟩ FT.nil) ⟨39409262371, 3, []⟩ FT.nil) ⟨39412171177, 5, []⟩ (FT.node FT.nil ⟨39412200577, 9, []⟩ FT.nil)) ⟨39416420947, 3, []⟩ (FT.node (FT.node FT.nil ⟨39416496127, 4, []⟩ FT.nil) ⟨39416907643, 2, []⟩ (FT.node FT.nil ⟨39417020287, 3, [78834040573]⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft228v : ft228.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft229 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨39637145671, 2, []⟩ FT.nil) ⟨39637188607, 3, []⟩ FT.nil) ⟨39718460503, 5, []⟩ (FT.node FT.nil ⟨39940385029, 3, []⟩ FT.nil)) ⟨39961891051, 4, []⟩ (FT.node (FT.node FT.nil ⟨39967208359, 3, []⟩ FT.nil) ⟨39967522687, 3, []⟩ (FT.node FT.nil ⟨41468757377, 2, []⟩ FT.nil))) ⟨41469684761, 4, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨46164910123, 2, []⟩ FT.nil) ⟨46170533749, 4, []⟩ FT.nil) ⟨46182527283, 5, [184730109131]⟩ (FT.node FT.nil ⟨49190421283, 7, []⟩ FT.nil)) ⟨49249214303, 10, []⟩ (FT.node (FT.node FT.nil ⟨49251846271, 5, [394014770167]⟩ FT.nil) ⟨49253324353, 11, [394026594823, 6304425517183]⟩ (FT.node FT.nil ⟨49634653351, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft229v : ft229.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft230 : FT := FT.node ft228 ⟨39632345047, 5, []⟩ ft229
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft230v : ft230.valid = true := by
  simp only [ft230,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft228v⟩,ft229v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft231 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨51136954367, 3, []⟩ FT.nil) ⟨51530825767, 2, []⟩ FT.nil) ⟨51539607551, 6, []⟩ (FT.node FT.nil ⟨53262472063, 2, []⟩ FT.nil)) ⟨54865258951, 3, []⟩ (FT.node (FT.node FT.nil ⟨54865689607, 8, []⟩ FT.nil) ⟨55286443543, 3, []⟩ (FT.node FT.nil ⟨55287578623, 4, []⟩ FT.nil))) ⟨55293074593, 8, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨55824349183, 4, []⟩ FT.nil) ⟨56503472653, 2, []⟩ FT.nil) ⟨57395354971, 5, []⟩ (FT.node FT.nil ⟨59577549571, 5, []⟩ FT.nil)) ⟨61102027813, 5, []⟩ (FT.node (FT.node FT.nil ⟨63426880129, 8, []⟩ FT.nil) ⟨63919549961, 10, []⟩ (FT.node FT.nil ⟨63924884311, 10, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft231v : ft231.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft232 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨66178158853, 4, []⟩ FT.nil) ⟨66189790651, 4, []⟩ FT.nil) ⟨68182084489, 5, []⟩ (FT.node FT.nil ⟨68706353251, 3, []⟩ FT.nil)) ⟨68718821377, 2, []⟩ (FT.node (FT.node FT.nil ⟨68718952447, 3, []⟩ FT.nil) ⟨69247885313, 5, []⟩ (FT.node FT.nil ⟨69247893461, 2, []⟩ FT.nil))) ⟨69255802709, 2, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨73886294451, 4, []⟩ FT.nil) ⟨74306143507, 5, []⟩ (FT.node FT.nil ⟨75027562333, 2, []⟩ FT.nil)) ⟨78640708987, 2, []⟩ (FT.node (FT.node FT.nil ⟨78650589727, 4, []⟩ FT.nil) ⟨78824304763, 3, []⟩ (FT.node FT.nil ⟨78834040573, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft232v : ft232.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft233 : FT := FT.node ft231 ⟨66091970467, 2, []⟩ ft232
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft233v : ft233.valid = true := by
  simp only [ft233,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft231v⟩,ft232v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft234 : FT := FT.node ft230 ⟨51136563461, 3, []⟩ ft233
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft234v : ft234.valid = true := by
  simp only [ft234,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft230v⟩,ft233v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft235 : FT := FT.node ft227 ⟨36796646911, 4, []⟩ ft234
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft235v : ft235.valid = true := by
  simp only [ft235,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft227v⟩,ft234v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft236 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨79935044899, 6, []⟩ FT.nil) ⟨82940002303, 3, []⟩ FT.nil) ⟨83533755103, 7, []⟩ (FT.node FT.nil ⟨84748834783, 2, []⟩ FT.nil)) ⟨92329820203, 5, [738638561623]⟩ (FT.node (FT.node FT.nil ⟨92341532629, 5, []⟩ FT.nil) ⟨92341796821, 6, []⟩ (FT.node FT.nil ⟨92341796863, 11, []⟩ FT.nil))) ⟨95144702203, 6, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨97728259711, 2, []⟩ FT.nil) ⟨98507423743, 5, []⟩ FT.nil) ⟨98515034311, 4, [197030068621]⟩ (FT.node FT.nil ⟨99269243167, 4, []⟩ FT.nil)) ⟨105686729947, 4, []⟩ (FT.node (FT.node FT.nil ⟨106524944083, 6, []⟩ FT.nil) ⟨109704982147, 4, []⟩ (FT.node FT.nil ⟨110594672641, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft236v : ft236.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft237 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨114790709899, 2, []⟩ FT.nil) ⟨127858911643, 6, []⟩ FT.nil) ⟨132200267431, 3, []⟩ (FT.node FT.nil ⟨132353192287, 2, [264706384573]⟩ FT.nil)) ⟨137421389857, 3, [274842779713]⟩ (FT.node (FT.node FT.nil ⟨137422045183, 7, [1099376361463]⟩ FT.nil) ⟨137437511683, 2, []⟩ (FT.node FT.nil ⟨137437872127, 7, []⟩ FT.nil))) ⟨138489094273, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨138489886763, 5, []⟩ FT.nil) ⟨138507411233, 9, []⟩ FT.nil) ⟨138512678911, 5, [1108101431287]⟩ (FT.node FT.nil ⟨150054238909, 2, []⟩ FT.nil)) ⟨150967622881, 2, []⟩ (FT.node (FT.node FT.nil ⟨155513087881, 5, []⟩ FT.nil) ⟨156749220769, 2, []⟩ (FT.node FT.nil ⟨157647932887, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft237v : ft237.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft238 : FT := FT.node ft236 ⟨113015987857, 10, []⟩ ft237
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft238v : ft238.valid = true := by
  simp only [ft238,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft236v⟩,ft237v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft239 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨181855010263, 4, []⟩ FT.nil) ⟨184660697131, 5, []⟩ FT.nil) ⟨184730109131, 3, []⟩ (FT.node FT.nil ⟨195490777039, 4, []⟩ FT.nil)) ⟨197030068621, 3, []⟩ (FT.node (FT.node FT.nil ⟨197030118169, 3, []⟩ FT.nil) ⟨197031248383, 3, []⟩ (FT.node FT.nil ⟨205594067971, 2, []⟩ FT.nil))) ⟨206133264223, 4, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨206158036927, 7, []⟩ FT.nil) ⟨224408993059, 2, []⟩ FT.nil) ⟨255671495227, 5, [511342990453]⟩ (FT.node FT.nil ⟨257716119487, 3, []⟩ FT.nil)) ⟨264726887011, 6, [8471260384351]⟩ (FT.node (FT.node FT.nil ⟨264760216417, 5, []⟩ FT.nil) ⟨264760724923, 3, []⟩ (FT.node FT.nil ⟨272730423169, 5, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft239v : ft239.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft240 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨274842255427, 4, []⟩ FT.nil) ⟨274842255487, 10, []⟩ FT.nil) ⟨274842779647, 6, []⟩ (FT.node FT.nil ⟨274842779713, 2, []⟩ FT.nil)) ⟨276978188503, 4, [2215825508023]⟩ (FT.node (FT.node FT.nil ⟨276991573801, 2, []⟩ FT.nil) ⟨295521183281, 5, []⟩ (FT.node FT.nil ⟨295521738751, 4, []⟩ FT.nil))) ⟨297222886579, 3, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨297224067457, 5, []⟩ FT.nil) ⟨301563845923, 4, [2412510767383]⟩ (FT.node FT.nil ⟨314602358911, 3, [629204717821]⟩ FT.nil)) ⟨315255732223, 2, []⟩ (FT.node (FT.node FT.nil ⟨315336163327, 4, []⟩ FT.nil) ⟨319546754993, 4, []⟩ (FT.node FT.nil ⟨369366460927, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft240v : ft240.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft241 : FT := FT.node ft239 ⟨274827034723, 2, []⟩ ft240
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft241v : ft241.valid = true := by
  simp only [ft241,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft239v⟩,ft240v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft242 : FT := FT.node ft238 ⟨159850347163, 2, []⟩ ft241
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft242v : ft242.valid = true := by
  simp only [ft242,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft238v⟩,ft241v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft243 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨394014770167, 3, []⟩ FT.nil) ⟨394026594823, 3, []⟩ FT.nil) ⟨438819977731, 3, []⟩ (FT.node FT.nil ⟨442327621633, 2, []⟩ FT.nil)) ⟨445765168819, 2, [891530337637]⟩ (FT.node (FT.node FT.nil ⟨449396088601, 4, []⟩ FT.nil) ⟨476620003423, 5, []⟩ (FT.node FT.nil ⟨476706381889, 4, [953412763777, 3813651055111]⟩ FT.nil))) ⟨511342990453, 4, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨511405424609, 2, []⟩ FT.nil) ⟨515432239103, 2, []⟩ FT.nil) ⟨529425517147, 2, []⟩ (FT.node FT.nil ⟨590935254211, 3, []⟩ FT.nil)) ⟨603127691113, 4, []⟩ (FT.node (FT.node FT.nil ⟨629204717821, 2, []⟩ FT.nil) ⟨630671086153, 2, []⟩ (FT.node FT.nil ⟨738638561623, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft243v : ft243.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft244 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨788120474143, 2, []⟩ FT.nil) ⟨788124243601, 7, []⟩ FT.nil) ⟨788126498449, 7, [1576252996897]⟩ (FT.node FT.nil ⟨798769334767, 3, []⟩ FT.nil)) ⟨805058857087, 5, [1610117714173]⟩ (FT.node (FT.node FT.nil ⟨822335586313, 3, []⟩ FT.nil) ⟨884583096703, 5, []⟩ (FT.node FT.nil ⟨953412763777, 3, []⟩ FT.nil))) ⟨1014813587209, 6, [2029627174417]⟩ (FT.node (FT.node (FT.node FT.nil ⟨1014906748927, 2, []⟩ FT.nil) ⟨1059042438529, 4, []⟩ (FT.node FT.nil ⟨1099301897731, 3, []⟩ FT.nil)) ⟨1099376361463, 4, [8795010891703]⟩ (FT.node (FT.node FT.nil ⟨1099503239167, 9, []⟩ FT.nil) ⟨1108101431287, 2, []⟩ (FT.node FT.nil ⟨1270991743403, 2, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft244v : ft244.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft245 : FT := FT.node ft243 ⟨781901184607, 6, []⟩ ft244
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft245v : ft245.valid = true := by
  simp only [ft245,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft243v⟩,ft244v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft246 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨1576252996897, 8, [50440095900703]⟩ FT.nil) ⟨1610117714173, 4, []⟩ FT.nil) ⟨1786379223043, 2, []⟩ (FT.node FT.nil ⟨1836648934849, 2, [3673297869697]⟩ FT.nil)) ⟨1955264889913, 3, []⟩ (FT.node (FT.node FT.nil ⟨2029627174417, 6, []⟩ FT.nil) ⟨2117831362687, 7, []⟩ (FT.node FT.nil ⟨2118069106561, 3, []⟩ FT.nil))) ⟨2198724937891, 2, []⟩ (FT.node (FT.node (FT.node (FT.node FT.nil ⟨2198818259327, 5, [8795273037307]⟩ FT.nil) ⟨2199001759777, 5, []⟩ FT.nil) ⟨2199006445567, 3, []⟩ (FT.node FT.nil ⟨2429644513633, 3, []⟩ FT.nil)) ⟨2522165101123, 3, []⟩ (FT.node (FT.node FT.nil ⟨2522683970689, 6, []⟩ FT.nil) ⟨3297972719617, 4, [6595945439233]⟩ (FT.node FT.nil ⟨3297972849151, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft246v : ft246.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft247 : FT := (FT.node (FT.node (FT.node (FT.node (FT.node FT.nil ⟨5909108364673, 4, [47272866917383]⟩ FT.nil) ⟨5910293505449, 3, []⟩ FT.nil) ⟨6255172192831, 3, []⟩ (FT.node FT.nil ⟨6304425517183, 5, []⟩ FT.nil)) ⟨6595945439233, 4, []⟩ (FT.node (FT.node FT.nil ⟨7078051971073, 3, []⟩ FT.nil) ⟨8118460307497, 3, []⟩ (FT.node FT.nil ⟨8795273037307, 3, []⟩ FT.nil))) ⟨13191992043521, 4, []⟩ (FT.node (FT.node (FT.node FT.nil ⟨15218203058183, 4, []⟩ FT.nil) ⟨17590441226591, 2, []⟩ (FT.node FT.nil ⟨28312423890943, 4, []⟩ FT.nil)) ⟨40363028774911, 4, [80726057549821]⟩ (FT.node (FT.node FT.nil ⟨50440095900703, 4, []⟩ FT.nil) ⟨70368542818303, 3, []⟩ (FT.node FT.nil ⟨80726057549821, 3, []⟩ FT.nil))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft247v : ft247.valid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft248 : FT := FT.node ft246 ⟨4727989150207, 5, []⟩ ft247
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft248v : ft248.valid = true := by
  simp only [ft248,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft246v⟩,ft247v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft249 : FT := FT.node ft245 ⟨1574105513251, 2, []⟩ ft248
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft249v : ft249.valid = true := by
  simp only [ft249,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft245v⟩,ft248v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft250 : FT := FT.node ft242 ⟨393523369531, 4, [3148186956247]⟩ ft249
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft250v : ft250.valid = true := by
  simp only [ft250,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft242v⟩,ft249v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft251 : FT := FT.node ft235 ⟨79259927167, 2, []⟩ ft250
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft251v : ft251.valid = true := by
  simp only [ft251,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft235v⟩,ft250v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft252 : FT := FT.node ft220 ⟨16525033429, 5, [132200267431]⟩ ft251
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft252v : ft252.valid = true := by
  simp only [ft252,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft220v⟩,ft251v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft253 : FT := FT.node ft189 ⟨1793496703, 3, []⟩ ft252
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft253v : ft253.valid = true := by
  simp only [ft253,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft189v⟩,ft252v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def ft254 : FT := FT.node ft126 ⟨78019429, 4, []⟩ ft253
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem ft254v : ft254.valid = true := by
  simp only [ft254,FT.valid,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,ft126v⟩,ft253v⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def familyTable : FT := ft254
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem familyTableValid : familyTable.valid = true := ft254v
end Core243Residual

/-! Certified family-cached whole-interval prime-support search. -/
namespace Core243Residual

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def rangeCandsA (T : FT) (O : List ℕ) (S N M : ℕ) : List ℕ :=
  ((List.range 5).filter (fun j => (3^j*S)%3^5 != 0)).flatMap (fun j =>
    (subProdsLe (M/3^j) O).flatMap (fun d => famCands T (3^j*d) N M))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def rangeCandsFast (T : FT) (X : List ℕ) (N M : ℕ) : List ℕ :=
  rangeCandsA T (opens X) (succProd X) N M

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem subProds_mono {N M : ℕ} (h : N ≤ M) (l : List ℕ) :
    ∀ d ∈ subProdsLe N l, d ∈ subProdsLe M l := by
  induction l with
  | nil => simp [subProdsLe]
  | cons x l ih =>
    intro d hd
    simp only [subProdsLe,List.mem_append,List.mem_filter,List.mem_map,decide_eq_true_eq] at hd ⊢
    rcases hd with hd|⟨⟨z,hz,rfl⟩,hle⟩
    · exact Or.inl (ih d hd)
    · exact Or.inr ⟨⟨z,ih z hz,rfl⟩,hle.trans h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem range_mem (T : FT) (hT : T.valid = true) {X : List ℕ} {N M p : ℕ}
    (hpp : p.Prime) (hp2 : p ≠ 2) (hpN : N ≤ p) (hpM : p < M)
    (hc : p ∈ cands X p) : p ∈ rangeCandsFast T X N M := by
  unfold cands candsA at hc
  obtain ⟨hc,_⟩ := List.mem_filter.mp hc
  obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hc
  unfold rangeCandsFast rangeCandsA
  refine List.mem_flatMap.mpr ⟨j,hj,List.mem_flatMap.mpr ⟨d,?_,?_⟩⟩
  · exact subProds_mono (Nat.div_le_div_right hpM.le) _ d hd
  · have hw : 0 < 3^j*d := by
      by_contra! hn
      rw [show 3^j*d = 0 by omega, mul_zero, Nat.zero_sub] at he
      exact hpp.ne_zero he.symm
    exact fam_mem T hT hw (by rw [mul_comm]; exact he) hpp hp2 hpN hpM

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def fastDead (X Y : List ℕ) (p : ℕ) : Bool := p == 0 || memB p X || memB p Y

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fastDead_of_dead {X Y : List ℕ} {p : ℕ} (h : dead X Y p = false) : fastDead X Y p = false := by
  simp only [dead, Bool.or_eq_false_iff] at h
  simp [fastDead,h.1.1.1,h.1.2,h.2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem range_kill {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (T : FT) (hT : T.valid = true)
    {X Y : List ℕ} {N M : ℕ} (st : St P X Y N) (hbound : lowOk X M = true)
    (hh : ∀ p ∈ rangeCandsFast T X N M, fastDead X Y p = false → St P (p::X) [] (p+1) → False) :
    False := by
  apply low_kill C (Y := Y) _ hbound
  refine ⟨st.1,st.2.1,st.2.2.1,?_⟩
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpM
    by_contra hx
    have hpN : N ≤ p := by by_contra! h; exact hx (st.2.2.2 p hp h)
    have hp2 := (C.hP p hp).1.two_le
    have hs : St P X Y p := ⟨st.1,st.2.1,st.2.2.1,fun q hq hlt => ih q hlt hq (hlt.trans hpM)⟩
    obtain ⟨hc,hd⟩ := cand_mem C hs hp (by omega) (by omega) hx
    have hs' : St P (p::X) [] (p+1) := by
      refine ⟨(incl hs hp hx).1,(incl hs hp hx).2.1,by simp,?_⟩
      intro q hq hlt
      by_cases he : q=p
      · simp [he]
      · exact List.mem_cons_of_mem _ (hs.2.2.2 q hq (by omega))
    exact hh p (range_mem T hT (C.hP p hp).1 (C.hP p hp).2 hpN hpM hc) (fastDead_of_dead hd) hs'

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def cutFrom (O : List ℕ) (S Pi : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1,N => if lowOkA O S Pi N then some N else cutFrom O S Pi f (N + max 1 (N/16))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem cutFrom_sound (O : List ℕ) (S Pi : ℕ) :
    ∀ f N M, cutFrom O S Pi f N = some M → lowOkA O S Pi M = true
  | 0,_,_,h => by simp [cutFrom] at h
  | f+1,N,M,h => by
    simp only [cutFrom] at h
    split at h
    · rename_i hlow
      cases h
      exact hlow
    · exact cutFrom_sound O S Pi f _ M h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def cutA (O : List ℕ) (S Pi N : ℕ) : Option ℕ :=
  if lowOkA O S Pi N then some N else
  let k := O.length + ledgerLeftA S
  let A := (2^64+1)*244*S
  let B := 2^64*486*Pi
  cutFrom O S Pi 128 (max N (max 5 ((2*k+4)*A/(B-A)+4)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem cutA_sound (O : List ℕ) (S Pi N M : ℕ) (h : cutA O S Pi N = some M) :
    lowOkA O S Pi M = true := by
  unfold cutA at h
  split at h
  · rename_i hlo
    cases h
    exact hlo
  · exact cutFrom_sound O S Pi 128 _ M h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def fastSearch (T : FT) (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_,_,_ => false
  | f+1,X,Y,N,O,S,Pi =>
    upOkA Pi S || reserveOk X S ||
    holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
    match cutA O S Pi N with
    | none => false
    | some M => (rangeCandsA T O S N M).all (fun p => fastDead X Y p ||
        fastSearch T holes f (p::X) [] (p+1) (opensCons p X O) ((p+1)*S) (p*Pi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fastSound {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (T : FT) (hT : T.valid = true)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ f X Y N O S Pi, O = opens X → S = succProd X → Pi = X.prod →
      fastSearch T holes f X Y N O S Pi = true → St P X Y N → False
  | 0,_,_,_,_,_,_,_,_,_,h,_ => by simp [fastSearch] at h
  | f+1,X,Y,N,O,S,Pi,hO,hS,hPi,h,st => by
    subst hO hS hPi
    unfold fastSearch at h
    rw [Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at h
    rcases h with ((h|h)|h)|h
    · exact up_kill C st h
    · exact reserve_kill C st h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx,hy,hn⟩,hm,he⟩ := h
      rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,beq_iff_eq] at he
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
      exact hh _ _ _ hm st
    · split at h
      · contradiction
      · rename_i M hM
        apply range_kill C T hT st (cutA_sound _ _ _ _ _ hM)
        intro p hp hd hs
        have hgood := List.all_eq_true.mp h p hp
        rw [hd, Bool.false_or] at hgood
        exact fastSound C T hT holes hh f _ _ _ _ _ _ (opens_cons p X).symm rfl rfl hgood hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fastChunk {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (T : FT) (hT : T.valid = true)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ)
    (h : fastSearch T holes f X Y N (opens X) (succProd X) X.prod = true) : St P X Y N → False :=
  fastSound C T hT holes hh f X Y N _ _ _ rfl rfl rfl h

end Core243Residual

/-! Complete family-cached residual certificate. -/
namespace Core243Residual
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [8191, 257, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [8191, 257, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1048448 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1048448 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [98047, 9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 98048 → False := by
  refine fastChunk C familyTable familyTableValid [([1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 1048448)] ?_ 128 [98047, 9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 98048 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc1 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [131071, 9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc4 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [50221, 25111, 16381, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 50222 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [50221, 25111, 16381, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 50222 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc5 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 9344 → False := by
  refine fastChunk C familyTable familyTableValid [([98047, 9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 98048), ([131071, 9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072)] ?_ 128 [9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 9344 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · cases h
      exact fc2 C
    · cases h
      exact fc3 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc6 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 → False := by
  refine fastChunk C familyTable familyTableValid [([9343, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 9344), ([50221, 25111, 16381, 8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 50222)] ?_ 128 [8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · cases h
      exact fc5 C
    · cases h
      exact fc4 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc7 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [97927, 12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 97928 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [97927, 12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 97928 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc8 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 12242 → False := by
  refine fastChunk C familyTable familyTableValid [([97927, 12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 97928)] ?_ 128 [12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 12242 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc7 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc9 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 6267368 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 6267368 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc10 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 11744 → False := by
  refine fastChunk C familyTable familyTableValid [([6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 6267368)] ?_ 128 [11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 11744 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc9 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc11 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [7591, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 7592 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [7591, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 7592 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc12 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [6277, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 6278 → False := by
  refine fastChunk C familyTable familyTableValid [([12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 12242)] ?_ 128 [6277, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 6278 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc8 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc13 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 3062 → False := by
  refine fastChunk C familyTable familyTableValid [([7591, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 7592), ([6277, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 6278), ([11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 11744)] ?_ 128 [3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 3062 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · cases h
      exact fc11 C
    · cases h
      exact fc12 C
    · cases h
      exact fc10 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc14 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1532 → False := by
  refine fastChunk C familyTable familyTableValid [([3061, 1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 3062)] ?_ 128 [1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1532 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc13 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc15 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [257, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 258 → False := by
  refine fastChunk C familyTable familyTableValid [([8191, 257, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 8192)] ?_ 128 [257, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 258 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc0 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc16 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [1048573, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1048574 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [1048573, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1048574 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc17 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [1048447, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1048448 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [1048447, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1048448 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc18 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [1572607, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1572608 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [1572607, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1572608 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc19 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524288 → False := by
  refine fastChunk C familyTable familyTableValid [([1048573, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 1048574), ([1048447, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 1048448), ([1572607, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 1572608)] ?_ 128 [524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524288 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · cases h
      exact fc16 C
    · cases h
      exact fc17 C
    · cases h
      exact fc18 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc20 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [([524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 524288)] ?_ 128 [131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc19 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc21 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [210943, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 210944 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [210943, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 210944 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc22 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 37592 → False := by
  refine fastChunk C familyTable familyTableValid [([131071, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072), ([210943, 37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 210944)] ?_ 128 [37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 37592 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · cases h
      exact fc20 C
    · cases h
      exact fc21 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc23 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 → False := by
  refine fastChunk C familyTable familyTableValid [([37591, 8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 37592)] ?_ 128 [8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc22 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc24 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [9397, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 9398 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [9397, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 9398 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc25 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [210943, 131071, 28411, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 210944 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [210943, 131071, 28411, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 210944 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc26 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [56821, 28411, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 56822 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [56821, 28411, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 56822 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc27 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 28411, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [([210943, 131071, 28411, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 210944)] ?_ 128 [131071, 28411, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc25 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc28 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [26161, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 26162 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [26161, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 26162 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc29 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 → False := by
  refine fastChunk C familyTable familyTableValid [([26161, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 26162), ([56821, 28411, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 56822), ([131071, 28411, 8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072)] ?_ 128 [8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · cases h
      exact fc28 C
    · cases h
      exact fc26 C
    · cases h
      exact fc27 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc30 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [33548287, 131071, 16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 33548288 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [33548287, 131071, 16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 33548288 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc31 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [([33548287, 131071, 16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 33548288)] ?_ 128 [131071, 16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc30 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc32 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [243871, 16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 243872 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [243871, 16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 243872 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc33 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [15241, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 15242 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [15241, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 15242 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc34 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 16382 → False := by
  refine fastChunk C familyTable familyTableValid [([131071, 16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072), ([243871, 16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 243872)] ?_ 128 [16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 16382 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · cases h
      exact fc31 C
    · cases h
      exact fc32 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc35 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [524287, 131071, 13183, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524288 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [524287, 131071, 13183, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524288 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc36 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [210943, 131071, 75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 210944 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [210943, 131071, 75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 210944 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc37 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 75182 → False := by
  refine fastChunk C familyTable familyTableValid [([210943, 131071, 75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 210944)] ?_ 128 [75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 75182 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc36 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc38 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [13183, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 13184 → False := by
  refine fastChunk C familyTable familyTableValid [([524287, 131071, 13183, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 524288)] ?_ 128 [13183, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 13184 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc35 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc39 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [131071, 11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc40 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [262111, 11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 262112 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [262111, 11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 262112 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc41 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [210943, 11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 210944 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [210943, 11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 210944 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc42 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [524221, 262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524222 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [524221, 262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524222 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc43 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 262112 → False := by
  refine fastChunk C familyTable familyTableValid [([524221, 262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 524222)] ?_ 128 [262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 262112 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc42 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc44 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 13183, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [([262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 262112)] ?_ 128 [131071, 13183, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc43 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc45 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 33023, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [131071, 33023, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc46 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [33023, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 33024 → False := by
  refine fastChunk C familyTable familyTableValid [([131071, 33023, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072)] ?_ 128 [33023, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 33024 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc45 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc47 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [53147, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 53148 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [53147, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 53148 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc48 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [131071, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc49 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [66047, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 66048 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [66047, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 66048 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc50 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [39551, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 39552 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [39551, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 39552 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc51 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 11744 → False := by
  refine fastChunk C familyTable familyTableValid [([131071, 11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072), ([262111, 11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 262112), ([210943, 11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 210944)] ?_ 128 [11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 11744 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · cases h
      exact fc39 C
    · cases h
      exact fc40 C
    · cases h
      exact fc41 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc52 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 18794 → False := by
  refine fastChunk C familyTable familyTableValid [([33023, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 33024), ([53147, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 53148), ([131071, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072), ([66047, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 66048), ([39551, 18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 39552)] ?_ 128 [18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 18794 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h
    · cases h
      exact fc46 C
    · cases h
      exact fc47 C
    · cases h
      exact fc48 C
    · cases h
      exact fc49 C
    · cases h
      exact fc50 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc53 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [262111, 131071, 11743, 9887, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 262112 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [262111, 131071, 11743, 9887, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 262112 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc54 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [1048447, 524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1048448 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [1048447, 524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 1048448 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc55 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524288 → False := by
  refine fastChunk C familyTable familyTableValid [([1048447, 524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 1048448)] ?_ 128 [524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524288 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc54 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc56 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [37591, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 37592 → False := by
  refine fastChunk C familyTable familyTableValid [([524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 524288)] ?_ 128 [37591, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 37592 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc55 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc57 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [33023, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 33024 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [33023, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 33024 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc58 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [131071, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc59 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [563663, 524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 563664 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [563663, 524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 563664 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc60 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524288 → False := by
  refine fastChunk C familyTable familyTableValid [([563663, 524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 563664)] ?_ 128 [524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524288 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc59 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc61 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [([524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 524288)] ?_ 128 [131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc60 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc62 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 37592 → False := by
  refine fastChunk C familyTable familyTableValid [([131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072)] ?_ 128 [37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 37592 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc61 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc63 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 13184 → False := by
  refine fastChunk C familyTable familyTableValid [([37591, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 37592), ([33023, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 33024), ([131071, 13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072)] ?_ 128 [13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 13184 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · cases h
      exact fc56 C
    · cases h
      exact fc57 C
    · cases h
      exact fc58 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc64 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 16382 → False := by
  refine fastChunk C familyTable familyTableValid [([37591, 16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 37592)] ?_ 128 [16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 16382 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc62 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc65 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [14207, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 14208 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [14207, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 14208 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc66 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [524287, 131071, 52321, 26161, 16381, 14207, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524288 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [524287, 131071, 52321, 26161, 16381, 14207, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 524288 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc67 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 9398 → False := by
  refine fastChunk C familyTable familyTableValid [([11743, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 11744), ([18793, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 18794), ([131071, 13183, 9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072)] ?_ 128 [9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 9398 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · cases h
      exact fc51 C
    · cases h
      exact fc52 C
    · cases h
      exact fc44 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc68 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [9887, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 9888 → False := by
  refine fastChunk C familyTable familyTableValid [([262111, 131071, 11743, 9887, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 262112)] ?_ 128 [9887, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 9888 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc53 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc69 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [13183, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 13184 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [13183, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 13184 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc70 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 11744 → False := by
  refine fastChunk C familyTable familyTableValid [([13183, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 13184), ([16381, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 16382), ([14207, 11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 14208)] ?_ 128 [11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 11744 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · cases h
      exact fc63 C
    · cases h
      exact fc64 C
    · cases h
      exact fc65 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc71 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8808 → False := by
  refine fastChunk C familyTable familyTableValid [([13183, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 13184), ([75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 75182)] ?_ 128 [8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8808 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · cases h
      exact fc38 C
    · cases h
      exact fc37 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc72 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 6144 → False := by
  refine fastChunk C familyTable familyTableValid [([8191, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 8192), ([9397, 6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 9398)] ?_ 128 [6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 6144 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · cases h
      exact fc23 C
    · cases h
      exact fc24 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc73 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 → False := by
  refine fastChunk C familyTable familyTableValid [([9397, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 9398), ([9887, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 9888), ([13183, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 13184), ([11743, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 11744), ([8807, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 8808), ([524287, 131071, 52321, 26161, 16381, 14207, 8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 524288)] ?_ 128 [8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h
    · cases h
      exact fc67 C
    · cases h
      exact fc68 C
    · cases h
      exact fc69 C
    · cases h
      exact fc70 C
    · cases h
      exact fc71 C
    · cases h
      exact fc66 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc74 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [3181, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 3182 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [3181, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 3182 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc75 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 7622 → False := by
  refine fastChunk C familyTable familyTableValid [([15241, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 15242), ([16381, 8191, 7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 16382)] ?_ 128 [7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 7622 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · cases h
      exact fc33 C
    · cases h
      exact fc34 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc76 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [8807, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8808 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [8807, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8808 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc77 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 7104 → False := by
  refine fastChunk C familyTable familyTableValid [([8191, 7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 8192)] ?_ 128 [7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 7104 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc29 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc78 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [9397, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 9398 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [9397, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 9398 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc79 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 128 → False := by
  refine fastChunk C familyTable familyTableValid [([6143, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 6144), ([8191, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 8192), ([3181, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 3182), ([7621, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 7622), ([8807, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 8808), ([7103, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 7104), ([9397, 127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 9398)] ?_ 128 [127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 128 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h
    · cases h
      exact fc72 C
    · cases h
      exact fc73 C
    · cases h
      exact fc74 C
    · cases h
      exact fc75 C
    · cases h
      exact fc76 C
    · cases h
      exact fc77 C
    · cases h
      exact fc78 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc80 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 74 → False := by
  refine fastChunk C familyTable familyTableValid [([257, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 258), ([1531, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 1532), ([8191, 733, 383, 73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 8192)] ?_ 128 [73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 74 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · cases h
      exact fc15 C
    · cases h
      exact fc14 C
    · cases h
      exact fc6 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc81 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [262111, 131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 262112 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [262111, 131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 262112 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc82 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [([262111, 131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 262112)] ?_ 128 [131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc81 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc83 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [6007, 1627, 751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 6008 → False := by
  refine fastChunk C familyTable familyTableValid [([131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072)] ?_ 128 [6007, 1627, 751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 6008 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc82 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc84 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 752 → False := by
  refine fastChunk C familyTable familyTableValid [([6007, 1627, 751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 6008)] ?_ 128 [751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 752 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc83 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc85 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [131071, 16381, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [131071, 16381, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 131072 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc86 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [262111, 131071, 18541, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 262112 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [262111, 131071, 18541, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 262112 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc87 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [52321, 26161, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 52322 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [52321, 26161, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 52322 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc88 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [18541, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 18542 → False := by
  refine fastChunk C familyTable familyTableValid [([262111, 131071, 18541, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 262112)] ?_ 128 [18541, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 18542 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc86 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc89 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 → False := by
  refine fastChunk C familyTable familyTableValid [([18541, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 18542), ([131071, 16381, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 131072), ([52321, 26161, 8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 52322)] ?_ 128 [8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 8192 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · cases h
      exact fc88 C
    · cases h
      exact fc85 C
    · cases h
      exact fc87 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc90 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 74 → False := by
  refine fastChunk C familyTable familyTableValid [([8191, 523, 131, 127, 103, 73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 8192)] ?_ 128 [73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 74 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc89 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc91 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 48 → False := by
  refine fastChunk C familyTable familyTableValid [([751, 127, 103, 47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 752)] ?_ 128 [47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 48 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fc84 C
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc92 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [47, 43, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 48 → False := by
  refine fastChunk C familyTable familyTableValid [] ?_ 128 [47, 43, 5, 7, 11, 13, 19, 23, 31, 61, 367] [] 48 ?_
  · simp
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem fc93 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [5, 7, 11, 13, 19, 23, 31, 61, 367] [3, 5503] 3 → False := by
  refine fastChunk C familyTable familyTableValid [([73, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 74), ([47, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 48), ([73, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 74), ([127, 103, 43, 37, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 128), ([47, 43, 5, 7, 11, 13, 19, 23, 31, 61, 367], [], 48)] ?_ 128 [5, 7, 11, 13, 19, 23, 31, 61, 367] [3, 5503] 3 ?_
  · intro X Y N h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h
    · cases h
      exact fc90 C
    · cases h
      exact fc91 C
    · cases h
      exact fc80 C
    · cases h
      exact fc79 C
    · cases h
      exact fc92 C
  · decide +kernel

end Core243Residual

/-! Exact residual balance bridge. -/
namespace Core243Residual
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def fixed : Finset ℕ := {5,7,11,13,19,23,31,61,367}

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem initial (b : ℕ) (U : Finset ℕ) (hb : 41 < b)
    (hU : ∀ q ∈ U, q.Prime ∧ q ∉ ({2,3,5,7,11,13,19,23,31,61,367,5503} : Finset ℕ))
    (hbe : b % 2 = 0)
    (E : (2^(23+b)+1)*(∏ q∈U,(q+1)) = 2^b*(9*367*11*13*19)*(∏ q∈U,q)) :
    ∃ P : Finset ℕ, Ctx P (23+b) ∧ St P [5,7,11,13,19,23,31,61,367] [3,5503] 3 := by
  classical
  let P := fixed ∪ U
  have hd : Disjoint fixed U := by
    rw [Finset.disjoint_left]
    intro q hq hqu
    exact (hU q hqu).2 (by
      simp [fixed] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · simp [fixed] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · refine ⟨(hU p h).1,?_⟩
      rintro rfl
      exact (hU 2 h).2 (by decide)
  have hnot (p : ℕ) (hp : p = 3 ∨ p = 5503) : p ∉ P := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · rcases hp with rfl|rfl <;> exact (by decide : _ ∉ fixed) h
    · rcases hp with rfl|rfl <;> exact (hU _ h).2 (by decide)
  have f1 : (∏ p∈fixed,(p+1)) = 2826059120640 := by decide
  have f2 : (∏ p∈fixed,p) = 1517899828445 := by decide
  have EE : (2^(23+b)+1)*244*(∏ p∈P,(p+1)) = 2^(23+b+1)*243*(∏ p∈P,p) := by
    change (2^(23+b)+1)*244*(∏ p∈fixed ∪ U,(p+1)) = 2^(23+b+1)*243*(∏ p∈fixed ∪ U,p)
    rw [Finset.prod_union hd (f := fun p => p+1),Finset.prod_union hd (f := fun p => p),f1,f2]
    have h := congrArg (fun x : ℕ => 244 * 2826059120640 * x) E
    rw [show 23+b+1 = 24+b by omega,pow_add]
    linear_combination h
  have hk : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have e : c = 3 := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow (show c ∣ 3^5 from hd))
    simp [e]
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := facts (m := 23+b) (K' := 244) hP hk EE
  have hprod0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hrhs0 : 2^(23+b+1)*243*∏ p∈P,p ≠ 0 := mul_ne_zero (by positivity) hprod0
  have hfacP : (∏ p ∈ P,p).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    obtain ⟨p,hp,hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hd
    exact hnot 3 (Or.inl rfl) (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hpd) ▸ hp)
  have h3rhs : (2^(23+b+1)*243*∏ p∈P,p).factorization 3 = 5 := by
    rw [Nat.factorization_mul (by positivity) hprod0, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by decide : (243:ℕ) ≠ 0), Finsupp.add_apply,
      hfacP, Nat.factorization_pow, Finsupp.smul_apply]
    have h23 : (2:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have h33 : (243:ℕ).factorization 3 = 5 := by
      rw [show (243:ℕ)=3^5 by decide, Nat.factorization_pow,Finsupp.smul_apply,Nat.Prime.factorization_self Nat.prime_three]; simp
    simp [h23,h33]
  have hled : ¬3^5 ∣ ∏ p∈P,(p+1) := by
    intro hd
    have hseed : 3 ∣ 2^(23+b)+1 := three_dvd_two_pow_add_one (by omega)
    have hdiv : 3^6 ∣ 2^(23+b+1)*243*∏ p∈P,p := by
      rw [← EE,show (2^(23+b)+1)*244*(∏ p∈P,(p+1)) = 244*((2^(23+b)+1)*(∏ p∈P,(p+1))) by ring]
      exact (show 3^6 ∣ (2^(23+b)+1)*(∏ p∈P,(p+1)) from by rw [show (3:ℕ)^6 = 3*3^5 by decide]; exact Nat.mul_dvd_mul hseed hd).mul_left _
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization hrhs0).mp hdiv
    omega
  have C : Ctx P (23+b) := ⟨hP,EE,by simpa using s1,by simpa using s3,by simpa using s6,
    s8 61 (by norm_num) (by decide) (by decide) (by decide),hled,by omega,hnot 5503 (Or.inr rfl)⟩
  refine ⟨P,C,?_,by decide,?_,?_⟩
  · intro p hp
    apply Finset.mem_union_left
    simpa [fixed] using hp
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    exact hnot p hp
  · intro p hp hlt
    have := (hP p hp).1.two_le
    have := (hP p hp).2
    omega

end Core243Residual

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H3 := by
  refine ⟨41,?_⟩
  intro b U _ H
  by_contra! hb
  obtain ⟨P,C,st⟩ := Core243Residual.initial b U hb H.1 H.2.2.1 H.2.2.2.2
  exact Core243Residual.fc93 C st
