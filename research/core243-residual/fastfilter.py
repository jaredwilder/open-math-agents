from pathlib import Path
s=Path('ResidualTable.lean').read_text()
a=s.index('def firstLive');b=s.index('/-- The weight',a)
s=s[:a]+'''def firstLive (X Y : List ℕ) (_f : ℕ) (l : List ℕ) : Option (ℕ × List ℕ) :=
  let live := l.filter (fun v => !(dead X Y v))
  match minOpt live with
  | none => none
  | some v => some (v, live.filter (fun u => u != v))

'''+s[b:]
a=s.index('theorem firstLive_some');b=s.index('theorem dvd_of_primes',a)
s=s[:a]+'''theorem firstLive_some (X Y : List ℕ) (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ)
    (h : firstLive X Y f l = some (y, r)) :
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l := by
  unfold firstLive at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i v hv
    rw [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨hvl,hmin⟩ := minOpt_some _ _ hv
    have hvd := List.mem_filter.mp hvl
    refine ⟨hvd.1,by simpa using hvd.2,?_,?_,?_⟩
    · intro w hw hwd
      exact hmin w (List.mem_filter.mpr ⟨hw,by simp [hwd]⟩)
    · intro w hw hwd hwy
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw,by simp [hwd]⟩,by simp [hwy]⟩
    · intro w hw
      exact (List.mem_filter.mp (List.mem_filter.mp hw).1).1

theorem firstLive_none (X Y : List ℕ) (f : ℕ) (l : List ℕ) (_hf : l.length < f)
    (h : firstLive X Y f l = none) : ∀ v ∈ l, dead X Y v = true := by
  unfold firstLive at h
  dsimp only at h
  split at h
  · rename_i hn
    have hz := minOpt_none _ hn
    intro v hv
    by_contra hh
    have hv' : v ∈ l.filter (fun v => !(dead X Y v)) :=
      List.mem_filter.mpr ⟨hv,by simp [hh]⟩
    rw [hz] at hv'
    contradiction
  · contradiction

'''+s[b:]
Path('ResidualFast.lean').write_text(s)
