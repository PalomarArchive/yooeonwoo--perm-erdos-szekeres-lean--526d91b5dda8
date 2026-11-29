module

public import PermErdosSzekeres.Records
public import PermErdosSzekeres.Insertion

@[expose] public section

namespace PermErdosSzekeres

variable {n d : ℕ} {p : Equiv.Perm (Fin n)}

@[simp] theorem permRev_apply (i : Fin n) : permRev p i = p i.rev := rfl

@[simp] theorem permRev_involutive (p : Equiv.Perm (Fin n)) : permRev (permRev p) = p :=
  Equiv.ext fun i => by simp

theorem rev_contains {k : ℕ} {s : Equiv.Perm (Fin k)} (h : Contains p s) :
    Contains (permRev p) (permRev s) := by
  obtain ⟨f,hf⟩ := h
  let g : Fin k → Fin n := fun i => (f i.rev).rev
  have hm : StrictMono g := fun _ _ hij => Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr hij))
  exact ⟨OrderEmbedding.ofStrictMono g hm, fun i j => by simpa [g] using hf i.rev j.rev⟩

theorem reverse_avoids {k : ℕ} {s : Equiv.Perm (Fin k)} (h : Avoids p (permRev s)) :
    Avoids (permRev p) s := fun hc => h (by simpa using rev_contains hc)

private def appendPoint {m : ℕ} (f : Fin m ↪o Fin n) (b : Fin n) (hb : ∀ i, f i < b) :
    Fin (m+1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (Fin.snoc (α := fun _ => Fin n) f b) (by
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [not_lt_of_ge (Fin.le_last _), hb])

@[simp] private theorem appendPoint_last {m : ℕ} (f : Fin m ↪o Fin n) (b : Fin n) (h) :
    appendPoint f b h (Fin.last m) = b := by
  change Fin.snoc (α := fun _ => Fin n) f b (Fin.last m) = b
  simp

@[simp] private theorem appendPoint_old {m : ℕ} (f : Fin m ↪o Fin n) (b : Fin n) (h) (i : Fin m) :
    appendPoint f b h i.castSucc = f i := by
  change Fin.snoc (α := fun _ => Fin n) f b i.castSucc = f i
  simp

private theorem appendPoint_lt {m : ℕ} (f : Fin m ↪o Fin n) {b c : Fin n} (h) (hbc : b < c) :
    ∀ i, appendPoint f b h i < c := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa using hbc
  | cast i => simpa using (h i).trans hbc

theorem sigma_of_rank {a b c : Fin n} (hd : d ≤ rank (β := Fin n) p a)
    (hab : a < b) (hbc : b < c) (hac : p a < p c) (hcb : p c < p b) :
    Contains p (sigmaPattern (d+2)) := by
  obtain ⟨t, ⟨ha,ht,hm⟩, he⟩ := rank_spec (β := Fin n) p a
  let f := t.orderEmbOfCardLe (he ▸ hd)
  have hmem (i : Fin d) : f i ∈ t := t.orderEmbOfCardLe_mem _ _
  have hpos (i) : f i < b := (ht _ (hmem i)).trans_lt hab
  let u := appendPoint (appendPoint f b hpos) c (appendPoint_lt f hpos hbc)
  let g := OrderEmbedding.ofStrictMono (fun i => p (f i)) (fun i j hij => hm (hmem i) (hmem j) (f.strictMono hij))
  have hval (i) : g i < p c := (hm.monotoneOn (hmem i) ha (ht _ (hmem i))).trans_lt hac
  let v := appendPoint (appendPoint g (p c) hval) (p b) (appendPoint_lt g hval hcb)
  have hv (i) : p (u i) = v (sigmaPattern (d+2) i) := by
    change _ = v (Equiv.swap (Fin.last d).castSucc (Fin.last (d+1)) i)
    induction i using Fin.lastCases with
    | last => simp [u,v]
    | cast i =>
      induction i using Fin.lastCases with
      | last => simp [u,v]
      | cast i =>
        have hx : i.castSucc.castSucc ≠ (Fin.last d).castSucc := by simp
        have hy : i.castSucc.castSucc ≠ Fin.last (d+1) := Fin.castSucc_ne_last _
        simp [Equiv.swap_apply_of_ne_of_ne hx hy, u,v,g]
        rfl
  exact ⟨u, fun i j => by rw [hv,hv]; exact v.strictMono.lt_iff_lt.symm⟩

theorem rank_le_at_max {v : Fin n → Fin n} {t : Finset (Fin n)} (ht : t.Nonempty)
    (hm : StrictMonoOn v (t : Set (Fin n))) : t.card ≤ rank v (t.max' ht) := by
  classical
  apply Finset.le_sup (f := Finset.card)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.max'_mem ht, fun i hi => t.le_max' i hi, hm⟩

theorem preceding_rank {v : Fin n → Fin n} {i : Fin n} (hd : 0 < d) (h : d < rank v i) :
    ∃ a, a < i ∧ v a < v i ∧ d ≤ rank v a := by
  obtain ⟨t, ⟨hi,ht,hm⟩, he⟩ := rank_spec v i
  let s := t.erase i
  have hcard : s.card = t.card - 1 := Finset.card_erase_of_mem hi
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : s ⊆ t := Finset.erase_subset ..
  let a := s.max' hne
  have ha : a ∈ s := s.max'_mem hne
  have hai : a < i := lt_of_le_of_ne (ht a (hsub ha)) (Finset.ne_of_mem_erase ha)
  exact ⟨a, hai, hm (hsub ha) hi hai, (show d ≤ s.card by omega).trans
    (rank_le_at_max hne (hm.mono hsub))⟩

noncomputable def high (p : Equiv.Perm (Fin n)) (d : ℕ) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => d < rank (β := Fin n) p i)

@[simp] theorem mem_high {i : Fin n} : i ∈ high p d ↔ d < rank (β := Fin n) p i := by
  classical simp [high]

def Good (p : Equiv.Perm (Fin n)) (d : ℕ) : Prop :=
  Avoids p (sigmaPattern (d+2)) ∧ Avoids p (permRev (sigmaPattern (d+2)))

theorem Good.rev (h : Good p d) : Good (permRev p) d :=
  ⟨reverse_avoids h.2, reverse_avoids (by simpa using h.1)⟩

/-- Long chains arriving at a position from each side supply two predecessors.
Their value order decides which of the forbidden patterns occurs. -/
theorem high_disjoint (hd : 0 < d) (H : Good p d) {i : Fin n} (hi : i ∈ high p d) :
    i.rev ∉ high (permRev p) d := by
  intro hj
  obtain ⟨a,hai,hpa,ha⟩ := preceding_rank hd (mem_high.mp hi)
  obtain ⟨b,hbi,hpb,hb⟩ := preceding_rank hd (mem_high.mp hj)
  have hib : i < b.rev := by simpa using Fin.rev_lt_rev.mpr hbi
  have hia : i.rev < a.rev := Fin.rev_lt_rev.mpr hai
  have hv : p b.rev < p i := by simpa using hpb
  rcases lt_or_gt_of_ne (p.injective.ne (hai.trans hib).ne) with h | h
  · exact H.1 (sigma_of_rank ha hai hib h hv)
  · exact H.rev.1 (sigma_of_rank hb hbi hia (by simpa using h) (by simpa using hpa))

theorem high_ordered (hd : 0 < d) (H : Good p d) {i j : Fin n}
    (hi : i ∈ high p d) (hj : j.rev ∈ high (permRev p) d) : j < i := by
  by_contra! h
  rcases h.eq_or_lt with rfl | h
  · exact high_disjoint hd H hi hj
  rcases lt_or_gt_of_ne (p.injective.ne h.ne) with hv | hv
  · exact high_disjoint hd H (mem_high.mpr ((mem_high.mp hi).trans (rank_lt_of_lt h hv))) hj
  · apply high_disjoint hd H hi
    apply mem_high.mpr
    exact (mem_high.mp hj).trans (rank_lt_of_lt (Fin.rev_lt_rev.mpr h) (by simpa using hv))

theorem high_no132 (H : Good p d) : No132On p (high p d) :=
  fun _ ha _ _ _ _ hab hbc hac hcb => H.1 (sigma_of_rank (mem_high.mp ha).le hab hbc hac hcb)

end PermErdosSzekeres
