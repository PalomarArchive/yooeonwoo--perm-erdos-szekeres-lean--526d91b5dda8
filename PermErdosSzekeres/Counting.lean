module

public import PermErdosSzekeres.Structure
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace PermErdosSzekeres

variable {n d : ℕ} {p q : Equiv.Perm (Fin n)}

noncomputable def low (p : Equiv.Perm (Fin n)) (d : ℕ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i => i ∉ high p d ∧ i.rev ∉ high (permRev p) d

@[simp] theorem mem_low {i : Fin n} :
    i ∈ low p d ↔ i ∉ high p d ∧ i.rev ∉ high (permRev p) d := by
  classical simp [low]

theorem low_card (p : Equiv.Perm (Fin n)) (d : ℕ) : (low p d).card ≤ d^2 := by
  classical
  let tag (i : low p d) : Fin d × Fin d :=
    (⟨rank (β := Fin n) p i.val - 1, by
      have h := (mem_low.mp i.2).1
      have := rank_pos (β := Fin n) p i.val
      simp only [mem_high, not_lt] at h; omega⟩,
     ⟨rank (β := Fin n) (permRev p) i.val.rev - 1, by
      have h := (mem_low.mp i.2).2
      have := rank_pos (β := Fin n) (permRev p) i.val.rev
      simp only [mem_high, not_lt] at h; omega⟩)
  have hdiff {i j : low p d} (h : i.val < j.val) : tag i ≠ tag j := by
    intro he
    have h₁ := congrArg (fun x : Fin d × Fin d => x.1.val) he
    have h₂ := congrArg (fun x : Fin d × Fin d => x.2.val) he
    dsimp only [tag] at h₁ h₂
    rcases lt_or_gt_of_ne (p.injective.ne h.ne) with hv | hv
    · have := rank_lt_of_lt h hv
      have := rank_pos (β := Fin n) p i.val
      omega
    · have := rank_lt_of_lt (v := permRev p) (Fin.rev_lt_rev.mpr h) (by simpa using hv)
      have := rank_pos (β := Fin n) (permRev p) j.val.rev
      omega
  have inj : Function.Injective tag := by
    intro i j he
    apply Subtype.ext
    exact le_antisymm (le_of_not_gt fun h => hdiff h he.symm) (le_of_not_gt fun h => hdiff h he)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, pow_two] using Fintype.card_le_of_injective tag inj

private def revSet (s : Finset (Fin n)) := s.image Fin.rev

@[simp] private theorem mem_revSet {s : Finset (Fin n)} {i : Fin n} : i ∈ revSet s ↔ i.rev ∈ s := by
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    simpa using hj
  · intro hi
    exact Finset.mem_image.mpr ⟨_,hi,Fin.rev_rev _⟩

theorem high_records_card (hd : 0 < d) (H : Good p d) :
    (records p (high p d)).card ≤ d := by
  classical
  let s := records p (high p d)
  let t := revSet s
  have hcard : t.card = s.card := Finset.card_image_of_injective _ Fin.rev_injective
  by_cases hne : t.Nonempty
  · have hm : StrictMonoOn (permRev p) (t : Set (Fin n)) := fun _ hi _ hj hij =>
      records_anti p (high p d) (mem_revSet.mp hj) (mem_revSet.mp hi) (Fin.rev_lt_rev.mpr hij)
    have hi : (t.max' hne).rev ∈ high p d := (Finset.mem_filter.mp (mem_revSet.mp (t.max'_mem hne))).1
    have hn := high_disjoint hd H hi
    simp only [Fin.rev_rev, mem_high, not_lt] at hn
    exact hcard ▸ (rank_le_at_max hne hm).trans hn
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hz] at hcard
    change s.card ≤ d
    omega

private noncomputable def cut (p : Equiv.Perm (Fin n)) (d : ℕ) : Fin (n+1) :=
  if h : (high p d).Nonempty then ((high p d).min' h).castSucc else Fin.last n

private theorem high_iff_cut (hd : 0 < d) (H : Good p d) (i : Fin n) :
    i ∈ high p d ↔ i ∉ low p d ∧ cut p d ≤ i.castSucc := by
  constructor
  · intro hi
    have hn : (high p d).Nonempty := ⟨_,hi⟩
    exact ⟨fun h => (mem_low.mp h).1 hi, by simpa [cut, hn] using (high p d).min'_le i hi⟩
  · rintro ⟨hl,hc⟩
    by_contra hh
    have hback : i.rev ∈ high (permRev p) d := Classical.byContradiction fun h => hl (mem_low.mpr ⟨hh,h⟩)
    by_cases hn : (high p d).Nonempty
    · have hv := high_ordered hd H ((high p d).min'_mem hn) hback
      simp [cut, hn, hv.not_ge] at hc
    · simp [cut, hn, (Fin.castSucc_lt_last i).not_ge] at hc

private theorem high_rev_image {d : ℕ} (hd : 0 < d) (H : Good p d) {v : Fin n} :
    v ∈ (high (permRev p) d).image (permRev p) ↔
      v ∉ (low p d).image p ∧ v ∉ (high p d).image p := by
  have mem (s : Finset (Fin n)) : v ∈ s.image p ↔ p.symm v ∈ s := by
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      simpa using hi
    · intro h
      exact Finset.mem_image.mpr ⟨_,h,p.apply_symm_apply _⟩
  rw [mem, mem]
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    simp only [permRev_apply, Equiv.symm_apply_apply]
    exact ⟨fun h => (mem_low.mp h).2 (by simpa using hj), fun h => high_disjoint hd H h (by simpa using hj)⟩
  · rintro ⟨hl,hb⟩
    have hc : (p.symm v).rev ∈ high (permRev p) d :=
      Classical.byContradiction fun h => hl (mem_low.mpr ⟨hb,h⟩)
    exact Finset.mem_image.mpr ⟨_,hc,by simp⟩

/-- The cut separates the two high parts. The graph of the low part, the set
of high forward values, and the two record graphs determine the permutation. -/
private abbrev Codes (n d : ℕ) :=
  Fin (n+1) × BoundedSet (Fin n × Fin n) (d^2) × Finset (Fin n) ×
  BoundedSet (Fin n × Fin n) d × BoundedSet (Fin n × Fin n) d

private noncomputable def encode (hd : 0 < d) (x : {p : Equiv.Perm (Fin n) // Good p d}) : Codes n d :=
  let p := x.val
  let recs (q : Equiv.Perm (Fin n)) (h : Good q d) : BoundedSet (Fin n × Fin n) d :=
    ⟨graph q (records q (high q d)), (graph_card ..).le.trans (high_records_card hd h)⟩
  (cut p d, ⟨graph p (low p d), (graph_card ..).le.trans (low_card ..)⟩,
   (high p d).image p, recs p x.2, recs (permRev p) x.2.rev)

private theorem encode_inj (hd : 0 < d) : Function.Injective (encode (n := n) hd) := by
  rintro ⟨p,hp⟩ ⟨q,hq⟩ h
  obtain ⟨hc,h⟩ := Prod.mk.inj h
  obtain ⟨ha,h⟩ := Prod.mk.inj h
  obtain ⟨hb,h⟩ := Prod.mk.inj h
  obtain ⟨hr,hr'⟩ := Prod.mk.inj h
  have hg : graph p (low p d) = graph q (low q d) := congrArg Subtype.val ha
  have hl : low p d = low q d := Finset.ext fun i => ⟨fun h => (graph_agree hg h).1,
    fun h => (graph_agree hg.symm h).1⟩
  have hh : high p d = high q d := by
    ext i
    rw [high_iff_cut hd hp, high_iff_cut hd hq, hl, hc]
  have hh' : high (permRev p) d = high (permRev q) d := by
    ext i
    have aux (r : Equiv.Perm (Fin n)) (H : Good r d) :
        i ∈ high (permRev r) d ↔ i.rev ∉ low r d ∧ i.rev ∉ high r d := by
      simp only [mem_low, Fin.rev_rev]
      constructor
      · intro h
        exact ⟨fun hh => hh.2 h, fun hi => high_disjoint hd H hi (by simpa using h)⟩
      · tauto
    rw [aux p hp, aux q hq, hh, hl]
  have hrec : graph p (records p (high p d)) = graph q (records q (high q d)) := congrArg Subtype.val hr
  have hrec' : graph (permRev p) (records (permRev p) (high (permRev p) d)) =
      graph (permRev q) (records (permRev q) (high (permRev q) d)) := congrArg Subtype.val hr'
  have hav : (low p d).image p = (low q d).image q := by
    rw [←hl]
    exact Finset.image_congr fun i hi => (graph_agree hg hi).2
  have hcv : (high (permRev p) d).image (permRev p) = (high (permRev q) d).image (permRev q) := by
    ext i
    rw [high_rev_image hd hp, high_rev_image hd hq, hav, hb]
  have hB := eqOn_of_records (high_no132 hp) (hh ▸ high_no132 hq)
    (hh ▸ hb) (hh ▸ hrec)
  have hC := eqOn_of_records (high_no132 hp.rev) (hh' ▸ high_no132 hq.rev)
    (hh' ▸ hcv) (hh' ▸ hrec')
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ high p d
  · exact hB i hi
  by_cases hj : i.rev ∈ high (permRev p) d
  · simpa using hC i.rev hj
  exact (graph_agree hg (mem_low.mpr ⟨hi,hj⟩)).2

theorem symmetric_count_bound (n d : ℕ) (hd : 0 < d) :
    avCountPair (sigmaPattern (d+2)) (permRev (sigmaPattern (d+2))) n ≤
      (n+1) * (n*n+1)^(d^2) * 2^n * (n*n+1)^d * (n*n+1)^d := by
  classical
  have hA := card_boundedSet (Fin n × Fin n) (d^2)
  have hB := card_boundedSet (Fin n × Fin n) d
  simp only [Fintype.card_prod, Fintype.card_fin] at hA hB
  apply (Nat.card_le_card_of_injective _ (encode_inj (n := n) hd)).trans
  simp only [Codes, Nat.card_prod, Nat.card_fin]
  rw [show Nat.card (Finset (Fin n)) = 2^n by simp [Nat.card_eq_fintype_card]]
  rw [show (n+1) * (n*n+1)^(d^2) * 2^n * (n*n+1)^d * (n*n+1)^d =
    (n+1) * ((n*n+1)^(d^2) * (2^n * ((n*n+1)^d * (n*n+1)^d))) by ring]
  gcongr

end PermErdosSzekeres
