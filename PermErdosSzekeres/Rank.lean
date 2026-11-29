module

public import PermErdosSzekeres.Patterns
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace PermErdosSzekeres

variable {n : ℕ} {β : Type*} [LinearOrder β]

def EndChain (v : Fin n → β) (i : Fin n) (t : Finset (Fin n)) : Prop :=
  i ∈ t ∧ (∀ x ∈ t, x ≤ i) ∧ StrictMonoOn v (t : Set (Fin n))

noncomputable def chains (v : Fin n → β) (i : Fin n) : Finset (Finset (Fin n)) := by
  classical exact Finset.univ.filter (EndChain v i)

noncomputable def rank (v : Fin n → β) (i : Fin n) := (chains v i).sup Finset.card

theorem rank_spec (v : Fin n → β) (i : Fin n) :
    ∃ t, EndChain v i t ∧ t.card = rank v i := by
  classical
  have h : {i} ∈ chains v i := by simp [chains, EndChain]
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup (chains v i) ⟨_, h⟩ Finset.card
  exact ⟨t, (Finset.mem_filter.mp ht).2, he.symm⟩

theorem rank_pos (v : Fin n → β) (i : Fin n) : 0 < rank v i := by
  obtain ⟨t, ht, he⟩ := rank_spec v i
  rw [← he]
  exact Finset.card_pos.mpr ⟨i, ht.1⟩

theorem rank_lt_of_lt {v : Fin n → β} {i j : Fin n} (h : i < j) (hv : v i < v j) :
    rank v i < rank v j := by
  classical
  obtain ⟨t, ⟨hi, hm, hs⟩, he⟩ := rank_spec v i
  have hj : j ∉ t := fun hj => h.not_ge (hm _ hj)
  have hg : ∀ x ∈ t, v x < v j := by
    intro x hx
    exact (hs.monotoneOn hx hi (hm x hx)).trans_lt hv
  have hnew : insert j t ∈ chains v j := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self .., ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (hm _ hx).trans h.le
    · intro a ha b hb hab
      have ha' := Finset.mem_insert.mp ha
      have hb' := Finset.mem_insert.mp hb
      rcases ha' with rfl | ha'
      · rcases hb' with rfl | hb'
        · exact (lt_irrefl _ hab).elim
        · exact (hab.not_ge ((hm _ hb').trans h.le)).elim
      · rcases hb' with rfl | hb'
        · exact hg _ ha'
        · exact hs ha' hb' hab
  have hb : (insert j t).card ≤ rank v j := Finset.le_sup hnew
  simpa [Finset.card_insert_of_notMem hj, he, Nat.succ_le_iff] using hb

theorem contains_inc_of_chain {k : ℕ} {p : Equiv.Perm (Fin n)} {t : Finset (Fin n)}
    (ht : k ≤ t.card) (hs : StrictMonoOn p (t : Set (Fin n))) : Contains p (incPattern k) := by
  let f := t.orderEmbOfCardLe ht
  have hm : StrictMono (fun i => p (f i)) := fun i j h =>
    hs (t.orderEmbOfCardLe_mem ht i) (t.orderEmbOfCardLe_mem ht j) (f.strictMono h)
  exact ⟨f, fun _ _ => hm.lt_iff_lt.symm⟩

theorem contains_dec_of_chain {k : ℕ} {p : Equiv.Perm (Fin n)} {t : Finset (Fin n)}
    (ht : k ≤ t.card) (hs : StrictAntiOn p (t : Set (Fin n))) : Contains p (decPattern k) := by
  let f := t.orderEmbOfCardLe ht
  have hm : StrictAnti (fun i => p (f i)) := fun i j h =>
    hs (t.orderEmbOfCardLe_mem ht i) (t.orderEmbOfCardLe_mem ht j) (f.strictMono h)
  exact ⟨f, fun i j => Fin.rev_lt_rev.trans hm.lt_iff_gt.symm⟩

theorem erdos_szekeres_av_zero (k n : ℕ) (hk : 1 ≤ k) (hn : (k - 1)^2 + 1 ≤ n) :
    avCountPair (incPattern k) (decPattern k) n = 0 := by
  apply Nat.card_eq_zero.mpr (Or.inl ⟨?_⟩)
  rintro ⟨p, ha, hd⟩
  let u : Fin n → (Fin n)ᵒᵈ := fun i => OrderDual.toDual (p i)
  have h₁ (i) : rank (β := Fin n) p i < k := by
    obtain ⟨t, ht, he⟩ := rank_spec (β := Fin n) p i
    exact lt_of_not_ge fun h => ha (contains_inc_of_chain (he ▸ h) ht.2.2)
  have h₂ (i) : rank u i < k := by
    obtain ⟨t, ht, he⟩ := rank_spec u i
    exact lt_of_not_ge fun h => hd (contains_dec_of_chain (he ▸ h) ht.2.2)
  let tag (i : Fin n) : Fin (k-1) × Fin (k-1) :=
    (⟨rank (β := Fin n) p i - 1, by have := h₁ i; have := rank_pos (β := Fin n) p i; omega⟩,
     ⟨rank u i - 1, by have := h₂ i; have := rank_pos u i; omega⟩)
  have hdiff {i j : Fin n} (h : i < j) : tag i ≠ tag j := by
    intro he
    have hL := congrArg (fun x : Fin (k-1) × Fin (k-1) => x.1.val) he
    have hR := congrArg (fun x : Fin (k-1) × Fin (k-1) => x.2.val) he
    dsimp only [tag] at hL hR
    rcases lt_or_gt_of_ne (p.injective.ne h.ne) with hval | hval
    · have := rank_lt_of_lt h hval
      have := rank_pos (β := Fin n) p i
      omega
    · have := rank_lt_of_lt (v := u) h hval
      have := rank_pos u i
      omega
  have hj : Function.Injective tag := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => hdiff h he.symm) (le_of_not_gt fun h => hdiff h he)
  have bound := Fintype.card_le_of_injective tag hj
  simp only [Fintype.card_fin, Fintype.card_prod] at bound
  rw [pow_two] at hn
  omega

end PermErdosSzekeres
