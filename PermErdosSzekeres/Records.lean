module

public import PermErdosSzekeres.Rank
public import PermErdosSzekeres.Triples
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace PermErdosSzekeres

variable {n : ℕ}

abbrev BoundedSet (α : Type*) (d : ℕ) := {s : Finset α // s.card ≤ d}

private noncomputable def padded {α : Type*} {d : ℕ} (s : BoundedSet α d) (j : Fin d) :
    Option α :=
  if h : j.val < s.val.card then some ((s.val.equivFin.symm ⟨j.val,h⟩).val) else none

private theorem mem_iff_padded {α : Type*} {d : ℕ} (s : BoundedSet α d) (a : α) :
    a ∈ s.val ↔ ∃ j, padded s j = some a := by
  constructor
  · intro ha
    let j := s.val.equivFin ⟨a,ha⟩
    exact ⟨⟨j.val, j.isLt.trans_le s.2⟩, by simp [padded, j.isLt, j]⟩
  · rintro ⟨j,hj⟩
    unfold padded at hj
    split at hj
    · cases hj
      exact Subtype.property _
    · contradiction

theorem card_boundedSet (α : Type*) [Fintype α] (d : ℕ) :
    Nat.card (BoundedSet α d) ≤ (Fintype.card α + 1)^d := by
  classical
  have inj : Function.Injective (padded (α := α) (d := d)) := by
    intro s t h
    apply Subtype.ext
    ext a
    rw [mem_iff_padded, mem_iff_padded, h]
  simpa [Nat.card_eq_fintype_card, Fintype.card_pi_const] using Nat.card_le_card_of_injective _ inj

def No132On (p : Equiv.Perm (Fin n)) (t : Finset (Fin n)) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a < b → b < c → p a < p c → p c < p b → False

def records (p : Equiv.Perm (Fin n)) (t : Finset (Fin n)) : Finset (Fin n) :=
  t.filter fun i => ∀ a ∈ t, a < i → p i < p a

def graph (p : Equiv.Perm (Fin n)) (t : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  t.image fun i => (i, p i)

theorem graph_card (p : Equiv.Perm (Fin n)) (t : Finset (Fin n)) :
    (graph p t).card = t.card :=
  Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

theorem graph_agree {p q : Equiv.Perm (Fin n)} {s t : Finset (Fin n)}
    (h : graph p s = graph q t) {i : Fin n} (hi : i ∈ s) : i ∈ t ∧ p i = q i := by
  have hx : (i, p i) ∈ graph q t := h ▸ Finset.mem_image_of_mem _ hi
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hx
  obtain ⟨rfl, hval⟩ := Prod.mk.inj he
  exact ⟨hj,hval.symm⟩

theorem records_anti (p : Equiv.Perm (Fin n)) (t : Finset (Fin n)) :
    StrictAntiOn p (records p t : Set (Fin n)) :=
  fun _ ha _ hb hab => (Finset.mem_filter.mp hb).2 _ (Finset.mem_filter.mp ha).1 hab

private theorem no_smaller_at_difference {p q : Equiv.Perm (Fin n)} {t : Finset (Fin n)}
    (hq : No132On q t) (hv : t.image p = t.image q)
    (hg : graph p (records p t) = graph q (records q t)) {i} (hi : i ∈ t)
    (prev : ∀ j < i, j ∈ t → p j = q j) (hlt : p i < q i) : False := by
  have hn : i ∉ records p t := fun h => hlt.ne (graph_agree hg h).2
  obtain ⟨a,ha,hai,hpa⟩ : ∃ a ∈ t, a < i ∧ p a < p i := by
    by_contra! h
    apply hn
    exact Finset.mem_filter.mpr ⟨hi, fun a ha hai =>
      lt_of_le_of_ne (h a ha hai) (p.injective.ne hai.ne')⟩
  have hh : p i ∈ t.image q := hv ▸ Finset.mem_image_of_mem p hi
  obtain ⟨j,hj,hv'⟩ := Finset.mem_image.mp hh
  have hij : i < j := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact h
    · exact (hlt.ne hv'.symm).elim
    · exact (h.ne (p.injective ((prev j h hj).trans hv'))).elim
  exact hq _ ha _ hi _ hj hai hij (by rw [hv', ← prev a hai ha]; exact hpa) (hv' ▸ hlt)

/-- At the first differing entry the smaller value must occur later in the other
permutation. An earlier value below it would then complete a 132. -/
theorem eqOn_of_records {p q : Equiv.Perm (Fin n)} {t : Finset (Fin n)}
    (hp : No132On p t) (hq : No132On q t) (hv : t.image p = t.image q)
    (hg : graph p (records p t) = graph q (records q t)) :
    ∀ i ∈ t, p i = q i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    exact le_antisymm
      (le_of_not_gt (no_smaller_at_difference hp hv.symm hg.symm hi
        (fun j hj ht => (ih j hj ht).symm)))
      (le_of_not_gt (no_smaller_at_difference hq hv hg hi ih))

theorem reifegerste_nat_bound (k n : ℕ) :
    avCountPair pat132 (decPattern k) n ≤ (n*n+1)^(k-1) := by
  classical
  let t : Finset (Fin n) := Finset.univ
  let S := {p : Equiv.Perm (Fin n) // Avoids p pat132 ∧ Avoids p (decPattern k)}
  let enc (p : S) : BoundedSet (Fin n × Fin n) (k-1) :=
    ⟨graph p.val (records p.val t), by
      rw [graph_card]
      have h : (records p.val t).card < k := lt_of_not_ge fun hk =>
        p.2.2 (contains_dec_of_chain hk (records_anti ..))
      omega⟩
  have h132 (p : S) : No132On p.val t := fun _ _ _ _ _ _ hab hbc hac hcb =>
    p.2.1 (contains132 hab hbc hac hcb)
  have himg (p : S) : t.image p.val = Finset.univ := Finset.image_univ_of_surjective p.val.surjective
  have hinj : Function.Injective enc := by
    intro p q h
    exact Subtype.ext (Equiv.ext fun i => eqOn_of_records (h132 p) (h132 q) ((himg p).trans (himg q).symm)
      (congrArg Subtype.val h) i (Finset.mem_univ _))
  exact (Nat.card_le_card_of_injective enc hinj).trans (by simpa using card_boundedSet (Fin n × Fin n) (k-1))

theorem reifegerste_poly_bound (k : ℕ) (hk : 3 ≤ k) :
    ∃ β : ℝ, 0 < β ∧ ∀ n ≥ 1,
      (avCountPair pat132 (decPattern k) n : ℝ) ≤ β * (n : ℝ) ^ (2 * k - 2) := by
  refine ⟨2 ^ (k-1), by positivity, fun n hn => ?_⟩
  have hb : n*n + 1 ≤ 2*(n*n) := by nlinarith
  have h := (reifegerste_nat_bound k n).trans (Nat.pow_le_pow_left hb (k-1))
  rw [mul_pow, ← pow_two, ← pow_mul, show 2*(k-1) = 2*k-2 by omega] at h
  exact_mod_cast h

end PermErdosSzekeres
