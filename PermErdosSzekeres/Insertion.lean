module

public import PermErdosSzekeres.Patterns
public import Mathlib.Order.Fin.Tuple

@[expose] public section

namespace PermErdosSzekeres

variable {n k l : ℕ}

def insertAt (i x : Fin (n+1)) (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  ((finSuccEquiv' i).trans p.optionCongr).trans (finSuccEquiv' x).symm

@[simp] theorem insertAt_self (i x : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    insertAt i x p i = x := by simp [insertAt]

@[simp] theorem insertAt_other (i x : Fin (n+1)) (p : Equiv.Perm (Fin n)) (j : Fin n) :
    insertAt i x p (i.succAbove j) = x.succAbove (p j) := by simp [insertAt]

theorem insertAt_injective (x : Fin (n+1)) :
    Function.Injective (fun z : Fin (n+1) × Equiv.Perm (Fin n) => insertAt z.1 x z.2) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ he
  change insertAt i x p = insertAt j x q at he
  have h := congrArg (fun e : Equiv.Perm (Fin (n+1)) => e i) he
  have hij : i = j := (insertAt j x q).injective (by simpa using h.symm)
  subst j
  congr 1
  apply Equiv.ext
  intro a
  have h' := congrArg (fun e : Equiv.Perm (Fin (n+1)) => e (i.succAbove a)) he
  exact x.succAbove_right_injective (by simpa using h')

noncomputable def factorEmb (f : Fin k ↪o Fin (n+1)) (i : Fin (n+1)) (h : ∀ j, f j ≠ i) :
    Fin k ↪o Fin n :=
  (OrderEmbedding.ofStrictMono (fun j => (⟨f j, h j⟩ : {a // a ≠ i}))
    (fun _ _ hij => f.strictMono hij)).trans
      (finSuccAboveOrderIso i).symm.toOrderEmbedding

@[simp] theorem factorEmb_spec (f : Fin k ↪o Fin (n+1)) (i : Fin (n+1)) (h : ∀ j, f j ≠ i)
    (j : Fin k) : i.succAbove (factorEmb f i h j) = f j :=
  congrArg Subtype.val ((finSuccAboveOrderIso i).apply_symm_apply ⟨f j, h j⟩)

theorem shrink_insert_min (p : Equiv.Perm (Fin n)) (i : Fin (n+1))
    (q : Equiv.Perm (Fin (k+1))) (r : Equiv.Perm (Fin k)) (e : Fin k ↪o Fin (k+1))
    (h : ∀ j, q (e j) = (r j).succ) (hc : Contains (insertAt i 0 p) q) : Contains p r := by
  obtain ⟨f, hf⟩ := hc
  have hoff (j) : (e.trans f) j ≠ i := by
    intro he
    have hlt : q (q.symm 0) < q (e j) := by simp [h]
    have hbad := (hf _ _).mp hlt
    change f (e j) = i at he
    simp [he] at hbad
  let g := factorEmb (e.trans f) i hoff
  have hv (j) : insertAt i 0 p (f (e j)) = (p (g j)).succ := by
    change insertAt i 0 p ((e.trans f) j) = _
    rw [← factorEmb_spec (e.trans f) i hoff j, insertAt_other]
    simp [g]
  refine ⟨g, fun a b => ?_⟩
  simpa only [h, hv, Fin.succ_lt_succ_iff] using hf (e a) (e b)

theorem sigma_succ (a : ℕ) (j : Fin (a+2)) :
    sigmaPattern (a+3) j.succ = (sigmaPattern (a+2) j).succ := by
  have h₁ : (Fin.last (a+1)).castSucc = (Fin.last a).castSucc.succ := by ext; simp
  have h₂ : Fin.last (a+2) = (Fin.last (a+1)).succ := by ext; simp
  change Equiv.swap (Fin.last (a+1)).castSucc (Fin.last (a+2)) j.succ =
    (Equiv.swap (Fin.last a).castSucc (Fin.last (a+1)) j).succ
  rw [h₁, h₂]
  simp only [Equiv.swap_apply_def, Fin.succ_inj, apply_ite Fin.succ]

theorem tau_castSucc (a : ℕ) (j : Fin (a+2)) :
    tauPattern (a+3) j.castSucc = (tauPattern (a+2) j).succ := by
  change sigmaPattern (a+3) j.castSucc.rev = (sigmaPattern (a+2) j.rev).succ
  rw [Fin.rev_castSucc, sigma_succ]

theorem step_up_subexponential (k n : ℕ) (hk : 3 ≤ k) :
    (n + 1) * avCountPair (sigmaPattern k) (permRev (sigmaPattern k)) n ≤
    avCountPair (sigmaPattern (k + 1)) (permRev (sigmaPattern (k + 1))) (n + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
  let src := {p : Equiv.Perm (Fin n) // Avoids p (sigmaPattern (a+2)) ∧ Avoids p (tauPattern (a+2))}
  let dst := {p : Equiv.Perm (Fin (n+1)) // Avoids p (sigmaPattern (a+3)) ∧ Avoids p (tauPattern (a+3))}
  let push (z : Fin (n+1) × src) : dst := ⟨insertAt z.1 0 z.2.val,
    fun h => z.2.2.1 (shrink_insert_min _ _ _ _ (Fin.succOrderEmb _) (sigma_succ a) h),
    fun h => z.2.2.2 (shrink_insert_min _ _ _ _ Fin.castSuccOrderEmb (tau_castSucc a) h)⟩
  have hinj : Function.Injective push := by
    intro u v h
    have H := insertAt_injective (0 : Fin (n+1)) (a₁ := (u.1, u.2.val))
      (a₂ := (v.1, v.2.val)) (congrArg Subtype.val h)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
    exact Prod.ext h₁ (Subtype.ext h₂)
  have hcard := Nat.card_le_card_of_injective push hinj
  simpa [avCountPair, Nat.card_prod, src, dst, tauPattern] using hcard

end PermErdosSzekeres
