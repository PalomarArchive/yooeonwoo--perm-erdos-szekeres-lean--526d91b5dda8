module

public import PermErdosSzekeres.Triples
public import PermErdosSzekeres.Insertion
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace PermErdosSzekeres

variable {n : ℕ}

theorem exists_insertAt (q : Equiv.Perm (Fin (n+1))) (x : Fin (n+1)) :
    ∃ i p, insertAt i x p = q := by
  let i := q.symm x
  have hi : q i = x := q.apply_symm_apply x
  let e : {j // j ≠ i} ≃ {j // j ≠ x} := q.subtypeEquiv (fun j => by rw [← hi, q.injective.ne_iff])
  let p := ((finSuccAboveEquiv i).trans e).trans (finSuccAboveEquiv x).symm
  refine ⟨i, p, Equiv.ext fun j => Fin.succAboveCases i ?_ (fun a => ?_) j⟩
  · simpa using hi.symm
  · rw [insertAt_other]
    exact congrArg Subtype.val ((finSuccAboveEquiv x).apply_symm_apply (e (finSuccAboveEquiv i a)))

theorem noPeak_insert_last (p : Equiv.Perm (Fin n)) (i : Fin (n+1)) :
    NoPeak (insertAt i (Fin.last n) p) ↔ NoPeak p ∧ (i = 0 ∨ i = Fin.last n) := by
  constructor
  · intro h
    constructor
    · intro a b c hab hbc hp₁ hp₂
      apply h (i.succAbove a) (i.succAbove b) (i.succAbove c)
        (i.strictMono_succAbove hab) (i.strictMono_succAbove hbc)
        <;> simpa using ‹_›
    · by_contra! hn
      have hmax {j : Fin (n+1)} (hj : j ≠ i) :
          insertAt i (Fin.last n) p j < insertAt i (Fin.last n) p i := by
        obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hj
        simp
      exact h 0 i (Fin.last n) (lt_of_le_of_ne (Fin.zero_le i) hn.1.symm)
        (lt_of_le_of_ne (Fin.le_last i) hn.2) (hmax hn.1.symm) (hmax hn.2.symm)
  · rintro ⟨h, hend⟩ a b c hab hbc hp₁ hp₂
    have hb : b ≠ i := by
      rcases hend with rfl | rfl
      · exact (lt_of_le_of_lt (Fin.zero_le _) hab).ne'
      · exact (lt_of_lt_of_le hbc (Fin.le_last _)).ne
    have hoff {j : Fin (n+1)} (hj : insertAt i (Fin.last n) p j < insertAt i (Fin.last n) p b) :
        j ≠ i := by
      rintro rfl
      rw [insertAt_self] at hj
      exact hj.not_ge (Fin.le_last _)
    obtain ⟨A,rfl⟩ := Fin.exists_succAbove_eq (hoff hp₁)
    obtain ⟨B,rfl⟩ := Fin.exists_succAbove_eq hb
    obtain ⟨C,rfl⟩ := Fin.exists_succAbove_eq (hoff hp₂)
    exact h A B C (i.strictMono_succAbove.lt_iff_lt.mp hab)
      (i.strictMono_succAbove.lt_iff_lt.mp hbc) (by simpa using hp₁) (by simpa using hp₂)

private abbrev Valleys (m : ℕ) := {p : Equiv.Perm (Fin m) // NoPeak p}

private theorem card_valleys (m : ℕ) : Nat.card (Valleys m) = avCountPair pat132 pat231 m :=
  Nat.card_congr (Equiv.subtypeEquivRight noPeak_iff)

theorem valley_rec (n : ℕ) : avCountPair pat132 pat231 (n+2) = 2 * avCountPair pat132 pat231 (n+1) := by
  let endPos : Bool → Fin (n+2) := fun b => if b then Fin.last _ else 0
  have he (b) : endPos b = 0 ∨ endPos b = Fin.last _ := by cases b <;> simp [endPos]
  have hE : Function.Injective endPos := by
    intro b c h
    cases b <;> cases c <;> simp [endPos, Fin.ext_iff] at *
  let F (z : Bool × Valleys (n+1)) : Valleys (n+2) :=
    ⟨insertAt (endPos z.1) (Fin.last _) z.2.val, (noPeak_insert_last ..).mpr ⟨z.2.2, he z.1⟩⟩
  have hinj : Function.Injective F := by
    intro u v h
    have eq := insertAt_injective (Fin.last (n+1)) (a₁ := (endPos u.1, u.2.val))
      (a₂ := (endPos v.1, v.2.val)) (congrArg Subtype.val h)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    exact Prod.ext (hE h₁) (Subtype.ext h₂)
  have hsur : Function.Surjective F := by
    rintro ⟨q,hq⟩
    obtain ⟨i,p,rfl⟩ := exists_insertAt q (Fin.last _)
    obtain ⟨hp,hi⟩ := (noPeak_insert_last ..).mp hq
    rcases hi with rfl | rfl
    · exact ⟨(false, ⟨p,hp⟩), rfl⟩
    · exact ⟨(true, ⟨p,hp⟩), rfl⟩
  have hcard := (Nat.card_congr (Equiv.ofBijective F ⟨hinj,hsur⟩)).symm
  simpa [Nat.card_prod, card_valleys] using hcard

theorem valley_count (n : ℕ) (hn : 1 ≤ n) : avCountPair pat132 pat231 n = 2 ^ (n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have h : Nonempty (Valleys 1) := ⟨1, fun a b _ hab => (hab.ne (Subsingleton.elim a b)).elim⟩
    simp [← card_valleys]
  | succ m ih =>
    rw [valley_rec, ih (by omega)]
    simp [pow_succ, Nat.mul_comm]

open Filter

theorem av_132_231_eq_two_pow :
    (∀ n ≥ 1, avCountPair pat132 pat231 n = 2 ^ (n - 1)) ∧
    Tendsto (fun n : ℕ => (avCountPair pat132 pat231 n : ℝ) ^ (1 / (n : ℝ)))
      atTop (nhds 2) := by
  refine ⟨valley_count, ?_⟩
  have he := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := (Real.continuous_const_rpow (show (2 : ℝ) ≠ 0 by norm_num)).continuousAt.tendsto.comp he
  apply (show Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 - 1 / (n : ℝ))) atTop (nhds 2) by
    simpa [Function.comp_def] using h).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [valley_count n hn, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), Nat.cast_sub hn]
  push_cast
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

end PermErdosSzekeres
