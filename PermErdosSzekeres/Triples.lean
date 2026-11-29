module

public import PermErdosSzekeres.Patterns
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace PermErdosSzekeres

variable {n : ℕ}

def tripleEmb {a b c : Fin n} (hab : a < b) (hbc : b < c) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![a,b,c] (Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    · exact hab
    · exact hbc))

theorem contains132 {p : Equiv.Perm (Fin n)} {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (hac : p a < p c) (hcb : p c < p b) : Contains p pat132 := by
  refine ⟨tripleEmb hab hbc, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact iff_of_true (by decide) (by first | exact hac | exact hcb | exact hac.trans hcb)
          | exact iff_of_false (by decide) (by first | exact lt_irrefl _ | exact hac.not_gt | exact hcb.not_gt | exact (hac.trans hcb).not_gt)

theorem contains231 {p : Equiv.Perm (Fin n)} {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (hca : p c < p a) (hab' : p a < p b) : Contains p pat231 := by
  refine ⟨tripleEmb hab hbc, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact iff_of_true (by decide) (by first | exact hca | exact hab' | exact hca.trans hab')
          | exact iff_of_false (by decide) (by first | exact lt_irrefl _ | exact hca.not_gt | exact hab'.not_gt | exact (hca.trans hab').not_gt)

def NoPeak (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b c, a < b → b < c → p a < p b → p c < p b → False

theorem noPeak_iff (p : Equiv.Perm (Fin n)) : NoPeak p ↔ Avoids p pat132 ∧ Avoids p pat231 := by
  constructor
  · intro h
    constructor <;> rintro ⟨f, hf⟩ <;>
      exact h (f 0) (f 1) (f 2) (f.strictMono (by decide)) (f.strictMono (by decide))
        ((hf 0 1).mp (by decide)) ((hf 2 1).mp (by decide))
  · rintro ⟨h₁, h₂⟩ a b c hab hbc hpb hpc
    rcases lt_or_gt_of_ne (p.injective.ne (hab.trans hbc).ne) with h | h
    · exact h₁ (contains132 hab hbc h hpc)
    · exact h₂ (contains231 hab hbc h hpb)

end PermErdosSzekeres
