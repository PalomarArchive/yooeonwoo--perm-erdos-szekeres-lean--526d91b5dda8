module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace PermErdosSzekeres

def Contains {n m : ℕ} (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∃ f : Fin m ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

def Avoids {n m : ℕ} (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) : Prop :=
  ¬ Contains π σ

noncomputable def avCountPair {k s : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Equiv.Perm (Fin s)) (n : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // Avoids π σ ∧ Avoids π τ}

def permRev {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  Fin.revPerm.trans σ

def sigmaPattern : (k : ℕ) → Equiv.Perm (Fin k)
  | 0 => 1
  | 1 => 1
  | k + 2 => Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1))

def tauPattern (s : ℕ) := permRev (sigmaPattern s)

def incPattern (k : ℕ) : Equiv.Perm (Fin k) := 1

def decPattern (k : ℕ) := permRev (incPattern k)

def pat132 := sigmaPattern 3

def pat231 := tauPattern 3

end PermErdosSzekeres
