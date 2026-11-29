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

/- Comparator targets. The proof modules import the definitions from Patterns. -/
theorem av_132_231_eq_two_pow :
    (∀ n ≥ 1, avCountPair pat132 pat231 n = 2 ^ (n - 1)) ∧
    Filter.Tendsto (fun n : ℕ => (avCountPair pat132 pat231 n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds 2) := by sorry

theorem reifegerste_poly_bound (k : ℕ) (hk : 3 ≤ k) :
    ∃ β : ℝ, 0 < β ∧ ∀ n ≥ 1,
      (avCountPair pat132 (decPattern k) n : ℝ) ≤ β * (n : ℝ) ^ (2 * k - 2) := by sorry

theorem erdos_szekeres_av_zero (k n : ℕ) (hk : 1 ≤ k) (hn : (k - 1)^2 + 1 ≤ n) :
    avCountPair (incPattern k) (decPattern k) n = 0 := by sorry

theorem growth_rate_sigma_rev (k : ℕ) (hk : 3 ≤ k) :
    Filter.Tendsto (fun n : ℕ => (avCountPair (sigmaPattern k) (permRev (sigmaPattern k)) n : ℝ)
      ^ (1 / (n : ℝ))) Filter.atTop (nhds 2) := by sorry

theorem growth_rate_sigma_tau (k s : ℕ) (hk : 3 ≤ k) (hs : 3 ≤ s) :
    Filter.Tendsto (fun n : ℕ => (avCountPair (sigmaPattern k) (tauPattern s) n : ℝ)
      ^ (1 / (n : ℝ))) Filter.atTop (nhds 2) := by sorry

theorem step_up_subexponential (k n : ℕ) (hk : 3 ≤ k) :
    (n + 1) * avCountPair (sigmaPattern k) (permRev (sigmaPattern k)) n ≤
    avCountPair (sigmaPattern (k + 1)) (permRev (sigmaPattern (k + 1))) (n + 1) := by sorry

end PermErdosSzekeres
