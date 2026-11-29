module

public import PermErdosSzekeres.Counting
public import PermErdosSzekeres.Valley

@[expose] public section

namespace PermErdosSzekeres

theorem Contains.trans {k s n : ℕ} {p : Equiv.Perm (Fin n)} {q : Equiv.Perm (Fin k)}
    {r : Equiv.Perm (Fin s)} (hp : Contains p q) (hq : Contains q r) : Contains p r := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  exact ⟨g.trans f, fun i j => (hg i j).trans (hf ..)⟩

theorem contains_sigma_of_le {k s : ℕ} (hk : 2 ≤ k) (hs : k ≤ s) :
    Contains (sigmaPattern s) (sigmaPattern k) := by
  induction s, hs using Nat.le_induction with
  | base => exact ⟨(OrderIso.refl _).toOrderEmbedding, fun _ _ => Iff.rfl⟩
  | succ m hm ih =>
    apply Contains.trans (q := sigmaPattern m) _ ih
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (hk.trans hm)
    exact ⟨Fin.succOrderEmb _, fun i j => by
      change _ ↔ sigmaPattern (a+3) i.succ < sigmaPattern (a+3) j.succ
      rw [sigma_succ, sigma_succ, Fin.succ_lt_succ_iff]⟩

theorem pair_count_mono {k l s t : ℕ} {p : Equiv.Perm (Fin k)} {q : Equiv.Perm (Fin l)}
    {r : Equiv.Perm (Fin s)} {u : Equiv.Perm (Fin t)}
    (h₁ : Contains r p) (h₂ : Contains u q) (n : ℕ) :
    avCountPair p q n ≤ avCountPair r u n := by
  let f (x : {π : Equiv.Perm (Fin n) // Avoids π p ∧ Avoids π q}) :
      {π : Equiv.Perm (Fin n) // Avoids π r ∧ Avoids π u} :=
    ⟨x.val, fun h => x.2.1 (h.trans h₁), fun h => x.2.2 (h.trans h₂)⟩
  apply Nat.card_le_card_of_injective f
  intro a b h
  exact Subtype.ext (show (f a).val = (f b).val from congrArg Subtype.val h)

private theorem poly_times_pow_bound (n d : ℕ) (hn : 2 ≤ n) (hd : 0 < d) :
    avCountPair (sigmaPattern (d+2)) (tauPattern (d+2)) n ≤
      2^n * n^(2+3*(d^2)+3*d+3*d) := by
  have ha : n+1 ≤ n^2 := by nlinarith [Nat.mul_le_mul_right n hn]
  have hb : n*n+1 ≤ n^3 := by
    have hh := Nat.mul_le_mul_right (n*n) hn
    nlinarith
  calc
    _ ≤ _ := symmetric_count_bound n d hd
    _ ≤ n^2 * (n^3)^(d^2) * 2^n * (n^3)^d * (n^3)^d := by gcongr
    _ = _ := by simp only [pow_add, pow_mul]; ring

open Filter

private theorem rooted_upper (d : ℕ) :
    Tendsto (fun n : ℕ => ((2:ℝ)^n * (n:ℝ)^d) ^ (1 / (n:ℝ))) atTop (nhds 2) := by
  have hroot : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ))) atTop (nhds 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => (2:ℝ) * ((n:ℝ) ^ (1/(n:ℝ)))^d) atTop (nhds 2) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul (hroot.pow d)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.mul_rpow (by positivity) (by positivity), one_div,
    Real.pow_rpow_inv_natCast (by norm_num) (by omega), Real.rpow_pow_comm (by positivity)]

theorem growth_rate_sigma_tau (k s : ℕ) (hk : 3 ≤ k) (hs : 3 ≤ s) :
    Tendsto (fun n : ℕ => (avCountPair (sigmaPattern k) (tauPattern s) n : ℝ)
      ^ (1 / (n : ℝ))) atTop (nhds 2) := by
  let m := max k s
  let d := m-2
  have hm : d+2 = m := by dsimp [m,d]; omega
  have hd : 0 < d := by dsimp [m,d]; omega
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' av_132_231_eq_two_pow.2
    (rooted_upper (2+3*(d^2)+3*d+3*d))
  · apply Eventually.of_forall
    intro n
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast pair_count_mono (contains_sigma_of_le (by decide) hk)
      (rev_contains (contains_sigma_of_le (by decide) hs)) n
  · filter_upwards [eventually_ge_atTop 2] with n hn
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    have hcmp := pair_count_mono (contains_sigma_of_le (by omega : 2 ≤ k) (le_max_left k s))
      (rev_contains (contains_sigma_of_le (by omega : 2 ≤ s) (le_max_right k s))) n
    have hbound := poly_times_pow_bound n d hn hd
    rw [hm] at hbound
    exact_mod_cast hcmp.trans hbound

theorem growth_rate_sigma_rev (k : ℕ) (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ => (avCountPair (sigmaPattern k) (permRev (sigmaPattern k)) n : ℝ)
      ^ (1 / (n : ℝ))) atTop (nhds 2) :=
  growth_rate_sigma_tau k k hk hk

end PermErdosSzekeres
