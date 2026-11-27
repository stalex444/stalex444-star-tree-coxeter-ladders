module
public import Mathlib
public import StarTreeCoxeter

@[expose] public section
/-!
# The limits of the star-tree Coxeter ladders `T(p,q,r)`, `r → ∞`

With `b = p − 1`, `c = q − 1` (`b, c ≥ 1`, not both `1`, i.e. `(p,q) ≠ (2,2)`):

* `F(x) = x^(b+c) − [b]·[c]` and, for `x > 0`, `F(x) = x^(b+c)·(1 − G(x))` with
  `G(x) = (x⁻¹ + ⋯ + x^(−b))·(x⁻¹ + ⋯ + x^(−c))`, strictly decreasing on `(0, ∞)`
  and strictly increasing in `b` and `c`.  Hence `F` has exactly one root `L > 1`,
  `L < 2`, and `F(L) = 0 ↔ G(L) = 1` (`G = 1` is the triangle-group growth equation, held in
  PALOMAR-2026-10-17-000013; only the equivalence is proved here).
* `Φ_r(x) = x^(r+1)·F(x) − F^*(x)`, `F^*(x) = 1 − x²[b][c]`, is `(x − 1)` times the
  Coxeter polynomial of `T(p,q,r)` (`StarCoxeter.star_coxeter_poly`).  Its largest
  real root `λ_r` exists for `r ≥ r₀`, increases strictly and tends to `L`.
* At the plastic number `ρ` (`ρ³ = ρ + 1`), `G_{1,2}(ρ) = 1` and `G(ρ) > 1` otherwise:
  `ρ ≤ L` with equality exactly at `(p,q) = (2,3), (3,2)`.
-/

namespace StarLadders.Limit

open Polynomial Filter Set Topology
open StarLadders.TreeDet (g)

/-- `h m x = x⁻¹ + x⁻² + ⋯ + x^(−m)`. -/
noncomputable def h (m : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range m, x⁻¹ ^ (i + 1)

/-- The triangle-group side: `G(x) = h_b(x)·h_c(x)`. -/
noncomputable def G (b c : ℕ) (x : ℝ) : ℝ := h b x * h c x

/-- `F(x) = x^(b+c) − [b]·[c]`. -/
def F (b c : ℕ) (x : ℝ) : ℝ := x ^ (b + c) - g x b * g x c

/-- `F^*(x) = 1 − x²·[b]·[c]`. -/
def Fs (b c : ℕ) (x : ℝ) : ℝ := 1 - x ^ 2 * (g x b * g x c)

/-- `Φ_r(x) = x^(r+1)·F(x) − F^*(x)`. -/
def Phi (b c r : ℕ) (x : ℝ) : ℝ := x ^ (r + 1) * F b c x - Fs b c x

/-! ### The functions `h`, `g` -/

lemma h_succ (m : ℕ) (x : ℝ) : h (m + 1) x = h m x + x⁻¹ ^ (m + 1) := by
  simp [h, Finset.sum_range_succ]

lemma pow_mul_h (m : ℕ) {x : ℝ} (hx : x ≠ 0) : x ^ m * h m x = g x m := by
  induction m with
  | zero => simp [h, g]
  | succ m ih =>
    rw [h_succ, StarCoxeter.g_succ']
    have e : x ^ (m + 1) * x⁻¹ ^ (m + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    calc x ^ (m + 1) * (h m x + x⁻¹ ^ (m + 1))
        = x * (x ^ m * h m x) + x ^ (m + 1) * x⁻¹ ^ (m + 1) := by ring
      _ = 1 + x * g x m := by rw [ih, e]; ring

lemma h_nonneg (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ h m x :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.mpr hx.le) _

lemma h_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) : 0 < h m x :=
  Finset.sum_pos (fun _ _ => pow_pos (inv_pos.mpr hx) _) ⟨0, by simp; omega⟩

lemma h_strictAnti {m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    h m y < h m x := by
  apply Finset.sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩
  intro i _
  have hy : 0 < y := hx.trans hxy
  exact pow_lt_pow_left₀ ((inv_lt_inv₀ hy hx).mpr hxy) (inv_nonneg.mpr hy.le) (by omega)

lemma h_anti (m : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : h m y ≤ h m x := by
  apply Finset.sum_le_sum
  intro i _
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  exact pow_le_pow_left₀ (inv_nonneg.mpr hy.le) ((inv_le_inv₀ hy hx).mpr hxy) _

lemma h_strictMono_m {m m' : ℕ} (hmm : m < m') {x : ℝ} (hx : 0 < x) : h m x < h m' x := by
  have h1 : h (m + 1) x ≤ h m' x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hmm)
      (fun _ _ _ => pow_nonneg (inv_nonneg.mpr hx.le) _)
  rw [h_succ] at h1
  have : 0 < x⁻¹ ^ (m + 1) := pow_pos (inv_pos.mpr hx) _
  linarith

lemma h_one (m : ℕ) : h m 1 = m := by simp [h]

lemma h_two (m : ℕ) : h m 2 = 1 - (1 / 2) ^ m := by
  induction m with
  | zero => simp [h]
  | succ m ih => rw [h_succ, ih]; ring

lemma g_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x m :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hx _

lemma g_ge_one {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ g x m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [StarCoxeter.g_succ']
  have := mul_nonneg hx (g_nonneg k hx)
  linarith

lemma g_mono (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : g x m ≤ g y m :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ hx hxy _

lemma g_one (m : ℕ) : g (1 : ℝ) m = m := by simp [g]

lemma F_continuous (b c : ℕ) : Continuous (F b c) := by
  unfold F g
  fun_prop

lemma Fs_continuous (b c : ℕ) : Continuous (Fs b c) := by
  unfold Fs g
  fun_prop

lemma Phi_continuous (b c r : ℕ) : Continuous (Phi b c r) := by
  unfold Phi
  exact ((continuous_pow _).mul (F_continuous b c)).sub (Fs_continuous b c)

/-! ### `F = x^(b+c)·(1 − G)` and the sign of `F` -/

lemma F_eq {b c : ℕ} {x : ℝ} (hx : 0 < x) : F b c x = x ^ (b + c) * (1 - G b c x) := by
  have e1 := pow_mul_h b hx.ne'
  have e2 := pow_mul_h c hx.ne'
  unfold F G
  rw [← e1, ← e2, pow_add]
  ring

lemma F_eq_zero_iff {b c : ℕ} {x : ℝ} (hx : 0 < x) : F b c x = 0 ↔ G b c x = 1 := by
  rw [F_eq hx]
  have : x ^ (b + c) ≠ 0 := pow_ne_zero _ hx.ne'
  constructor
  · intro h0
    have := (mul_eq_zero.mp h0).resolve_left this
    linarith
  · intro h1; rw [h1]; ring

section

variable {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c)

include hb hc

lemma G_strictAnti {x y : ℝ} (hx : 0 < x) (hxy : x < y) : G b c y < G b c x := by
  unfold G
  have hy : 0 < y := hx.trans hxy
  exact mul_lt_mul'' (h_strictAnti hb hx hxy) (h_strictAnti hc hx hxy) (h_nonneg b hy)
    (h_nonneg c hy)

lemma G_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : G b c y ≤ G b c x := by
  rcases eq_or_lt_of_le hxy with h | h
  · rw [h]
  · exact (G_strictAnti hb hc hx h).le

lemma G_inj {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : G b c x = G b c y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have := G_strictAnti hb hc hx hxy; linarith
  · exact hxy
  · have := G_strictAnti hb hc hy hxy; linarith

lemma G_two_lt : G b c 2 < 1 := by
  unfold G
  rw [h_two, h_two]
  have h1 : 0 < (1 / 2 : ℝ) ^ b := by positivity
  have h2 : 0 < (1 / 2 : ℝ) ^ c := by positivity
  have h3 : (1 / 2 : ℝ) ^ b ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
      _ = 1 / 2 := by norm_num
  have h4 : (1 / 2 : ℝ) ^ c ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ c ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
      _ = 1 / 2 := by norm_num
  nlinarith

variable (hbc : ¬ (b = 1 ∧ c = 1))

include hbc

lemma bc_ge_two : (2 : ℝ) ≤ (b : ℝ) * c := by
  have : 2 ≤ b * c := by
    rcases Nat.lt_or_ge 1 b with h | h
    · nlinarith
    · have : b = 1 := by omega
      subst this; omega
  exact_mod_cast this

lemma G_one_gt : 1 < G b c 1 := by
  unfold G; rw [h_one, h_one]; have := bc_ge_two hb hc hbc; linarith

/-- **The ladder limit exists and is unique**: exactly one root of `F` above `1`, and it is
below `2`. -/
theorem exists_unique_root :
    ∃ L : ℝ, 1 < L ∧ L < 2 ∧ F b c L = 0 ∧ ∀ y : ℝ, 1 < y → F b c y = 0 → y = L := by
  have hF1 : F b c 1 < 0 := by
    rw [F_eq one_pos]; have := G_one_gt hb hc hbc; simp; linarith
  have hF2 : 0 < F b c 2 := by
    rw [F_eq two_pos]; have := G_two_lt hb hc (b := b) (c := c)
    have : (0 : ℝ) < 2 ^ (b + c) := by positivity
    nlinarith
  obtain ⟨L, hL, hFL⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    (F_continuous b c).continuousOn ⟨hF1.le, hF2.le⟩
  have hL1 : 1 < L := by
    rcases eq_or_lt_of_le hL.1 with h | h
    · rw [← h] at hFL; linarith
    · exact h
  have hL2 : L < 2 := by
    rcases eq_or_lt_of_le hL.2 with h | h
    · rw [h] at hFL; linarith
    · exact h
  refine ⟨L, hL1, hL2, hFL, fun y hy hFy => ?_⟩
  have h1 := (F_eq_zero_iff (by linarith : (0 : ℝ) < y)).mp hFy
  have h2 := (F_eq_zero_iff (by linarith : (0 : ℝ) < L)).mp hFL
  exact G_inj hb hc (by linarith) (by linarith) (h1.trans h2.symm)

variable {L : ℝ} (hL1 : 1 < L) (hL : F b c L = 0)

include hL1 hL

lemma G_L : G b c L = 1 := (F_eq_zero_iff (by linarith)).mp hL

lemma F_neg {x : ℝ} (hx : 0 < x) (hxL : x < L) : F b c x < 0 := by
  rw [F_eq hx]
  have := G_strictAnti hb hc hx hxL
  rw [G_L hb hc hbc hL1 hL] at this
  have : (0 : ℝ) < x ^ (b + c) := pow_pos hx _
  nlinarith

lemma F_nonneg {x : ℝ} (hxL : L ≤ x) : 0 ≤ F b c x := by
  have hx : 0 < x := by linarith
  rw [F_eq hx]
  have := G_anti hb hc (by linarith : (0 : ℝ) < L) hxL
  rw [G_L hb hc hbc hL1 hL] at this
  have : (0 : ℝ) < x ^ (b + c) := pow_pos hx _
  nlinarith

omit hbc hL1 hL in
lemma Fs_neg {x : ℝ} (hx : 1 < x) : Fs b c x < 0 := by
  unfold Fs
  have h1 := g_ge_one hb (by linarith : (0 : ℝ) ≤ x)
  have h2 := g_ge_one hc (by linarith : (0 : ℝ) ≤ x)
  have h3 : 1 ≤ g x b * g x c := by nlinarith
  have h4 : 1 < x ^ 2 := by nlinarith
  nlinarith

lemma Phi_pos {r : ℕ} {x : ℝ} (hxL : L ≤ x) : 0 < Phi b c r x := by
  unfold Phi
  have h1 := F_nonneg hb hc hbc hL1 hL hxL
  have h2 := Fs_neg hb hc (by linarith : 1 < x) (b := b) (c := c)
  have h3 : 0 ≤ x ^ (r + 1) * F b c x := mul_nonneg (pow_nonneg (by linarith) _) h1
  linarith

/-! ### The largest real root `λ_r` -/

/-- The base point `x₀ = (1 + L)/2`. -/
noncomputable def x0 (L : ℝ) : ℝ := (1 + L) / 2

/-- The roots of `Φ_r` in `[x₀, L]`. -/
def rootSet (b c r : ℕ) (L : ℝ) : Set ℝ := {x | x ∈ Icc (x0 L) L ∧ Phi b c r x = 0}

/-- The canonical root `λ_r = sup` of the root set. -/
noncomputable def lam (b c : ℕ) (L : ℝ) (r : ℕ) : ℝ := sSup (rootSet b c r L)

omit hb hc hbc hL1 hL in
lemma rootSet_isCompact (r : ℕ) : IsCompact (rootSet b c r L) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := x0 L) (b := L))
  · have hrw : rootSet b c r L = Icc (x0 L) L ∩ Phi b c r ⁻¹' {0} := rfl
    rw [hrw]
    exact isClosed_Icc.inter (isClosed_singleton.preimage (Phi_continuous b c r))
  · intro x hx; exact hx.1

lemma exists_r0 : ∃ r0 : ℕ, 2 ≤ r0 ∧ ∀ r, r0 ≤ r → Phi b c r (x0 L) < 0 := by
  have hx1 : 1 < x0 L := by unfold x0; linarith
  have hxL : x0 L < L := by unfold x0; linarith
  have hF := F_neg hb hc hbc hL1 hL (by linarith : 0 < x0 L) hxL
  have hFs := Fs_neg hb hc hx1 (b := b) (c := c)
  have hblow : Tendsto (fun n : ℕ => x0 L ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hx1
  obtain ⟨N, hN⟩ := (hblow.eventually_gt_atTop (Fs b c (x0 L) / F b c (x0 L))).exists
  refine ⟨max N 2, le_max_right _ _, fun r hr => ?_⟩
  have hpow : x0 L ^ N ≤ x0 L ^ (r + 1) := pow_le_pow_right₀ hx1.le (by omega)
  have hlt : Fs b c (x0 L) / F b c (x0 L) < x0 L ^ (r + 1) := lt_of_lt_of_le hN hpow
  rw [div_lt_iff_of_neg hF] at hlt
  unfold Phi
  linarith

variable {r0 : ℕ} (hr0 : ∀ r, r0 ≤ r → Phi b c r (x0 L) < 0)

include hr0

lemma rootSet_nonempty {r : ℕ} (hr : r0 ≤ r) : (rootSet b c r L).Nonempty := by
  have hle : x0 L ≤ L := by unfold x0; linarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hle (Phi_continuous b c r).continuousOn
    ⟨(hr0 r hr).le, (Phi_pos hb hc hbc hL1 hL le_rfl).le⟩
  exact ⟨x, hx, hfx⟩

lemma lam_mem {r : ℕ} (hr : r0 ≤ r) : lam b c L r ∈ rootSet b c r L :=
  (rootSet_isCompact r).sSup_mem (rootSet_nonempty hb hc hbc hL1 hL hr0 hr)

lemma lam_lt_L {r : ℕ} (hr : r0 ≤ r) : lam b c L r < L := by
  have hm := lam_mem hb hc hbc hL1 hL hr0 hr
  rcases eq_or_lt_of_le hm.1.2 with h | h
  · exfalso
    have := hm.2
    rw [h] at this
    have := Phi_pos hb hc hbc hL1 hL (r := r) le_rfl
    linarith
  · exact h

lemma lam_gt_one {r : ℕ} (hr : r0 ≤ r) : 1 < lam b c L r := by
  have hm := lam_mem hb hc hbc hL1 hL hr0 hr
  have : 1 < x0 L := by unfold x0; linarith
  linarith [hm.1.1]

lemma lam_max {r : ℕ} (hr : r0 ≤ r) {y : ℝ} (hy : lam b c L r < y) : Phi b c r y ≠ 0 := by
  intro h0
  by_cases hyL : L ≤ y
  · have := Phi_pos hb hc hbc hL1 hL (r := r) hyL; linarith
  · have hm := lam_mem hb hc hbc hL1 hL hr0 hr
    have hmem : y ∈ rootSet b c r L := ⟨⟨le_trans hm.1.1 hy.le, le_of_not_ge hyL⟩, h0⟩
    have : y ≤ lam b c L r := le_csSup (rootSet_isCompact r).bddAbove hmem
    linarith

lemma lam_strictMono {r : ℕ} (hr : r0 ≤ r) : lam b c L r < lam b c L (r + 1) := by
  have hm := lam_mem hb hc hbc hL1 hL hr0 hr
  set l := lam b c L r with hl
  have hl1 : 1 < l := lam_gt_one hb hc hbc hL1 hL hr0 hr
  have hlL : l < L := lam_lt_L hb hc hbc hL1 hL hr0 hr
  have hF := F_neg hb hc hbc hL1 hL (by linarith : 0 < l) hlL
  have hneg : Phi b c (r + 1) l < 0 := by
    have e : Phi b c (r + 1) l = l ^ (r + 1) * (l - 1) * F b c l + Phi b c r l := by
      unfold Phi; ring
    rw [e, hm.2, add_zero]
    have : 0 < l ^ (r + 1) * (l - 1) := mul_pos (pow_pos (by linarith) _) (by linarith)
    nlinarith
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hlL.le (Phi_continuous b c (r + 1)).continuousOn
    ⟨hneg.le, (Phi_pos hb hc hbc hL1 hL le_rfl).le⟩
  have hyne : l ≠ y := by intro e; rw [← e] at hfy; linarith
  have hylt : l < y := lt_of_le_of_ne hy.1 hyne
  have hymem : y ∈ rootSet b c (r + 1) L := ⟨⟨le_trans hm.1.1 hylt.le, hy.2⟩, hfy⟩
  exact lt_of_lt_of_le hylt (le_csSup (rootSet_isCompact (r + 1)).bddAbove hymem)

lemma lam_tendsto : Tendsto (lam b c L) atTop (nhds L) := by
  set mu : ℕ → ℝ := fun k => lam b c L (k + r0) with hmu
  have hmono : Monotone mu := by
    apply monotone_nat_of_le_succ
    intro k
    have := lam_strictMono hb hc hbc hL1 hL hr0 (r := k + r0) (by omega)
    simp only [hmu]
    rw [show k + 1 + r0 = k + r0 + 1 by omega]
    exact this.le
  have hlt : ∀ k, mu k < L := fun k => lam_lt_L hb hc hbc hL1 hL hr0 (by omega)
  have hbdd : BddAbove (Set.range mu) := ⟨L, by rintro y ⟨k, rfl⟩; exact (hlt k).le⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hsup : (⨆ k, mu k) ≤ L := ciSup_le fun k => (hlt k).le
  have hmain : Tendsto mu atTop (nhds L) := by
    rcases eq_or_lt_of_le hsup with heq | hlt'
    · rwa [heq] at hlim
    · exfalso
      set L' := ⨆ k, mu k with hL'
      have hx1 : 1 < x0 L := by unfold x0; linarith
      have hmuge : ∀ k, x0 L ≤ mu k := fun k => (lam_mem hb hc hbc hL1 hL hr0 (by omega)).1.1
      have hmuL' : ∀ k, mu k ≤ L' := fun k => le_ciSup hbdd k
      have hL'pos : 0 < L' := by linarith [hmuge 0, hmuL' 0]
      have hGL' : 1 < G b c L' := by
        have := G_strictAnti hb hc hL'pos hlt'
        rw [G_L hb hc hbc hL1 hL] at this
        exact this
      have hL2 : L < 2 := by
        obtain ⟨L₀, _, hL₀2, _, huniq⟩ := exists_unique_root hb hc hbc
        rw [huniq L hL1 hL]
        exact hL₀2
      set B : ℝ := 4 * (g 2 b * g 2 c) with hB
      have hbound : ∀ k : ℕ, x0 L ^ (k + r0 + 1) * (G b c L' - 1) ≤ B := by
        intro k
        have hroot : Phi b c (k + r0) (mu k) = 0 :=
          (lam_mem hb hc hbc hL1 hL hr0 (r := k + r0) (by omega)).2
        set m := mu k with hm
        have hm1 : 1 < m := lt_of_lt_of_le hx1 (hmuge k)
        have hm0 : 0 < m := by linarith
        have hm2 : m < 2 := lt_of_lt_of_le (lt_of_le_of_lt (hmuL' k) hlt') hL2.le
        have hGm : G b c L' ≤ G b c m := G_anti hb hc hm0 (hmuL' k)
        -- the root equation: m^(r+1) · m^(b+c) · (G m − 1) = −Fs m
        have heq : m ^ (k + r0 + 1) * (m ^ (b + c) * (G b c m - 1)) = -Fs b c m := by
          unfold Phi at hroot
          rw [F_eq hm0] at hroot
          linear_combination -hroot
        have hFs : -Fs b c m ≤ B := by
          unfold Fs
          have h1 := g_mono b (by linarith : (0 : ℝ) ≤ m) hm2.le
          have h2 := g_mono c (by linarith : (0 : ℝ) ≤ m) hm2.le
          have h3 := g_nonneg b (by linarith : (0 : ℝ) ≤ m)
          have h4 := g_nonneg c (by linarith : (0 : ℝ) ≤ m)
          have h5 : g m b * g m c ≤ g 2 b * g 2 c := mul_le_mul h1 h2 h4 (le_trans h3 h1)
          have h6 : m ^ 2 ≤ 4 := by nlinarith
          have h7 : 0 ≤ g m b * g m c := mul_nonneg h3 h4
          have h8 : m ^ 2 * (g m b * g m c) ≤ 4 * (g 2 b * g 2 c) := by
            calc m ^ 2 * (g m b * g m c) ≤ 4 * (g m b * g m c) :=
                  mul_le_mul_of_nonneg_right h6 h7
              _ ≤ 4 * (g 2 b * g 2 c) := mul_le_mul_of_nonneg_left h5 (by norm_num)
          rw [hB]; linarith
        have hpow1 : x0 L ^ (k + r0 + 1) ≤ m ^ (k + r0 + 1) :=
          pow_le_pow_left₀ (by linarith) (hmuge k) _
        have hpow2 : 1 ≤ m ^ (b + c) := one_le_pow₀ hm1.le
        have hG0 : 0 ≤ G b c L' - 1 := by linarith
        calc x0 L ^ (k + r0 + 1) * (G b c L' - 1)
            ≤ m ^ (k + r0 + 1) * (m ^ (b + c) * (G b c m - 1)) := by
              apply mul_le_mul hpow1 _ hG0 (pow_nonneg (by linarith) _)
              nlinarith
          _ = -Fs b c m := heq
          _ ≤ B := hFs
      have hblow : Tendsto (fun k : ℕ => x0 L ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hx1
      have hpos : 0 < G b c L' - 1 := by linarith
      obtain ⟨k, hk⟩ := (hblow.eventually_gt_atTop (B / (G b c L' - 1))).exists
      have hk' : x0 L ^ k ≤ x0 L ^ (k + r0 + 1) := pow_le_pow_right₀ hx1.le (by omega)
      have hc' : B / (G b c L' - 1) < x0 L ^ (k + r0 + 1) := lt_of_lt_of_le hk hk'
      rw [div_lt_iff₀ hpos] at hc'
      linarith [hbound k]
  exact (tendsto_add_atTop_iff_nat r0).mp hmain

end

/-! ### The plastic number is the least limit -/

lemma rho_gt_one {rho : ℝ} (hrho : rho ^ 3 = rho + 1) : 1 < rho := by
  by_contra h
  push Not at h
  have key : (1 - rho) * (1 + rho) ^ 2 + rho ^ 2 = 0 := by linear_combination -hrho
  have h1 : 0 ≤ (1 - rho) * (1 + rho) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : rho ^ 2 = 0 := by nlinarith [sq_nonneg rho]
  have h3 : rho = 0 := (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp h2
  rw [h3] at hrho
  norm_num at hrho

lemma G12_rho {rho : ℝ} (hrho : rho ^ 3 = rho + 1) : h 1 rho * h 2 rho = 1 := by
  have h0 : rho ≠ 0 := (zero_lt_one.trans (rho_gt_one hrho)).ne'
  simp only [h, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hu : rho * rho⁻¹ = 1 := mul_inv_cancel₀ h0
  set u := rho⁻¹
  linear_combination (-u ^ 3) * hrho + (rho ^ 2 * u ^ 2 + rho * u + 1 - u ^ 2) * hu

/-- `G_{b,c}(ρ) ≥ 1`, with equality exactly at `(b,c) = (1,2), (2,1)`. -/
lemma G_rho {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hbc : ¬ (b = 1 ∧ c = 1))
    {rho : ℝ} (hrho : rho ^ 3 = rho + 1) :
    (b = 1 ∧ c = 2 ∨ b = 2 ∧ c = 1) ∧ G b c rho = 1 ∨
      ¬ (b = 1 ∧ c = 2 ∨ b = 2 ∧ c = 1) ∧ 1 < G b c rho := by
  have hr : 0 < rho := zero_lt_one.trans (rho_gt_one hrho)
  have h12 := G12_rho hrho
  have hu1 := h_pos (le_refl 1) hr
  have hu2 := h_pos (by norm_num : 1 ≤ 2) hr
  have h12lt : h 1 rho < h 2 rho := h_strictMono_m (by norm_num) hr
  unfold G
  by_cases hb1 : b = 1
  · subst hb1
    have hc2 : 2 ≤ c := by omega
    rcases eq_or_lt_of_le hc2 with h | h
    · left; subst h; exact ⟨by simp, h12⟩
    · right
      refine ⟨by omega, ?_⟩
      have := h_strictMono_m h hr
      nlinarith
  · by_cases hc1 : c = 1
    · subst hc1
      have hb2 : 2 ≤ b := by omega
      rcases eq_or_lt_of_le hb2 with h | h
      · left; subst h; exact ⟨by simp, by linarith [mul_comm (h 2 rho) (h 1 rho)]⟩
      · right
        refine ⟨by omega, ?_⟩
        have := h_strictMono_m h hr
        nlinarith
    · right
      refine ⟨by omega, ?_⟩
      have hb2 : h 2 rho ≤ h b rho := by
        rcases eq_or_lt_of_le (show 2 ≤ b by omega) with h | h
        · rw [h]
        · exact (h_strictMono_m h hr).le
      have hc2 : h 2 rho ≤ h c rho := by
        rcases eq_or_lt_of_le (show 2 ≤ c by omega) with h | h
        · rw [h]
        · exact (h_strictMono_m h hr).le
      nlinarith

/-- **C2 core**: every limit `L` is at least `ρ`, with equality exactly at `(b,c) = (1,2), (2,1)`. -/
theorem rho_le_L {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hbc : ¬ (b = 1 ∧ c = 1))
    {rho : ℝ} (hrho : rho ^ 3 = rho + 1) {L : ℝ} (hL1 : 1 < L) (hL : F b c L = 0) :
    rho ≤ L ∧ (L = rho ↔ (b = 1 ∧ c = 2 ∨ b = 2 ∧ c = 1)) := by
  have hr : 0 < rho := zero_lt_one.trans (rho_gt_one hrho)
  have hGL := G_L hb hc hbc hL1 hL
  rcases G_rho hb hc hbc hrho with ⟨hcase, hG⟩ | ⟨hcase, hG⟩
  · have : rho = L := G_inj hb hc hr (by linarith) (hG.trans hGL.symm)
    exact ⟨this.le, ⟨fun _ => hcase, fun _ => this.symm⟩⟩
  · have hlt : rho < L := by
      by_contra hle
      push Not at hle
      have := G_anti hb hc (by linarith) hle
      linarith
    exact ⟨hlt.le, ⟨fun e => absurd e hlt.ne', fun e => absurd e hcase⟩⟩

/-! ### C1: the ladder equation is equivalent to the growth-rate equation -/

lemma sum_Icc_inv (m : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.Icc 1 m, (x ^ i)⁻¹ = h m x := by
  induction m with
  | zero => simp [h]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, h_succ, inv_pow]

end StarLadders.Limit
