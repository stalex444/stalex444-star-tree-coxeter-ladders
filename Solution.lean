module
public import Mathlib
public import StarTreeCoxeter
public import StarTreeLimit
public import StarTreeSpectral

@[expose] public section
/-!
# Coxeter polynomials and spectral-radius limits of the star trees `T(p,q,r)` — headline statements

Arms counted WITH the centre: `E_m = T(2,3,m−3)`, `D_n = T(2,2,n−2)`.
`[m] = 1 + X + ⋯ + X^(m−1)`, `F_{p,q} = X^(p+q−2) − [p−1]·[q−1]`, `F^*` its reversal.

1. `star_coxeter_poly` — `(X − 1)·charpoly(c_{T(p,q,r)}) = X^(r+1)·F_{p,q} − F^*_{p,q}`, all `p,q,r ≥ 2`
   (Evripidou 2015, Thm 2.2(a), case `i = 0`; Gross–Hironaka–McMullen 2009, Prop. 4.2, base tree
   `(A_{p+q−1}, p)`).
2. `star_limit_exists_unique` — for `(p,q) ≠ (2,2)`, `F_{p,q}` has exactly one root `L > 1`; `L < 2`.
3. `star_ladder_limit` — the positive eigenvalue `λ_r` of the Coxeter element of `T(p,q,r)`
   exists for `r ≥ r₀`, lies in `(1, L)`, and bounds every complex characteristic-root
   modulus. It is therefore the spectral radius, increases strictly in `r` and tends to
   `L` (Evripidou 2015, Thm 2.3(1) and Lemma 3.3; McMullen 2002, Prop. 5.3 and Cor. 5.4).
4. `star_limit_growth_equation` — for `τ > 0`, `F_{p,q}(τ) = 0` iff
   `(τ⁻¹ + ⋯ + τ^(−(p−1)))·(τ⁻¹ + ⋯ + τ^(−(q−1))) = 1`, the equation of the growth rate of the
   triangle Coxeter group `(p,q,∞)` (kernel-held in PALOMAR-2026-10-17-000013); only the
   equivalence of the two equations is proved here.
5. `star_limit_plastic_min` — `ρ ≤ L(p,q)`, `ρ³ = ρ + 1`, with equality exactly at `(2,3), (3,2)`
   (triangle-group form via (4): Kellerhals 2013, §5.2, Proposition and Remark; Floyd 1992,
   Theorem, p. 476, and p. 482).
-/

namespace StarLadders

open Polynomial Filter

open StarLadders.TreeDet (g)

/-- **(1) The Coxeter polynomial of the star tree `T(p,q,r)`** (Evripidou 2015, Thm 2.2(a);
Gross–Hironaka–McMullen 2009, Prop. 4.2), for all `p, q, r ≥ 2`, arms counted WITH the centre.
`A` is the generalized Cartan matrix (`2` on the diagonal, `−1` on the edges, `0` elsewhere) on
the `p + q + r − 2` nodes `0, …, r−2` (the long arm, tip `0`), centre `r−1`, `r, …, r+p−2` (the
arm of `p − 1` nodes) and `r+p−1, …, p+q+r−3` (the arm of `q − 1` nodes): the edges are the
consecutive pairs `(a, a+1)` except `(r+p−2, r+p−1)`, together with `(r−1, r+p−1)`.  The
Coxeter element is the ordered product `s_0 s_1 ⋯ s_{n−1}` of the simple reflections
`s_i = 1 − e_i e_iᵀ A` of the geometric representation.  With `[m] = 1 + X + ⋯ + X^(m−1)` and
`F_{p,q} = X^(p+q−2) − [p−1]·[q−1]`,
`(X − 1)·charpoly(s_0 ⋯ s_{n−1}) = X^(r+1)·F_{p,q} − F_{p,q}^*`, `F^*` the reversal of `F`.
At `(p,q) = (2,3)` this is the `E_m` identity (`m = r + 3`), at `(2,2)` the `D_n` one. -/
theorem star_coxeter_poly (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (A : Matrix (Fin (p + q + r - 2)) (Fin (p + q + r - 2)) ℤ)
    (hA : ∀ a b : Fin (p + q + r - 2), A a b =
      if (a : ℕ) = b then 2
      else if (((b : ℕ) = a + 1 ∧ (b : ℕ) ≠ r + p - 1) ∨ ((a : ℕ) = r - 1 ∧ (b : ℕ) = r + p - 1)) ∨
          (((a : ℕ) = b + 1 ∧ (a : ℕ) ≠ r + p - 1) ∨ ((b : ℕ) = r - 1 ∧ (a : ℕ) = r + p - 1))
        then -1 else 0) :
    (X - 1) * Matrix.charpoly ((List.finRange (p + q + r - 2)).map (fun i =>
        1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A)).prod
      = X ^ (r + 1) * (X ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), X ^ i) *
            (∑ i ∈ Finset.range (q - 1), X ^ i))
        - (X ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), X ^ i) *
            (∑ i ∈ Finset.range (q - 1), X ^ i) : ℤ[X]).reverse :=
  StarCoxeter.star_coxeter_poly p q r hp hq hr A hA

lemma F_rw (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (x : ℝ) :
    x ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), x ^ i) * (∑ i ∈ Finset.range (q - 1), x ^ i)
      = Limit.F (p - 1) (q - 1) x := by
  unfold Limit.F g
  rw [show p + q - 2 = (p - 1) + (q - 1) by omega]

lemma not_bc (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : ¬ (p = 2 ∧ q = 2)) :
    ¬ (p - 1 = 1 ∧ q - 1 = 1) := by omega

/-- **(2) The ladder limit `L(p,q)`.**  For `p, q ≥ 2` with `(p,q) ≠ (2,2)`, the real polynomial
`F_{p,q}(x) = x^(p+q−2) − [p−1]_x·[q−1]_x` has exactly one root `L > 1`, and `L < 2`. -/
theorem star_limit_exists_unique (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : ¬ (p = 2 ∧ q = 2)) :
    ∃ L : ℝ, 1 < L ∧ L < 2 ∧
      L ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), L ^ i) * (∑ i ∈ Finset.range (q - 1), L ^ i) = 0 ∧
      ∀ y : ℝ, 1 < y →
        y ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), y ^ i) * (∑ i ∈ Finset.range (q - 1), y ^ i) = 0 →
        y = L := by
  obtain ⟨L, h1, h2, h3, h4⟩ := Limit.exists_unique_root (b := p - 1) (c := q - 1) (by omega) (by omega)
    (not_bc p q hp hq hpq)
  refine ⟨L, h1, h2, by rw [F_rw p q hp hq]; exact h3, fun y hy hFy => h4 y hy ?_⟩
  rw [F_rw p q hp hq] at hFy; exact hFy

lemma eval_map_g (m : ℕ) (y : ℝ) : ((g (X : ℤ[X]) m).map (Int.castRingHom ℝ)).eval y = g y m := by
  simp [g, Polynomial.map_sum, Polynomial.eval_finsetSum]

/-- The real form of (1): `(y − 1)·charpoly(y) = Φ_r(y)`. -/
lemma eval_identity (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (A : Matrix (Fin (p + q + r - 2)) (Fin (p + q + r - 2)) ℤ)
    (hA : ∀ a b : Fin (p + q + r - 2), A a b =
      if (a : ℕ) = b then 2
      else if (((b : ℕ) = a + 1 ∧ (b : ℕ) ≠ r + p - 1) ∨ ((a : ℕ) = r - 1 ∧ (b : ℕ) = r + p - 1)) ∨
          (((a : ℕ) = b + 1 ∧ (a : ℕ) ≠ r + p - 1) ∨ ((b : ℕ) = r - 1 ∧ (a : ℕ) = r + p - 1))
        then -1 else 0) (y : ℝ) :
    (y - 1) * ((Matrix.charpoly ((List.finRange (p + q + r - 2)).map (fun i =>
        1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A)).prod).map
          (Int.castRingHom ℝ)).eval y = Limit.Phi (p - 1) (q - 1) r y := by
  have h := star_coxeter_poly p q r hp hq hr A hA
  rw [show p + q - 2 = (p - 1) + (q - 1) by omega,
    show (∑ i ∈ Finset.range (p - 1), (X : ℤ[X]) ^ i) = g X (p - 1) from rfl,
    show (∑ i ∈ Finset.range (q - 1), (X : ℤ[X]) ^ i) = g X (q - 1) from rfl,
    StarCoxeter.F_reverse (p - 1) (q - 1) (by omega) (by omega)] at h
  have h2 := congrArg (fun P => (P.map (Int.castRingHom ℝ)).eval y) h
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, eval_map_g] at h2
  rw [h2]
  unfold Limit.Phi Limit.F Limit.Fs
  ring

/-- Real-root ladder used in the spectral theorem (3).  For `p, q ≥ 2` with `(p,q) ≠ (2,2)`, the
Cartan matrices of `T(p,q,r)` as in (1), and `L > 1` a root of `F_{p,q}`: there are `r₀ ≥ 2` and
`λ : ℕ → ℝ` such that for every `r ≥ r₀`, `λ_r ∈ (1, L)` is a root of the characteristic
polynomial of the Coxeter element of `T(p,q,r)` and no real number above `λ_r` is a root (so
`λ_r` is its largest real eigenvalue); `λ_r` is strictly increasing for `r ≥ r₀`; and
`λ_r → L`. The selected theorem `star_ladder_limit` below adds the complex-root
modulus bound to this real-root statement. -/
theorem star_ladder_real_limit (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : ¬ (p = 2 ∧ q = 2))
    (A : (r : ℕ) → Matrix (Fin (p + q + r - 2)) (Fin (p + q + r - 2)) ℤ)
    (hA : ∀ (r : ℕ) (a b : Fin (p + q + r - 2)), A r a b =
      if (a : ℕ) = b then 2
      else if (((b : ℕ) = a + 1 ∧ (b : ℕ) ≠ r + p - 1) ∨ ((a : ℕ) = r - 1 ∧ (b : ℕ) = r + p - 1)) ∨
          (((a : ℕ) = b + 1 ∧ (a : ℕ) ≠ r + p - 1) ∨ ((b : ℕ) = r - 1 ∧ (a : ℕ) = r + p - 1))
        then -1 else 0)
    (L : ℝ) (hL1 : 1 < L)
    (hL : L ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), L ^ i) * (∑ i ∈ Finset.range (q - 1), L ^ i) = 0) :
    ∃ lam : ℕ → ℝ, ∃ r0 : ℕ, 2 ≤ r0 ∧
      (∀ r, r0 ≤ r →
        (1 < lam r ∧ lam r < L) ∧
        ((Matrix.charpoly ((List.finRange (p + q + r - 2)).map (fun i =>
            1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A r)).prod).map
              (Int.castRingHom ℝ)).eval (lam r) = 0 ∧
        ∀ y : ℝ, lam r < y →
          ((Matrix.charpoly ((List.finRange (p + q + r - 2)).map (fun i =>
            1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A r)).prod).map
              (Int.castRingHom ℝ)).eval y ≠ 0) ∧
      (∀ r, r0 ≤ r → lam r < lam (r + 1)) ∧
      Tendsto lam atTop (nhds L) := by
  rw [F_rw p q hp hq] at hL
  have hb : 1 ≤ p - 1 := by omega
  have hc : 1 ≤ q - 1 := by omega
  have hbc := not_bc p q hp hq hpq
  obtain ⟨r0, hr02, hr0⟩ := Limit.exists_r0 hb hc hbc hL1 hL
  refine ⟨Limit.lam (p - 1) (q - 1) L, r0, hr02, fun r hr => ?_,
    fun r hr => Limit.lam_strictMono hb hc hbc hL1 hL hr0 hr,
    Limit.lam_tendsto hb hc hbc hL1 hL hr0⟩
  have hid := eval_identity p q r hp hq (by omega) (A r) (hA r)
  have hgt := Limit.lam_gt_one hb hc hbc hL1 hL hr0 hr
  refine ⟨⟨hgt, Limit.lam_lt_L hb hc hbc hL1 hL hr0 hr⟩, ?_, fun y hy => ?_⟩
  · have h0 := (Limit.lam_mem hb hc hbc hL1 hL hr0 hr).2
    have h1 := hid (Limit.lam (p - 1) (q - 1) L r)
    rw [h0] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by linarith)
  · intro h0
    have h1 := hid y
    rw [h0, mul_zero] at h1
    exact Limit.lam_max hb hc hbc hL1 hL hr0 hr hy h1.symm

/-- Evaluate an integer polynomial at a real number through either scalar field. -/
lemma eval_int_complex_of_real (P : ℤ[X]) (x : ℝ) :
    (P.map (Int.castRingHom ℂ)).eval (x : ℂ) =
      (((P.map (Int.castRingHom ℝ)).eval x : ℝ) : ℂ) := by
  have hcomp : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
    ext
    simp
  rw [← hcomp, ← Polynomial.map_map]
  simpa using (Polynomial.eval_map_apply (f := Complex.ofRealHom)
    (p := P.map (Int.castRingHom ℝ)) x)

/-- **(3) The Coxeter spectral-radius ladder.** For every fixed nondegenerate
pair of arms, the eventual positive characteristic root bounds the modulus of
EVERY complex characteristic root. Its strict increase and limit are therefore
statements about the actual spectral radius, not only the real spectrum.
The Pisot property of the limit is not asserted. -/
theorem star_ladder_limit (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : ¬ (p = 2 ∧ q = 2))
    (A : (r : ℕ) → Matrix (Fin (p + q + r - 2)) (Fin (p + q + r - 2)) ℤ)
    (hA : ∀ (r : ℕ) (a b : Fin (p + q + r - 2)), A r a b =
      if (a : ℕ) = b then 2
      else if (((b : ℕ) = a + 1 ∧ (b : ℕ) ≠ r + p - 1) ∨ ((a : ℕ) = r - 1 ∧ (b : ℕ) = r + p - 1)) ∨
          (((a : ℕ) = b + 1 ∧ (a : ℕ) ≠ r + p - 1) ∨ ((b : ℕ) = r - 1 ∧ (a : ℕ) = r + p - 1))
        then -1 else 0)
    (L : ℝ) (hL1 : 1 < L)
    (hL : L ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), L ^ i) * (∑ i ∈ Finset.range (q - 1), L ^ i) = 0) :
    ∃ lam : ℕ → ℝ, ∃ r0 : ℕ, 2 ≤ r0 ∧
      (∀ r, r0 ≤ r →
        (1 < lam r ∧ lam r < L) ∧
        ((Matrix.charpoly ((List.finRange (p + q + r - 2)).map (fun i =>
            1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A r)).prod).map
              (Int.castRingHom ℝ)).eval (lam r) = 0 ∧
        ∀ y : ℝ, lam r < y →
          ((Matrix.charpoly ((List.finRange (p + q + r - 2)).map (fun i =>
            1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A r)).prod).map
              (Int.castRingHom ℝ)).eval y ≠ 0) ∧
      (∀ r, r0 ≤ r → ∀ z : ℂ,
        ((Matrix.charpoly ((List.finRange (p + q + r - 2)).map (fun i =>
            1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A r)).prod).map
              (Int.castRingHom ℂ)).eval z = 0 → ‖z‖ ≤ lam r) ∧
      (∀ r, r0 ≤ r → lam r < lam (r + 1)) ∧
      Tendsto lam atTop (nhds L) := by
  obtain ⟨lam, r0, hr02, hlam, hstep, hlim⟩ :=
    star_ladder_real_limit p q hp hq hpq A hA L hL1 hL
  refine ⟨lam, r0, hr02, hlam, ?_, hstep, hlim⟩
  intro r hr z hz
  by_contra hbound
  have hlarge : lam r < ‖z‖ := lt_of_not_ge hbound
  have hnorm : 1 < ‖z‖ := (hlam r hr).1.1.trans hlarge
  have hpos := StarSpectral.root_pos_real_of_one_lt_norm p q r hp hq
    (by omega) (A r) (hA r) z hz hnorm
  have hreal : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [hpos.1]
  have habs : ‖z‖ = z.re := by
    calc
      ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm hreal
      _ = z.re := by rw [Complex.norm_real, Real.norm_of_nonneg hpos.2.le]
  have hroot :
      ((Matrix.charpoly ((List.finRange (p + q + r - 2)).map (fun i =>
          1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A r)).prod).map
            (Int.castRingHom ℝ)).eval z.re = 0 := by
    apply Complex.ofReal_injective
    have hz' := hz
    rw [hreal, eval_int_complex_of_real] at hz'
    simpa only [Complex.ofReal_zero] using hz'
  exact (hlam r hr).2.2 z.re (by simpa only [habs] using hlarge) hroot

/-- **(4) The ladder equation is equivalent to the growth-rate equation of the triangle groups
`(p,q,∞)`** (kernel-held in PALOMAR-2026-10-17-000013; only the equivalence is proved here).
For `p, q ≥ 2` and `τ > 0`: `F_{p,q}(τ) = 0` if and only if
`(τ⁻¹ + ⋯ + τ^(−(p−1)))·(τ⁻¹ + ⋯ + τ^(−(q−1))) = 1`. -/
theorem star_limit_growth_equation (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (τ : ℝ) (hτ : 0 < τ) :
    τ ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), τ ^ i) * (∑ i ∈ Finset.range (q - 1), τ ^ i) = 0
      ↔ (∑ i ∈ Finset.Icc 1 (p - 1), (τ ^ i)⁻¹) * (∑ i ∈ Finset.Icc 1 (q - 1), (τ ^ i)⁻¹) = 1 := by
  rw [F_rw p q hp hq, Limit.F_eq_zero_iff hτ, Limit.sum_Icc_inv, Limit.sum_Icc_inv]
  rfl

/-- **(5) The plastic number is the least ladder limit.**  For `p, q ≥ 2` with `(p,q) ≠ (2,2)`,
`ρ` a real root of `x³ = x + 1` and `L > 1` a root of `F_{p,q}`: `ρ ≤ L`, with `L = ρ` exactly
when `(p,q) = (2,3)` or `(3,2)`. -/
theorem star_limit_plastic_min (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : ¬ (p = 2 ∧ q = 2))
    (rho : ℝ) (hrho : rho ^ 3 = rho + 1) (L : ℝ) (hL1 : 1 < L)
    (hL : L ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), L ^ i) * (∑ i ∈ Finset.range (q - 1), L ^ i) = 0) :
    rho ≤ L ∧ (L = rho ↔ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)) := by
  rw [F_rw p q hp hq] at hL
  obtain ⟨h1, h2⟩ := Limit.rho_le_L (b := p - 1) (c := q - 1) (by omega) (by omega)
    (not_bc p q hp hq hpq) hrho hL1 hL
  refine ⟨h1, h2.trans ?_⟩
  omega

end StarLadders

/-! ### Axiom audit -/

#print axioms StarLadders.star_coxeter_poly
#print axioms StarLadders.star_limit_exists_unique
#print axioms StarLadders.star_ladder_limit
#print axioms StarLadders.star_limit_growth_equation
#print axioms StarLadders.star_limit_plastic_min
