module
public import Mathlib

@[expose] public section
/-!
# Coxeter polynomials and spectral-radius limits of the star trees `T(p,q,r)`

`T(p,q,r)` is the star tree with three arms of `p`, `q`, `r` nodes, each arm COUNTED WITH the
centre, so `E_m = T(2,3,m−3)` and `D_n = T(2,2,n−2)`.  With `[m] = 1 + X + ⋯ + X^(m−1)` and
`F_{p,q} = X^(p+q−2) − [p−1]·[q−1]`, the entry compares exactly these five statements:

1. `star_coxeter_poly`: for all `p, q, r ≥ 2`,
   `(X − 1)·charpoly(c) = X^(r+1)·F_{p,q} − F_{p,q}^*` for the Coxeter element `c` of `T(p,q,r)`,
   `F^*` the reversal (Evripidou, Colloq. Math. 141 (2015), Thm 2.2(a), p. 215, case `i = 0`;
   Gross–Hironaka–McMullen, J. Number Theory 129 (2009), Prop. 4.2, with base tree
   `(A_{p+q−1}, p)`).
2. `star_limit_exists_unique`: for `(p,q) ≠ (2,2)`, `F_{p,q}` has exactly one real root
   `L(p,q) > 1`, and `L(p,q) < 2` (Evripidou 2015, Thm 2.3(1); this restates statements of
   PALOMAR-2026-10-17-000013 through (4)).
3. `star_ladder_limit`: the positive eigenvalue `λ_r` of `c` exists for `r ≥ r₀`, lies in
   `(1, L)`, and bounds the modulus of every complex characteristic root. Thus `λ_r` is
   the spectral radius; it increases strictly in `r` and tends to `L(p,q)` (Evripidou 2015,
   Thm 2.3(1), pp. 215–216, and Lemma 3.3; spectral control: McMullen, Publ. Math. IHES 95
   (2002), Prop. 5.3 and Cor. 5.4, proved here for the explicit star-tree ordering).
4. `star_limit_growth_equation`: for `τ > 0`, `F_{p,q}(τ) = 0` if and only if
   `(τ⁻¹ + ⋯ + τ^(−(p−1)))·(τ⁻¹ + ⋯ + τ^(−(q−1))) = 1`, the equation of the growth rate of the
   triangle Coxeter group `(p,q,∞)` (kernel-held in PALOMAR-2026-10-17-000013; this statement
   proves only the equivalence of the two equations).  (Kellerhals–Liechti, Transform. Groups 28
   (2023), Prop. 2, relate Star(p,q,r) to the compact (p,q,r) triangle group for finite r; the
   (p,q,∞) growth equation is Steinberg's formula, printed in Floyd, Math. Ann. 293 (1992),
   p. 479, and Kellerhals, Algebr. Geom. Topol. 13 (2013), (5-5)–(5-6).)
5. `star_limit_plastic_min`: `ρ ≤ L(p,q)` for `ρ³ = ρ + 1`, with equality exactly at
   `(p,q) = (2,3), (3,2)`.  Through (4) this is published in triangle-group form: Kellerhals
   2013, §5.2, Proposition (p. 1022) and Remark (p. 1023), the minimum is the plastic number,
   attained only at `(2,3,∞)`; Floyd 1992, Theorem (p. 476) and p. 482, the value and the
   minimality.  The ladder form also follows from McMullen 2002, Thms 7.4, 7.6.  It restates a
   statement of PALOMAR-2026-10-17-000013.

All five are classical; the contribution is the kernel certificate.  Hypotheses are inline and
the compared surface uses only Mathlib vocabulary.
-/

namespace StarLadders

open Polynomial Filter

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
            (∑ i ∈ Finset.range (q - 1), X ^ i) : ℤ[X]).reverse := by
  sorry

/-- **(2) The ladder limit `L(p,q)`.**  For `p, q ≥ 2` with `(p,q) ≠ (2,2)`, the real polynomial
`F_{p,q}(x) = x^(p+q−2) − [p−1]_x·[q−1]_x` has exactly one root `L > 1`, and `L < 2`. -/
theorem star_limit_exists_unique (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : ¬ (p = 2 ∧ q = 2)) :
    ∃ L : ℝ, 1 < L ∧ L < 2 ∧
      L ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), L ^ i) * (∑ i ∈ Finset.range (q - 1), L ^ i) = 0 ∧
      ∀ y : ℝ, 1 < y →
        y ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), y ^ i) * (∑ i ∈ Finset.range (q - 1), y ^ i) = 0 →
        y = L := by
  sorry

/-- **(3) The star ladder converges to `L(p,q)`.**  For `p, q ≥ 2` with `(p,q) ≠ (2,2)`, the
Cartan matrices of `T(p,q,r)` as in (1), and `L > 1` a root of `F_{p,q}`: there are `r₀ ≥ 2` and
`λ : ℕ → ℝ` such that for every `r ≥ r₀`, `λ_r ∈ (1, L)` is a root of the characteristic
polynomial of the Coxeter element of `T(p,q,r)` and no real number above `λ_r` is a root (so
`λ_r` is its largest real eigenvalue); `λ_r` is strictly increasing for `r ≥ r₀`; and
`λ_r → L`. Every complex characteristic root has modulus at most `λ_r`, so this is the
spectral radius (Evripidou 2015, Thm 2.3(1); McMullen 2002, Prop. 5.3 and Cor. 5.4).
The Pisot property of `L` and an explicit onset threshold are not asserted. -/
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
  sorry

/-- **(4) The ladder equation is equivalent to the growth-rate equation of the triangle groups
`(p,q,∞)`** (kernel-held in PALOMAR-2026-10-17-000013; only the equivalence is proved here).
For `p, q ≥ 2` and `τ > 0`: `F_{p,q}(τ) = 0` if and only if
`(τ⁻¹ + ⋯ + τ^(−(p−1)))·(τ⁻¹ + ⋯ + τ^(−(q−1))) = 1`. -/
theorem star_limit_growth_equation (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (τ : ℝ) (hτ : 0 < τ) :
    τ ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), τ ^ i) * (∑ i ∈ Finset.range (q - 1), τ ^ i) = 0
      ↔ (∑ i ∈ Finset.Icc 1 (p - 1), (τ ^ i)⁻¹) * (∑ i ∈ Finset.Icc 1 (q - 1), (τ ^ i)⁻¹) = 1 := by
  sorry

/-- **(5) The plastic number is the least ladder limit.**  For `p, q ≥ 2` with `(p,q) ≠ (2,2)`,
`ρ` a real root of `x³ = x + 1` and `L > 1` a root of `F_{p,q}`: `ρ ≤ L`, with `L = ρ` exactly
when `(p,q) = (2,3)` or `(3,2)`. -/
theorem star_limit_plastic_min (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : ¬ (p = 2 ∧ q = 2))
    (rho : ℝ) (hrho : rho ^ 3 = rho + 1) (L : ℝ) (hL1 : 1 < L)
    (hL : L ^ (p + q - 2) - (∑ i ∈ Finset.range (p - 1), L ^ i) * (∑ i ∈ Finset.range (q - 1), L ^ i) = 0) :
    rho ≤ L ∧ (L = rho ↔ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)) := by
  sorry

end StarLadders
