module
public import Mathlib
public import CoxElt
public import StarTreeDet

@[expose] public section
/-!
# The Coxeter polynomials of the star trees `T(p,q,r)`

`T(p,q,r)`: three arms of `p`, `q`, `r` nodes, each COUNTED WITH the centre
(so `E_m = T(2,3,m-3)`, `D_n = T(2,2,n-2)`), on `p + q + r - 2` nodes labelled
`0..r-2` the long arm (tip `0`), centre `r-1`, `r..r+p-2` the arm of `p-1` nodes,
`r+p-1..p+q+r-3` the arm of `q-1` nodes.  Edges: consecutive labels except
`(r+p-2, r+p-1)`, together with `(r-1, r+p-1)`.

With `[m] = 1 + X + ⋯ + X^(m-1)` and `F_{p,q} = X^(p+q-2) − [p-1]·[q-1]`,
`(X − 1)·charpoly(s_0 ⋯ s_{n-1}) = X^(r+1)·F_{p,q} − F_{p,q}^*`, `F^*` the reversal
(Evripidou, Colloq. Math. 141 (2015), Thm 2.2(a); Gross–Hironaka–McMullen,
J. Number Theory 129 (2009), Prop. 4.2).  The Coxeter element is the geometric
representation product of `PlasticThreshold.CoxElt`, and `charpoly = det(X·U + Uᵀ)`
is Howlett's identity (`CoxElt.charpoly_cox`); the determinant is
`StarLadders.TreeDet.det_star`.
-/

namespace StarLadders.StarCoxeter

open Polynomial Matrix StarLadders.TreeDet

/-- `charpoly(c) = det(X·U + Uᵀ)` is the star determinant `d (star a b) X n`. -/
theorem charpoly_star (n a b : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j : Fin n, A i j = if (i : ℕ) = j then 2 else if star a b i j then -1 else 0) :
    (PlasticThreshold.CoxElt.cox A).charpoly = d (star a b) (X : ℤ[X]) n := by
  have hsymm : Aᵀ = A := by
    ext i j
    rw [transpose_apply, hA, hA, star_symm a b j i]
    by_cases h : (i : ℕ) = j
    · simp [h]
    · have h' : ¬ ((j : ℕ) = i) := fun e => h e.symm
      simp [h, h']
  have hdiag : ∀ i, A i i = 2 := fun i => by rw [hA]; simp
  rw [PlasticThreshold.CoxElt.charpoly_cox A hsymm hdiag]
  unfold d
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, transpose_apply,
    PlasticThreshold.CoxElt.Uup, M, smul_eq_mul]
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · have h1 : ¬ j < i := by rw [Fin.lt_def]; omega
    have h1' : i < j := by rw [Fin.lt_def]; omega
    have h2 : ¬ (j : ℕ) = i := by omega
    have h3 : ¬ (i : ℕ) = j := by omega
    have h4 : ¬ j = i := fun e => h2 (congrArg Fin.val e)
    simp only [h, h1, h1', h3, h4, if_true, if_false, hA]
    by_cases he : star a b i j = true <;> simp [he]
  · have : i = j := Fin.ext h
    subst this
    simp
  · have h1 : ¬ i < j := by rw [Fin.lt_def]; omega
    have h1' : j < i := by rw [Fin.lt_def]; omega
    have h2 : ¬ (j : ℕ) = i := by omega
    have h3 : ¬ (i : ℕ) = j := by omega
    have h5 : ¬ i = j := fun e => h3 (congrArg Fin.val e)
    have h6 : ¬ (i : ℕ) < j := by omega
    simp only [h6, h1, h1', h2, h3, h5, if_true, if_false, hA, star_symm a b j i]
    by_cases he : star a b i j = true <;> simp [he]

/-! ### The polynomial algebra -/

lemma g_succ' {R : Type*} [CommRing R] (x : R) (m : ℕ) : g x (m + 1) = 1 + x * g x m := by
  simp only [g, Finset.sum_range_succ', pow_succ, Finset.mul_sum, pow_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma g_mul {R : Type*} [CommRing R] (x : R) (m : ℕ) : (x - 1) * g x m = x ^ m - 1 := by
  induction m with
  | zero => simp [g]
  | succ m ih =>
    simp only [g, Finset.sum_range_succ] at ih ⊢
    rw [mul_add, ih]
    ring

lemma natDegree_g (m : ℕ) : (g (X : ℤ[X]) m).natDegree ≤ m - 1 := by
  unfold g
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have := Finset.mem_range.mp hi
  exact (natDegree_X_pow_le i).trans (by omega)

lemma reflect_g (m : ℕ) : reflect m (g (X : ℤ[X]) m) = X * g X m := by
  induction m with
  | zero => simp [g]
  | succ m ih =>
    rw [g_succ', reflect_add, reflect_one]
    have h : reflect (1 + m) (X * g (X : ℤ[X]) m) = reflect 1 X * reflect m (g X m) :=
      reflect_mul X (g X m) (natDegree_X_le) ((natDegree_g m).trans (by omega))
    rw [add_comm m 1, h, reflect_one_X, one_mul, ih, add_comm 1 m]
    have hs : g (X : ℤ[X]) (m + 1) = g X m + X ^ m := by simp [g, Finset.sum_range_succ]
    have hs' := g_succ' (X : ℤ[X]) m
    linear_combination X * hs' - X * hs

/-- **The reversal** `F^* = 1 − X²·[b]·[c]` of `F = X^(b+c) − [b]·[c]`, `b, c ≥ 1`. -/
theorem F_reverse (b c : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (X ^ (b + c) - g (X : ℤ[X]) b * g X c).reverse = 1 - X ^ 2 * (g X b * g X c) := by
  have hlt : (g (X : ℤ[X]) b * g X c).natDegree < (X ^ (b + c) : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    have := natDegree_mul_le (p := g (X : ℤ[X]) b) (q := g X c)
    have := natDegree_g b
    have := natDegree_g c
    omega
  have hdeg : (X ^ (b + c) - g (X : ℤ[X]) b * g X c).natDegree = b + c := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  unfold reverse
  rw [hdeg, reflect_sub, reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero,
    reflect_mul _ _ ((natDegree_g b).trans (by omega)) ((natDegree_g c).trans (by omega)),
    reflect_g, reflect_g]
  ring

/-- **The polynomial identity** behind S1: with `p = b+1`, `q = c+1`, `r = a+1`. -/
theorem Dc_identity (a b c : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (X - 1) * Dc (X : ℤ[X]) a b c
      = X ^ (a + 2) * (X ^ (b + c) - g X b * g X c)
        - (X ^ (b + c) - g X b * g X c : ℤ[X]).reverse := by
  rw [F_reverse b c hb hc]
  have hb' := g_mul (X : ℤ[X]) b
  have hc' := g_mul (X : ℤ[X]) c
  have ha' := g_mul (X : ℤ[X]) (a + 1)
  have e1 : (X : ℤ[X]) ^ (b + c) = ((X - 1) * g X b + 1) * ((X - 1) * g X c + 1) := by
    rw [pow_add]; rw [hb', hc']; ring
  have e2 : (X : ℤ[X]) ^ (a + 2) = X * ((X - 1) * g X (a + 1) + 1) := by
    rw [ha']; ring
  rw [e1, e2]
  simp only [Dc, g_succ' (X : ℤ[X]) b, g_succ' (X : ℤ[X]) c]
  ring

/-- **S1, the Coxeter polynomial of `T(p,q,r)`**, for all `p, q, r ≥ 2`. -/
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
  have hA' : ∀ i j : Fin (p + q + r - 2), A i j =
      if (i : ℕ) = j then 2 else if star (r - 1) (p - 1) i j then -1 else 0 := by
    intro i j
    rw [hA]
    by_cases h : (i : ℕ) = j
    · simp [h]
    · rw [if_neg h, if_neg h]
      congr 1
      simp only [TreeDet.star, decide_eq_true_eq]
      apply propext
      omega
  have hc : (List.finRange (p + q + r - 2)).map (fun i =>
        1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A)
      = (List.finRange (p + q + r - 2)).map (PlasticThreshold.CoxElt.refl A) := rfl
  rw [hc]
  have hcox := charpoly_star (p + q + r - 2) (r - 1) (p - 1) A hA'
  unfold PlasticThreshold.CoxElt.cox PlasticThreshold.CoxElt.P at hcox
  rw [hcox]
  have hn : p + q + r - 2 = (r - 1) + (p - 1) + (q - 1) + 1 := by omega
  rw [hn, det_star]
  have e1 : r + 1 = (r - 1) + 2 := by omega
  have e2 : p + q - 2 = (p - 1) + (q - 1) := by omega
  rw [e1, e2]
  exact Dc_identity (r - 1) (p - 1) (q - 1) (by omega) (by omega)

end StarLadders.StarCoxeter
