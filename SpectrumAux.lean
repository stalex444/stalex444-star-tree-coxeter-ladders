module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Elementary ingredients for the spectrum of a tree Coxeter element

A singular scalar shift of a Hermitian matrix has a real shift parameter.
The change of variable `a = s + s⁻¹` then places `s²` on the unit circle or
on the positive real axis.  These are the scalar ingredients in the
adjacency-matrix argument for McMullen (2002), Proposition 5.3.
-/

namespace StarLadders.SpectrumAux

open scoped Matrix

/-- A scalar giving a singular shift of a Hermitian matrix is real. -/
theorem scalar_real_of_hermitian_det_eq_zero {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) (a : ℂ)
    (ha : Matrix.det (a • (1 : Matrix (Fin n) (Fin n) ℂ) - B) = 0) :
    a.im = 0 := by
  have ha' : a ∈ spectrum ℂ B := by
    apply Matrix.mem_spectrum_of_isRoot_charpoly
    simpa only [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply,
      Matrix.smul_one_eq_diagonal] using ha
  rw [hB.spectrum_eq_image_range] at ha'
  obtain ⟨x, _, hx⟩ := ha'
  rw [← hx]
  rfl

/-- The complexification of a real symmetric matrix has only real eigenvalues,
expressed directly as a determinant condition. -/
theorem scalar_real_of_det_eq_zero {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : Bᵀ = B) (a : ℂ)
    (ha : Matrix.det
      (a • (1 : Matrix (Fin n) (Fin n) ℂ) - B.map Complex.ofRealHom) = 0) :
    a.im = 0 := by
  apply scalar_real_of_hermitian_det_eq_zero (B.map Complex.ofRealHom) ?_ a ha
  apply Matrix.IsHermitian.ext
  intro i j
  change star ((B j i : ℝ) : ℂ) = ((B i j : ℝ) : ℂ)
  simpa using congrArg Complex.ofReal (congrFun (congrFun hB i) j)

/-- If `s + s⁻¹` is real, then the nonzero number `s²` either has norm one or
is positive real. -/
theorem norm_sq_eq_one_or_pos_real (s : ℂ) (hs : s ≠ 0)
    (ha : (s + s⁻¹).im = 0) :
    ‖s ^ 2‖ = 1 ∨ ((s ^ 2).im = 0 ∧ 0 < (s ^ 2).re) := by
  have hN : Complex.normSq s ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hs)
  have him : s.im * (Complex.normSq s - 1) = 0 := by
    rw [Complex.add_im, Complex.inv_im] at ha
    field_simp [hN] at ha
    nlinarith
  rcases mul_eq_zero.mp him with him | hN1
  · right
    have hre : s.re ≠ 0 := by
      intro hzero
      apply hs
      apply Complex.ext <;> simp_all
    constructor
    · simp [pow_two, Complex.mul_im, him]
    · simpa [pow_two, Complex.mul_re, him] using mul_self_pos.mpr hre
  · left
    have hnorm : Complex.normSq s = 1 := sub_eq_zero.mp hN1
    rw [norm_pow, Complex.sq_norm, hnorm]

end StarLadders.SpectrumAux
