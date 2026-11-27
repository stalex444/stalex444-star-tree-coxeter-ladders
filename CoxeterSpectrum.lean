module
public import Mathlib
public import CoxElt
public import SpectrumAux

@[expose] public section

/-!
# Spectrum of a height-graded symmetric Coxeter matrix

Howlett's identity expresses the Coxeter polynomial as `det (z U + Uᵀ)`.
If every oriented edge raises an integral height by one, a diagonal change
of basis, with entries powers of a square root `s` of `z`, turns this pencil
into `s ((s + s⁻¹) I - B)`, where `B` is a real symmetric matrix.
Its spectrum is real. Consequently a Coxeter root of modulus greater than
one is a positive real number.

The proof works directly with the ordered reflection product; it does not
assume conjugacy to a different Coxeter ordering.
-/

namespace StarLadders.CoxeterSpectrum

open Matrix Polynomial

variable {n : ℕ}

/-- Evaluate Howlett's characteristic-polynomial identity at a complex scalar. -/
theorem eval_charpoly_eq_det (A : Matrix (Fin n) (Fin n) ℤ)
    (hsymm : Aᵀ = A) (hdiag : ∀ i, A i i = 2) (z : ℂ) :
    (((PlasticThreshold.CoxElt.cox A).charpoly).map (Int.castRingHom ℂ)).eval z =
      (z • (PlasticThreshold.CoxElt.Uup A).map (Int.castRingHom ℂ) +
        ((PlasticThreshold.CoxElt.Uup A).map (Int.castRingHom ℂ))ᵀ).det := by
  rw [PlasticThreshold.CoxElt.charpoly_cox A hsymm hdiag, Polynomial.eval_map]
  change (Polynomial.eval₂RingHom (Int.castRingHom ℂ) z) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C]

/-- A Coxeter root of modulus greater than one is positive real whenever
the nonzero off-diagonal entries respect a unit-increment height. -/
theorem root_pos_real_of_one_lt_norm (A : Matrix (Fin n) (Fin n) ℤ)
    (hsymm : Aᵀ = A) (hdiag : ∀ i, A i i = 2)
    (height : Fin n → ℤ)
    (hheight : ∀ i j, i < j → A i j ≠ 0 → height j = height i + 1)
    (z : ℂ)
    (hz : (((PlasticThreshold.CoxElt.cox A).charpoly).map (Int.castRingHom ℂ)).eval z = 0)
    (hnorm : 1 < ‖z‖) : z.im = 0 ∧ 0 < z.re := by
  classical
  have hz0 : z ≠ 0 := by
    intro h
    norm_num [h] at hnorm
  obtain ⟨s, hsz⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < (2 : ℕ))
  have hs : s ≠ 0 := by
    intro h
    apply hz0
    rw [← hsz, h]
    simp
  have hcast (a : ℤ) : Complex.ofRealHom (a : ℝ) = (Int.castRingHom ℂ) a :=
    map_intCast Complex.ofRealHom a
  let U : Matrix (Fin n) (Fin n) ℂ :=
    (PlasticThreshold.CoxElt.Uup A).map (Int.castRingHom ℂ)
  let M : Matrix (Fin n) (Fin n) ℂ := s ^ 2 • U + Uᵀ
  let B : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => if i = j then 0 else -(A i j : ℝ)
  let N : Matrix (Fin n) (Fin n) ℂ :=
    (s + s⁻¹) • 1 - B.map Complex.ofRealHom
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => s ^ height i)
  have hAsym : ∀ i j, A j i = A i j := by
    intro i j
    exact congrFun (congrFun hsymm i) j
  have hBsym : Bᵀ = B := by
    ext i j
    change (if j = i then (0 : ℝ) else -(A j i : ℝ)) =
      (if i = j then 0 else -(A i j : ℝ))
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h, hAsym]
  have hM : M.det = 0 := by
    simpa [M, U, hsz] using (eval_charpoly_eq_det A hsymm hdiag z).symm.trans hz
  have hDM : D * M = s • (N * D) := by
    ext i j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst j
      simp only [M, U, N, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.map, Matrix.transpose, Matrix.of_apply, Matrix.one_apply,
        PlasticThreshold.CoxElt.Uup, lt_self_iff_false, ite_false, ite_true,
        map_one, map_zero, smul_eq_mul, mul_one, sub_zero]
      have hi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
      linear_combination -(s ^ height i) * hi
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hnot : ¬ j < i := not_lt.mpr hlt.le
        simp only [M, U, N, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.map, Matrix.transpose, Matrix.of_apply, Matrix.one_apply,
          PlasticThreshold.CoxElt.Uup, hlt, hnot, hij, Ne.symm hij, ite_true,
          ite_false, map_zero, map_neg, smul_eq_mul, mul_zero, zero_sub, neg_neg,
          add_zero]
        by_cases ha : A i j = 0
        · simp [ha]
        · rw [hheight i j hlt ha, zpow_add₀ hs, zpow_one]
          rw [hcast]
          ring
      · have hnot : ¬ i < j := not_lt.mpr hgt.le
        simp only [M, U, N, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.map, Matrix.transpose, Matrix.of_apply, Matrix.one_apply,
          PlasticThreshold.CoxElt.Uup, hgt, hnot, hij, Ne.symm hij, ite_true,
          ite_false, map_zero, map_neg, smul_eq_mul, mul_zero, zero_sub, neg_neg,
          zero_add, hAsym]
        by_cases ha : A j i = 0
        · have ha' : A i j = 0 := by simpa [hAsym] using ha
          simp [ha']
        · rw [hheight j i hgt ha, zpow_add₀ hs, zpow_one]
          rw [hcast]
          ring
  have hD : D.det ≠ 0 := by
    change (diagonal (fun i => s ^ height i)).det ≠ 0
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero (height i) hs
  have hN : N.det = 0 := by
    have h := congrArg Matrix.det hDM
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, hM, mul_zero] at h
    have h' : N.det * D.det = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hs)
    exact (mul_eq_zero.mp h').resolve_right hD
  have hreal : (s + s⁻¹).im = 0 :=
    SpectrumAux.scalar_real_of_det_eq_zero B hBsym (s + s⁻¹) hN
  rcases SpectrumAux.norm_sq_eq_one_or_pos_real s hs hreal with hunit | hpos
  · rw [hsz] at hunit
    linarith
  · simpa [hsz] using hpos

end StarLadders.CoxeterSpectrum
