module
public import Mathlib
public import CoxeterSpectrum

@[expose] public section
/-!
# The spectral bound for the explicitly ordered star-tree Coxeter element

The height function below increases by one along every edge oriented by the
vertex order.  The general diagonal-similarity argument in `CoxeterSpectrum`
therefore applies to precisely the Cartan matrices used in the compared
statements, without assuming conjugacy of different Coxeter orderings.
-/

namespace StarLadders.StarSpectral

open Matrix

/-- Height compatible with the three arms in the submitted node ordering. -/
def height {n : ℕ} (p r : ℕ) (i : Fin n) : ℤ :=
  if (i : ℕ) < r + p - 1 then (i : ℤ) else (i : ℤ) - (p : ℤ) + 1

/-- Every increasing star-tree edge increases the height by one. -/
lemma height_step {n : ℕ} (p r : ℕ) (hp : 2 ≤ p) (hr : 2 ≤ r)
    (i j : Fin n) (hij : i < j)
    (hedge :
      (((j : ℕ) = i + 1 ∧ (j : ℕ) ≠ r + p - 1) ∨
        ((i : ℕ) = r - 1 ∧ (j : ℕ) = r + p - 1)) ∨
      (((i : ℕ) = j + 1 ∧ (i : ℕ) ≠ r + p - 1) ∨
        ((j : ℕ) = r - 1 ∧ (i : ℕ) = r + p - 1))) :
    height p r j = height p r i + 1 := by
  have hij' : (i : ℕ) < j := hij
  unfold height
  split_ifs <;> omega

/-- Every characteristic root outside the unit disk is positive real. -/
theorem root_pos_real_of_one_lt_norm (p q r : ℕ)
    (hp : 2 ≤ p) (_hq : 2 ≤ q) (hr : 2 ≤ r)
    (A : Matrix (Fin (p + q + r - 2)) (Fin (p + q + r - 2)) ℤ)
    (hA : ∀ a b : Fin (p + q + r - 2), A a b =
      if (a : ℕ) = b then 2
      else if (((b : ℕ) = a + 1 ∧ (b : ℕ) ≠ r + p - 1) ∨
          ((a : ℕ) = r - 1 ∧ (b : ℕ) = r + p - 1)) ∨
        (((a : ℕ) = b + 1 ∧ (a : ℕ) ≠ r + p - 1) ∨
          ((b : ℕ) = r - 1 ∧ (a : ℕ) = r + p - 1))
        then -1 else 0)
    (z : ℂ)
    (hz : (((PlasticThreshold.CoxElt.cox A).charpoly).map
      (Int.castRingHom ℂ)).eval z = 0)
    (hnorm : 1 < ‖z‖) : z.im = 0 ∧ 0 < z.re := by
  have hsymm : Aᵀ = A := by
    ext i j
    simp only [transpose_apply, hA]
    by_cases hij : (i : ℕ) = j
    · have hji : (j : ℕ) = i := hij.symm
      rw [ite_eq_left hji, ite_eq_left hij]
    · have hji : ¬ (j : ℕ) = i := fun h => hij h.symm
      simp only [ite_eq_right hij, ite_eq_right hji]
      congr 1
      exact propext or_comm
  have hdiag : ∀ i, A i i = 2 := by
    intro i
    rw [hA]
    simp
  apply CoxeterSpectrum.root_pos_real_of_one_lt_norm A hsymm hdiag
    (height p r) ?_ z hz hnorm
  intro i j hij hne
  apply height_step p r hp hr i j hij
  have hij' : ¬ (i : ℕ) = j := ne_of_lt hij
  by_contra hedge
  apply hne
  rw [hA, ite_eq_right hij', ite_eq_right hedge]

end StarLadders.StarSpectral
