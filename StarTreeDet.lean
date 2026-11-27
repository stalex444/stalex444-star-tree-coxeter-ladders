module
public import Mathlib

@[expose] public section
/-!
# The determinant `det(x·U + Uᵀ)` of the star trees `T(p,q,r)`

For a graph on `{0, …, n-1}` (given by a symmetric Boolean adjacency `G` on `ℕ`),
`M G x n` is the matrix `x·U + Uᵀ` of its generalized Cartan matrix, `U` the
unipotent upper part: diagonal `x + 1`, entry `-x` on an edge `i < j`, entry `-1`
on an edge `i > j`.

Three generic moves on `det (M G x n)`:
* `det_leaf0` — expansion at a leaf in position `0` whose neighbour is `1`;
* `det_rev`   — reversing the labels (`i ↦ n-1-i`) and transposing;
* `det_perm`  — relabelling by a permutation that keeps the orientation of every edge.

The star tree with arms of `a`, `b`, `c` nodes off the centre is `star a b` on
`a + b + c + 1` nodes: `0..a-1` the first arm (tip `0`), centre `a`,
`a+1..a+b` the second arm, `a+b+1..a+b+c` the third arm (each arm listed from the
centre outwards past the centre).  Its edges are the consecutive pairs except
`(a+b, a+b+1)`, together with `(a, a+b+1)`.

Main result (`det_star`): with `[m] = 1 + x + ⋯ + x^(m-1)` and arm lengths
`P = b+1`, `Q = c+1`, `R = a+1` counted with the centre,
`det = (x-2)[P][Q][R] + [P][Q] + [Q][R] + [P][R]`, over any commutative ring.
Proved by strong induction on `a + b + c`: the leaf recurrence along each arm
(the second arm via the orientation-preserving swap of the second and third arms),
down to the eight trees with every arm of at most one node.
-/

namespace StarLadders.TreeDet

open Matrix

variable {R : Type*} [CommRing R]

/-- `x • U + Uᵀ` for the graph `G` on `Fin n`, oriented by the index order. -/
def M (G : ℕ → ℕ → Bool) (x : R) (n : ℕ) : Matrix (Fin n) (Fin n) R := fun i j =>
  if (i : ℕ) = j then x + 1
  else if G i j then (if (i : ℕ) < j then -x else -1)
  else 0

/-- Its determinant. -/
def d (G : ℕ → ℕ → Bool) (x : R) (n : ℕ) : R := (M G x n).det

/-- Delete the vertex `0` and relabel `i + 1 ↦ i`. -/
def shift (G : ℕ → ℕ → Bool) : ℕ → ℕ → Bool := fun i j => G (i + 1) (j + 1)

/-- Reverse the labels `i ↦ n - 1 - i`. -/
def revG (n : ℕ) (G : ℕ → ℕ → Bool) : ℕ → ℕ → Bool := fun i j => G (n - 1 - i) (n - 1 - j)

lemma M_shift (G : ℕ → ℕ → Bool) (x : R) (n : ℕ) :
    (M G x (n + 1)).submatrix Fin.succ Fin.succ = M (shift G) x n := by
  ext i j
  simp only [submatrix_apply, M, Fin.val_succ, shift, Nat.add_right_cancel_iff,
    Nat.add_lt_add_iff_right]
  rfl

section leaf

variable (G : ℕ → ℕ → Bool) (x : R) (n : ℕ)
  (h01 : G 0 1 = true) (h10 : G 1 0 = true)
  (h0j : ∀ j, 2 ≤ j → G 0 j = false) (hj0 : ∀ j, 2 ≤ j → G j 0 = false)

include h0j in
lemma M_row0 (j : Fin (n + 2)) (hj : 2 ≤ (j : ℕ)) : M G x (n + 2) 0 j = 0 := by
  have h1 : ¬ (0 = (j : ℕ)) := by omega
  simp [M, h1, h0j j hj]

include hj0 in
lemma M_col0 (i : Fin (n + 2)) (hi : 2 ≤ (i : ℕ)) : M G x (n + 2) i 0 = 0 := by
  have h1 : ¬ ((i : ℕ) = 0) := by omega
  simp [M, h1, hj0 i hi]

include h01 in
lemma M_01 : M G x (n + 2) 0 1 = -x := by
  simp [M, h01]

include h10 in
lemma M_10 : M G x (n + 2) 1 0 = -1 := by
  simp [M, h10]

include h10 hj0 in
/-- The minor deleting row 0 and column 1. -/
lemma det_minor01 :
    ((M G x (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).det
      = -(M (shift (shift G)) x n).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun i _ => by
      rw [submatrix_apply, Fin.one_succAbove_zero,
        M_col0 G x n hj0 _ (by simp)]
      ring)]
  rw [add_zero, submatrix_apply, Fin.one_succAbove_zero, Fin.succAbove_zero,
    submatrix_submatrix, Fin.succ_zero_eq_one, M_10 G x n h10]
  have hf : (Fin.succAbove (1 : Fin (n + 2)) ∘ Fin.succ : Fin n → Fin (n + 2))
      = Fin.succ ∘ Fin.succ := by
    funext j; simp
  rw [hf, ← submatrix_submatrix, M_shift, M_shift]
  simp

include h01 h10 h0j hj0 in
/-- **The leaf recurrence** at a leaf in position `0` with neighbour `1`. -/
theorem det_leaf0 :
    d G x (n + 2) = (x + 1) * d (shift G) x (n + 1) - x * d (shift (shift G)) x n := by
  unfold d
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun j _ => by
      rw [M_row0 G x n h0j _ (by simp)]
      ring)]
  rw [add_zero, Fin.succAbove_zero, M_shift, Fin.succ_zero_eq_one, M_01 G x n h01,
    det_minor01 G x n h10 hj0]
  have h00 : M G x (n + 2) 0 0 = x + 1 := by simp [M]
  rw [h00]
  simp
  ring

end leaf

/-- **Reversal**: for a symmetric `G`, reversing the labels does not change the
determinant. -/
theorem det_rev (G : ℕ → ℕ → Bool) (hG : ∀ i j, G i j = G j i) (x : R) (n : ℕ) :
    d G x n = d (revG n G) x n := by
  unfold d
  have h : M (revG n G) x n = ((M G x n).submatrix Fin.revPerm Fin.revPerm)ᵀ := by
    ext i j
    simp only [M, revG, transpose_apply, submatrix_apply, Fin.revPerm_apply, Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    by_cases hij : (i : ℕ) = j
    · have : n - (j + 1) = n - (i + 1) := by omega
      simp [hij]
    · have h1 : ¬ (n - (j + 1) = n - (i + 1)) := by omega
      have h2 : n - 1 - (i : ℕ) = n - (i + 1) := by omega
      have h3 : n - 1 - (j : ℕ) = n - (j + 1) := by omega
      have h4 : (n - (j + 1) < n - (i + 1)) ↔ ((i : ℕ) < j) := by omega
      have h5 : G (n - (j + 1)) (n - (i + 1)) = G (n - 1 - i) (n - 1 - j) := by
        rw [hG, h2, h3]
      rw [if_neg hij, if_neg h1]
      simp only [h5, h4]
      rfl
  rw [h, det_transpose, det_submatrix_equiv_self]

/-- **Orientation-preserving relabelling**. -/
theorem det_perm (G G' : ℕ → ℕ → Bool) (x : R) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (hG : ∀ i j : Fin n, G' i j = G (σ i) (σ j))
    (hor : ∀ i j : Fin n, G' i j = true → ((i : ℕ) < j ↔ ((σ i : Fin n) : ℕ) < σ j)) :
    d G' x n = d G x n := by
  unfold d
  have h : M G' x n = (M G x n).submatrix σ σ := by
    ext i j
    simp only [M, submatrix_apply]
    by_cases hij : (i : ℕ) = j
    · have : i = j := Fin.ext hij
      subst this; simp
    · have h1 : ¬ ((σ i : ℕ) = σ j) := by
        intro h; apply hij; have := σ.injective (Fin.ext h); rw [this]
      rw [if_neg hij, if_neg h1, hG i j]
      by_cases he : G (σ i) (σ j) = true
      · have ho := hor i j (by rw [hG]; exact he)
        simp only [he, ite_true, ho]
      · simp [he]
  rw [h, det_submatrix_equiv_self]

lemma d_congr (G G' : ℕ → ℕ → Bool) (x : R) (n : ℕ) (h : ∀ i j, i < n → j < n → G i j = G' i j) :
    d G x n = d G' x n := by
  unfold d
  congr 1
  ext i j
  simp only [M, h i j i.isLt j.isLt]

/-! ### The star trees -/

/-- The star tree with arms of `a`, `b`, `c` nodes off the centre (the third length is
the vertex count `a + b + c + 1`). -/
def star (a b : ℕ) : ℕ → ℕ → Bool := fun i j =>
  decide ((j = i + 1 ∧ j ≠ a + b + 1) ∨ (i = a ∧ j = a + b + 1) ∨
    (i = j + 1 ∧ i ≠ a + b + 1) ∨ (j = a ∧ i = a + b + 1))

lemma star_symm (a b : ℕ) (i j : ℕ) : star a b i j = star a b j i := by
  simp only [star]
  apply decide_eq_decide.mpr
  omega

lemma shift_star (a b : ℕ) : shift (star (a + 1) b) = star a b := by
  funext i j
  simp only [shift, star]
  apply decide_eq_decide.mpr
  omega

lemma shift_revG (n : ℕ) (G : ℕ → ℕ → Bool) : shift (revG (n + 1) G) = revG n G := by
  funext i j
  simp only [shift, revG]
  congr 1 <;> omega

/-- Leaf recurrence along the first arm. -/
theorem d_rec_a (a b c : ℕ) (x : R) :
    d (star (a + 2) b) x (a + 2 + b + c + 1)
      = (x + 1) * d (star (a + 1) b) x (a + 1 + b + c + 1) - x * d (star a b) x (a + b + c + 1) := by
  have e1 : a + 2 + b + c + 1 = (a + b + c + 1) + 2 := by omega
  have e2 : a + 1 + b + c + 1 = (a + b + c + 1) + 1 := by omega
  rw [e1, e2, det_leaf0 (star (a + 2) b) x (a + b + c + 1)]
  · rw [shift_star, shift_star]
  · simp [star]
  · simp [star]
  · intro j hj; simp [star]; omega
  · intro j hj; simp [star]; omega

/-- Leaf recurrence along the third arm (after reversing the labels). -/
theorem d_rec_c (a b c : ℕ) (x : R) :
    d (star a b) x (a + b + (c + 2) + 1)
      = (x + 1) * d (star a b) x (a + b + (c + 1) + 1) - x * d (star a b) x (a + b + c + 1) := by
  set N := a + b + c + 1 with hN
  have e1 : a + b + (c + 2) + 1 = N + 2 := by omega
  have e2 : a + b + (c + 1) + 1 = N + 1 := by omega
  rw [e1, e2, det_rev (star a b) (star_symm a b) x (N + 2),
    det_rev (star a b) (star_symm a b) x (N + 1), det_rev (star a b) (star_symm a b) x N]
  rw [det_leaf0 (revG (N + 2) (star a b)) x N]
  · rw [shift_revG, shift_revG]
  · simp [revG, star]; omega
  · simp [revG, star]; omega
  · intro j hj; simp [revG, star]; omega
  · intro j hj; simp [revG, star]; omega

/-- The swap of the second and third arms, as a map on labels. -/
def swapFun (a b c : ℕ) (i : ℕ) : ℕ :=
  if i ≤ a then i else if i ≤ a + c then i + b else i - c

lemma swapFun_lt (a b c i : ℕ) (hi : i < a + b + c + 1) : swapFun a b c i < a + b + c + 1 := by
  unfold swapFun; split_ifs <;> omega

lemma swapFun_inj (a b c i j : ℕ) (hi : i < a + b + c + 1) (hj : j < a + b + c + 1)
    (h : swapFun a b c i = swapFun a b c j) : i = j := by
  unfold swapFun at h; split_ifs at h <;> omega

/-- **Swapping the second and third arms** keeps the determinant. -/
theorem d_swap (a b c : ℕ) (x : R) :
    d (star a b) x (a + b + c + 1) = d (star a c) x (a + c + b + 1) := by
  have e : a + c + b + 1 = a + b + c + 1 := by omega
  rw [e]
  set n := a + b + c + 1 with hn
  let f : Fin n → Fin n := fun i => ⟨swapFun a b c i, swapFun_lt a b c i i.isLt⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact swapFun_inj a b c i j i.isLt j.isLt (congrArg Fin.val h)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  symm
  apply det_perm (star a b) (star a c) x n σ
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    show star a c i j = star a b (swapFun a b c i) (swapFun a b c j)
    simp only [star, swapFun]
    apply decide_eq_decide.mpr
    split_ifs <;> omega
  · intro i j h
    have hi := i.isLt
    have hj := j.isLt
    show (i : ℕ) < j ↔ swapFun a b c i < swapFun a b c j
    simp only [star, decide_eq_true_eq] at h
    simp only [swapFun]
    split_ifs <;> omega

/-! ### The closed form -/

/-- `[m] = 1 + x + ⋯ + x^(m-1)`. -/
def g (x : R) (m : ℕ) : R := ∑ i ∈ Finset.range m, x ^ i

lemma g_rec (x : R) (m : ℕ) : g x (m + 2) = (x + 1) * g x (m + 1) - x * g x m := by
  simp only [g, Finset.sum_range_succ]
  ring

/-- The closed form, with `P = b+1`, `Q = c+1`, `R = a+1`. -/
def Dc (x : R) (a b c : ℕ) : R :=
  (x - 2) * g x (b + 1) * g x (c + 1) * g x (a + 1) + g x (b + 1) * g x (c + 1)
    + g x (c + 1) * g x (a + 1) + g x (b + 1) * g x (a + 1)

lemma Dc_rec_a (x : R) (a b c : ℕ) :
    Dc x (a + 2) b c = (x + 1) * Dc x (a + 1) b c - x * Dc x a b c := by
  simp only [Dc]
  linear_combination ((x - 2) * g x (b + 1) * g x (c + 1) + g x (c + 1) + g x (b + 1)) * g_rec x (a + 1)

lemma Dc_rec_c (x : R) (a b c : ℕ) :
    Dc x a b (c + 2) = (x + 1) * Dc x a b (c + 1) - x * Dc x a b c := by
  simp only [Dc]
  linear_combination ((x - 2) * g x (b + 1) * g x (a + 1) + g x (b + 1) + g x (a + 1)) * g_rec x (c + 1)

lemma Dc_swap (x : R) (a b c : ℕ) : Dc x a b c = Dc x a c b := by
  simp only [Dc]; ring

/-! ### The eight base cases -/

lemma base (x : R) (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    d (star a b) x (a + b + c + 1) = Dc x a b c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    simp [d, Dc, g, M, star, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] <;> ring

/-- **The star-tree determinant**, for all arm lengths, over any commutative ring. -/
theorem det_star (x : R) (a b c : ℕ) : d (star a b) x (a + b + c + 1) = Dc x a b c := by
  suffices H : ∀ s a b c, a + b + c = s → d (star a b) x (a + b + c + 1) = Dc x a b c from
    H _ a b c rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b c hs
    by_cases ha : 2 ≤ a
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
      rw [d_rec_a, ih (a + 1 + b + c) (by omega) (a + 1) b c rfl,
        ih (a + b + c) (by omega) a b c rfl, Dc_rec_a]
    by_cases hc : 2 ≤ c
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
      rw [d_rec_c, ih (a + b + (c + 1)) (by omega) a b (c + 1) rfl,
        ih (a + b + c) (by omega) a b c rfl, Dc_rec_c]
    by_cases hb : 2 ≤ b
    · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
      rw [d_swap, d_rec_c, ← d_swap a (b + 1) c, ← d_swap a b c,
        ih (a + (b + 1) + c) (by omega) a (b + 1) c rfl,
        ih (a + b + c) (by omega) a b c rfl, Dc_swap x a (b + 2), Dc_rec_c,
        Dc_swap x a c (b + 1), Dc_swap x a c b]
    exact base x a b c (by omega) (by omega) (by omega)

end StarLadders.TreeDet
