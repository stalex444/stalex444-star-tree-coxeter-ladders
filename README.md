# Coxeter polynomials of the star trees T(p,q,r) and their limits

A Lean 4 / Mathlib formalization of classical facts about the Coxeter elements of the star
trees `T(p,q,r)`: three arms of `p`, `q`, `r` nodes, each **counted with the centre**, so
`E_m = T(2,3,m−3)` and `D_n = T(2,2,n−2)`.

Notation: `[m] = 1 + X + ⋯ + X^(m−1)`, `F_{p,q} = X^(p+q−2) − [p−1]·[q−1]`, `F^*` the reversal
of `F`, and `ρ` the real root of `x³ = x + 1` (the plastic number).

## Compared statements (namespace `StarLadders`)

| # | Lean name | Statement | Source |
|---|-----------|-----------|--------|
| 1 | `star_coxeter_poly` | For all `p, q, r ≥ 2`: `(X − 1)·charpoly(c) = X^(r+1)·F_{p,q} − F^*_{p,q}`, where `c = s_0 ⋯ s_{n−1}` is the Coxeter element of `T(p,q,r)` (geometric representation, `s_i = 1 − e_i e_iᵀ A`) | Evripidou 2015, Thm 2.2(a) (p. 215, case `i = 0`); Gross–Hironaka–McMullen 2009, Prop. 4.2, with base tree `(A_{p+q−1}, p)` |
| 2 | `star_limit_exists_unique` | For `(p,q) ≠ (2,2)`: `F_{p,q}` has exactly one real root `L(p,q) > 1`, and `L(p,q) < 2` | Evripidou 2015, Thm 2.3(1) (pp. 215–216; the limit as the root of `F`); restates PALOMAR-2026-10-17-000013 (uniqueness, `τ < 2`) |
| 3 | `star_ladder_limit` | For `(p,q) ≠ (2,2)`: for `r ≥ r₀` the largest real eigenvalue `λ_r` of `c` lies in `(1, L)`, increases strictly in `r`, and tends to `L(p,q)` | Evripidou 2015, Thm 2.3(1) (pp. 215–216, for `(p,q) ≠ (2,2)`); monotonicity: Evripidou 2015, Lemma 3.3 (p. 219) |
| 4 | `star_limit_growth_equation` | For `τ > 0`: `F_{p,q}(τ) = 0` iff `(τ⁻¹ + ⋯ + τ^(−(p−1)))·(τ⁻¹ + ⋯ + τ^(−(q−1))) = 1` | Steinberg's formula for the triangle group `(p,q,∞)` (Floyd 1992, p. 479; Kellerhals 2013, (5-5)–(5-6)); the growth-rate equation is kernel-held in PALOMAR-2026-10-17-000013, and (4) proves only the equivalence of the two equations; Kellerhals–Liechti 2023 for finite `r` (compact `(p,q,r)`) |
| 5 | `star_limit_plastic_min` | `ρ ≤ L(p,q)`, with equality exactly at `(p,q) = (2,3), (3,2)` | Triangle-group form, via (4): Kellerhals 2013, §5.2, Proposition (p. 1022) and Remark (p. 1023) (minimum = plastic number, attained only at `(2,3,∞)`); Floyd 1992, Theorem (p. 476) and p. 482 (value and minimality). Ladder form: McMullen 2002, Thms 7.4, 7.6. Restates PALOMAR-2026-10-17-000013 |

All five are classical. Nothing here is claimed as new; the contribution is the kernel
certificate. The hypotheses are inline, and the compared surface uses only Mathlib vocabulary.

**Cited, not formalized.** That `λ_r` in (3) is the spectral radius, i.e. that every complex
eigenvalue has modulus at most `λ_r` (McMullen 2002, Prop. 5.3 and Cor. 5.4, pp. 168–169, with
§5, p. 168: for a tree the Coxeter elements form one conjugacy class, Humphreys 1990, §3.16).
Evripidou 2015, Thm 2.3(1) states the limit for the spectral radius. At `(p,q) = (2,3)` this
reading is already kernel-held, for `m ≥ 10`, by statement (21) `coxeter_E_spectrum` of
PALOMAR-2026-09-01-000005. That `L(p,q)` is a Pisot number (Evripidou 2015, Thm 2.3(1), for
`(p,q) ≠ (2,2)`; Floyd 1992, Theorem, p. 476). The threshold `r₀` in (3) is existential: for
small `r` the tree may be of finite or affine type.

## Related registered entries

- **PALOMAR-2026-09-01-000005** (`stalex444/mahler-minimizer-compositum`, version 2 at
  `84b364a`, version 3 at `1a85306`). At `(p,q) = (2,3)` with `m = r + 3`, in the same node
  labelling: (1) is its statement (18) for `m ≥ 5` ((18) covers `m ≥ 4`), and (3) is implied by
  its statement (20), which is stronger (explicit threshold `m ≥ 10`, i.e. `r ≥ 7`, and lower
  bound `117/100`). Its statement (21) holds the spectral-radius reading of (3) at `(2,3)`.
  Version 3 adds the `D_n` case: its statement (31) is (1) at `(p,q) = (2,2)`; its statement
  (32), the unit-circle corollary, has no counterpart here. These are special cases and are not
  re-claimed. The module `CoxElt` is that entry's Coxeter-element module, byte-identical apart
  from the file name (SHA-256 in `BUILD.txt`).
- **PALOMAR-2026-10-17-000013** (`stalex444/triangle-group-growth` @ `874b6a2`). This is the
  growth of the triangle groups `(p,q,∞)`; that entry kernel-holds the growth-rate equation of
  `(p,q,∞)`, and this package does not. Statement (4) proves only that `F_{p,q}(τ) = 0` and that
  equation are equivalent for `τ > 0`, so `L(p,q) = τ(p,q)`. Through (4), statements (2) and
  (5) restate that entry's uniqueness, its bound `τ < 2`, and its "`ρ ≤ τ`, equality exactly at
  `(2,3)`". They are re-proved and compared here so that this package is self-contained; the
  overlap is disclosed and they are not claimed as new. The objects differ: Coxeter elements of
  star trees here, growth series of triangle groups there.

## Node labelling

`T(p,q,r)` has `n = p + q + r − 2` nodes:

- `0, …, r−2`: the long arm (tip `0`);
- `r−1`: the centre;
- `r, …, r+p−2`: the arm of `p−1` nodes;
- `r+p−1, …, n−1`: the arm of `q−1` nodes.

The edges are the consecutive pairs `(a, a+1)` except `(r+p−2, r+p−1)`, together with
`(r−1, r+p−1)`. For a tree the Coxeter polynomial does not depend on the labelling or on the
order of the product (classical; not formalized).

## Proof outline

- `CoxElt`: Howlett's identity `U·c = U − A` by list induction, then
  `charpoly(c) = det(X·U + Uᵀ)`.
- `StarTreeDet`: for any commutative ring and all arm lengths,
  `det(x·U + Uᵀ) = (x−2)[p][q][r] + [p][q] + [q][r] + [p][r]`. The proof is by strong induction
  on the total arm length, using three moves:
  - the leaf recurrence at a leaf in position `0`;
  - label reversal, for the third arm;
  - an orientation-preserving swap of the second and third arms, for the second arm.

  These reduce to the eight trees with every arm of at most one node.
- `StarTreeCoxeter`: the bridge and the reversal `F^* = 1 − X²[p−1][q−1]`.
- `StarTreeLimit`: for `x > 0`, `F(x) = x^(p+q−2)·(1 − G(x))`, with
  `G(x) = (x⁻¹ + ⋯ + x^(−(p−1)))(x⁻¹ + ⋯ + x^(−(q−1)))`. `G` is strictly decreasing in `x` and
  strictly increasing in `p` and `q`. This gives (2), (4) and (5) without Pisot theory. For (3),
  `λ_r` is the `sSup` of the roots of `x^(r+1)F − F^*` in `[(1+L)/2, L]`, and the proof uses
  the monotone step and a power blow-up.

## Build

Pinned: Lean `4.35.0-rc2` and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` (see
`lean-toolchain` and `lake-manifest.json`). From a clean clone, run `lake exe cache get`, then
`lake build`.
`BUILD.txt` records the build tail, the axioms, the statement-identity check and the SHA-256
of every source.

## License

MIT (see `LICENSE`).
