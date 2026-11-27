# Coxeter polynomials and spectral-radius limits of three-arm star trees

A Lean 4 / Mathlib formalization of classical facts about the Coxeter elements of the star
trees `T(p,q,r)`: three arms of `p`, `q`, `r` nodes, each **counted with the centre**, so
`E_m = T(2,3,m−3)` and `D_n = T(2,2,n−2)`.

Notation: `[m] = 1 + X + ⋯ + X^(m−1)`, `F_{p,q} = X^(p+q−2) − [p−1]·[q−1]`, `F^*` the reversal
of `F`, and `ρ` the real root of `x³ = x + 1` (the plastic number).

## Principal result and research interest

The principal result combines an exact Coxeter-polynomial formula for **all** `p, q, r ≥ 2`
with a spectral limit for **each fixed** pair `(p,q) ≠ (2,2)`. The Coxeter spectral radii
eventually lie between `1` and the uniquely determined root `L(p,q)`, increase strictly with
the third arm, and converge to `L(p,q)`. The formal statement bounds the modulus of every
complex root of the characteristic polynomial of the displayed product of simple reflections.
It therefore identifies the largest real eigenvalue with the spectral radius.

These are classical results in the study of Coxeter transformations and spectral limits of
trees. The all-parameter formula and its limiting behavior are the main subjects of
[Evripidou's paper](https://arxiv.org/abs/1401.3128v2), and are relevant to researchers studying
Coxeter groups, spectral graph theory, and the Salem- and Pisot-number limits arising from
Coxeter transformations. This package formalizes the three-arm `i = 0` family and its
one-arm limit, rather than all results about Salem trees in that paper. The general
`(p,q)` family extends the previously formalized `E_m = T(2,3,m−3)` sequence; the root
characterization, growth-equation identity, and least-limit statement are supporting parts
of this same result. Their overlap with the triangle-group-growth entry is recorded below.
No mathematical novelty or priority for the formalization is claimed.

## Compared statements (namespace `StarLadders`)

| # | Lean name | Statement | Source |
|---|-----------|-----------|--------|
| 1 | `star_coxeter_poly` | For all `p, q, r ≥ 2`: `(X − 1)·charpoly(c) = X^(r+1)·F_{p,q} − F^*_{p,q}`, where `c = s_0 ⋯ s_{n−1}` is the Coxeter element of `T(p,q,r)` (geometric representation, `s_i = 1 − e_i e_iᵀ A`) | Evripidou 2015, Thm 2.2(a) (p. 215, case `i = 0`); Gross–Hironaka–McMullen 2009, Prop. 4.2, with base tree `(A_{p+q−1}, p)` |
| 2 | `star_limit_exists_unique` | For `(p,q) ≠ (2,2)`: `F_{p,q}` has exactly one real root `L(p,q) > 1`, and `L(p,q) < 2` | Evripidou 2015, Thm 2.3(1) (pp. 215–216; the limit as the root of `F`); restates PALOMAR-2026-10-17-000013 (uniqueness, `τ < 2`) |
| 3 | `star_ladder_limit` | For each fixed `(p,q) ≠ (2,2)`: for `r ≥ r₀` the largest real eigenvalue `λ_r` of `c` lies in `(1, L)`, bounds the modulus of every complex eigenvalue, increases strictly in `r`, and tends to `L(p,q)`; thus these are the Coxeter spectral radii | Evripidou 2015, Thm 2.3(1) (pp. 215–216, for `(p,q) ≠ (2,2)`); monotonicity: Evripidou 2015, Lemma 3.3 (p. 219); spectral identification: McMullen 2002, Prop. 5.3 and Cor. 5.4 (pp. 168–169), proved here for the displayed matrices |
| 4 | `star_limit_growth_equation` | For `τ > 0`: `F_{p,q}(τ) = 0` iff `(τ⁻¹ + ⋯ + τ^(−(p−1)))·(τ⁻¹ + ⋯ + τ^(−(q−1))) = 1` | Steinberg's formula for the triangle group `(p,q,∞)` (Floyd 1992, p. 479; Kellerhals 2013, (5-5)–(5-6)); the growth-rate equation is kernel-held in PALOMAR-2026-10-17-000013, and (4) proves only the equivalence of the two equations; Kellerhals–Liechti 2023 for finite `r` (compact `(p,q,r)`) |
| 5 | `star_limit_plastic_min` | `ρ ≤ L(p,q)`, with equality exactly at `(p,q) = (2,3), (3,2)` | Triangle-group form, via (4): Kellerhals 2013, §5.2, Proposition (p. 1022) and Remark (p. 1023) (minimum = plastic number, attained only at `(2,3,∞)`); Floyd 1992, Theorem (p. 476) and p. 482 (value and minimality). Ladder form: McMullen 2002, Thms 7.4, 7.6. Restates PALOMAR-2026-10-17-000013 |

All five are classical. The hypotheses are inline, and the compared surface uses only
Mathlib vocabulary. Statements (2), (4), and (5) characterize and compare the limits in (3);
they are not presented as separate new mathematical discoveries.

**Scope.** The spectral-radius assertion in (3) concerns the explicit node ordering below.
The Pisot property of `L(p,q)` is cited, not formalized (Evripidou 2015, Thm 2.3(1), for
`(p,q) ≠ (2,2)`; Floyd 1992, Theorem, p. 476). No Salem-number claim is made for the finite
members. The threshold `r₀` in (3) is existential: small trees may be of finite or affine
type. Convergence is asserted separately for each fixed `(p,q)`; there is no uniform
convergence assertion over the arm parameters.

## Related registered entries

- **PALOMAR-2026-09-01-000005**, registered version 2 of
  [`stalex444/mahler-minimizer-compositum`](https://github.com/stalex444/mahler-minimizer-compositum/tree/84b364a5f98daefc1be387ae0aeb3d39866eca79).
  At `(p,q) = (2,3)` with `m = r + 3`, in the same node
  labelling: (1) is its statement (18) for `m ≥ 5` ((18) covers `m ≥ 4`). Together, its
  statements (20) and (21) imply (3) here: (20) gives convergence and strict increase with
  the stronger explicit threshold `m ≥ 10`, i.e. `r ≥ 7`, and lower bound `117/100`, while
  (21) supplies spectral dominance.
  This package extends the formula and spectral limit to arbitrary fixed `(p,q)`.
  The earlier **unregistered** proposal at
  [`1a85306b04fb78a47ea5526c840105b46eec7a32`](https://github.com/stalex444/mahler-minimizer-compositum/tree/1a85306b04fb78a47ea5526c840105b46eec7a32)
  included the `D_n = T(2,2,n−2)` formula and a unit-circle corollary. The revised candidate
  version 3 at
  [`ab5420bce3edf3182a5216c22a81d40731edd8b9`](https://github.com/stalex444/mahler-minimizer-compositum/tree/ab5420bce3edf3182a5216c22a81d40731edd8b9)
  instead selects 25 statements, adding cyclotomic classification and Salem minimal-polynomial
  results; the mirror/`D_n` material is auxiliary. Neither candidate is identified here as a
  registered version. These special cases are disclosed overlap. The inherited `CoxElt`
  module is that entry's Coxeter-element module, byte-identical apart from the file name
  in the baseline version (SHA-256 in `BUILD.txt`).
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
`(r−1, r+p−1)`. The selected statements use this ordering. The classical invariance under
arbitrary relabelling and changes of Coxeter-element order is not a selected result.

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
- `SpectrumAux` and `CoxeterSpectrum`: the spectral step uses Howlett's pencil
  `z·U + Uᵀ`. For `w² = z`, diagonal conjugation using integer heights along the ordered
  edges transforms this pencil into `w·((w + w⁻¹)I − Adj)`, where `Adj = 2I − A` is real
  symmetric. Hermitian spectral theory makes `w + w⁻¹` real. Consequently a characteristic
  root outside the unit circle is positive real. This is a direct proof of the spectral
  identification used here, following the mathematics of
  [McMullen 2002, Prop. 5.3 and Cor. 5.4](https://www.numdam.org/item/PMIHES_2002__95__151_0.pdf).
- `StarTreeSpectral`: supplies the heights for the displayed star-tree ordering.
  `Solution` combines that spectral statement with the largest-real-root theorem. A complex root of modulus at
  most one is dominated by `λ_r > 1`; an outside root is positive real and is dominated by
  maximality. This supplies the additional complex-root bound in statement (3).

## Production and review

The original five-statement development and its prior source checks were produced with
Anthropic Claude in Claude Code under the author's direction. This spectral revision uses
ChatGPT (GPT-6 Astra Pro) for the spectral strengthening, source/provenance corrections,
and an additional automated review. These are AI-assisted development and checking, not an
external mathematical peer review. `formalization.yaml` records the separate roles and the
limits of the checks.

## Build

Pinned: Lean `4.35.0-rc2` and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` (see
`lean-toolchain` and `lake-manifest.json`). From a clean clone, run `lake exe cache get`, then
`lake build`.
`BUILD.txt` records fresh compilation of all nine project modules, the five axiom audits,
the statement-signature check, and source hashes for this strengthened surface.
The pinned full [Palomar mechanical preflight](https://github.com/stalex444/stalex444-star-tree-coxeter-ladders/actions/workflows/palomar-preflight.yml)
runs on each push to `main`; its report is the authoritative comparator and independent-kernel
check for the exact public commit. Submit only a commit whose full report has `status: pass`.

## License

MIT (see `LICENSE`).
