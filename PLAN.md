# FFOrthogonality: Lean formalization plan (27 Nov 2026)

J.S.: "We want to do the Lean proof as much as possible before beginning the paper."

Toolchain: Lean v4.35.0, Mathlib v4.35.0 (as in MeanPowerResidue).

## Scope

The function-field Theorem B (`RESULTS_ff_uniform.md`, Sections 4, 9, 11, 13 and 15) rests on two kinds of input:

1. **Exact finite identities.** These are formalized here, with no `sorry` and no hypotheses.
2. **l-adic cohomology.** This means lisse sheaves, purity, Weil II, nearby cycles, Laumon's local Fourier transform, Katz's Betti bounds and the Riemann hypothesis for curves. None of it is in Mathlib, so it is not formalized. The paper cites it.

## Setting

- `F` is a finite field, `χ : MulChar F ℂ`, and `P : F[X]` is monic irreducible of degree `d`.
- `K = AdjoinRoot P`, with `θ = root P`.
- The residue character is `χ_P(n) = χ(N_{K/F}(n(θ)))`.
- `ε(c) = χ(c)^d`.
- Monic polynomials of degree `k` are parametrized by their lower coefficients `c : Fin k → F`.

## Definitions

- `monicOf k c`;
- `chiP χ P n`;
- `level χ P k j` (the level sum L_{k,j});
- `charSum χ P l` (a_l);
- `CF χ P` and `betaF χ P`.

## Targets

| # | statement | note ref | status |
|---|---|---|---|
| T1 | Euler: Tr(θ^r/P'(θ)) = [r = d-1] for r < d | 6.3, 9.1, 15 | done (`Euler.lean`) |
| T2 | C_F = sum of the levels | §2 | done (`Decomposition.lean`) |
| T3 | (L5) low levels: L_{k,j} = [j = 2k] a_k for 2k < d | §2 (L5) | done (`LowLevels.lean`) |
| T4 | (L6) root scaling: L_{k,j}(P_λ) = χ(λ)^{3dk} χ(λ^{-1})^{dj} L_{k,j}(P), and a_l(P_λ) = χ(λ)^{dl} a_l(P) | §2 (L6) | done (`Scaling.lean`) |
| T5 | selection rule: sum_P L_{k,j} conj(a_l) = 0 unless 4 ∣ 3k - j - l, and sum_P L_{k,j} a_l = 0 unless 4 ∣ 3k - j + l (χ of order 4, d odd) | §2, §4 | done (`Selection.lean`) |
| T6 | the top coordinate of x in the power basis is Tr(x/P'(θ)) | 15.1 | done (`Euler.lean`) |
| T7 | Lemma FF1: W(b;P) = χ(N D) Wgeo(b(θ) D) | 15.1 | done (`Gauss.lean`) |
| T8 | (L5b) L_{k,0} = 0 for k ≥ 1, d odd | §2 (L5) | done (`LevelZero.lean`) |
| T9 | functional equation for a_k (and for any φ with φ on F^× nontrivial), (L1) Mellin form, (L2) duality, exact (L4) | §2 (L1), (L2), (L4) | done (`FunctionalEquation`, `GeneralFE`, `Mellin`, `Duality`) |
| T10 | the family formula of 15.1 (from T7 and T9) | 15.1 | done (`Duality.level_family`) |

## Release format

The same format as MeanPowerResidue:
- `Challenge.lean` and `Solution.lean`;
- `comparator.json` with no definition holes;
- `formalization.yaml`;
- `README.md`;
- `numerics/`.

## Status (27 Nov 2026)

- Every target T1 to T10 builds with no `sorry`. The axioms are propext, Classical.choice and Quot.sound.
- `Challenge.lean` holds 22 statements with the library definitions. `Solution.lean` imports the development.
- The fully elaborated types (`pp.all`) of the 22 theorems and 24 definitions are byte-identical in the two
  environments. `lake comparator` has not been run yet; that needs the PC setup used for MeanPowerResidue.

## Not formalized (cited in the paper)

The l-adic input:
- (L3) and the RH part of (L4);
- the purity and lisse statements of 9.1;
- the Descent Lemma (Section 13);
- the Katz Betti bound and Weil II in Lemma 15.1.
