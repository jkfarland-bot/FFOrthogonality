# FFOrthogonality

Lean 4 / Mathlib (v4.35.0) formalization of the exact identities behind the function-field orthogonality
theorem (Theorem B) for the companion C_F of a quartic residue character χ_P, where P runs over the monic
irreducible polynomials of odd degree d over a finite field F.

## Setting

- `F` is a finite field, `χ : MulChar F ℂ`, and `ψ₀` is a primitive additive character of `F`.
- `P` is monic irreducible of degree `d`, and `F_P = F[X]/(P) = AdjoinRoot P`, with root `θ` and
  `D = P'(θ)`.
- The residue character is `χ_P(n) = χ(N n)`, and `ε(t) = χ(t)^d`.
- `L_{k,j}(P)` (`level`) is the sum, over monic `n` of degree `k` with `deg(n^2 mod P) = j`, of
  `χ_P(n) ε(lc(n^2 mod P))`.
- `a_l` (`charSum`) is the sum of `χ_P` over monic polynomials of degree `l`.
- `C_F` (`CF`) is the companion.

## Results (`Challenge.lean`)

| statement | Lean |
|---|---|
| Euler: Tr(θ^r/D) = [r = d-1]; top coefficient of g mod P = Tr(g(θ)/D) | `trace_root_pow_div_derivative`, `coeff_top_modByMonic_eq_trace` |
| C_F = Σ_{k,j} L_{k,j} | `CF_eq_sum_levels` |
| (L5) L_{k,j} = [j = 2k] a_k for 2k < d | `level_low` |
| (L5) L_{k,0} = 0 for 1 ≤ k < d, d odd | `level_zero` |
| (L6) root scaling of χ_P, L_{k,j}, a_l | `chiP_scalePoly`, `level_scale`, `charSum_scale`, `sumIrr_scale` |
| selection rule: Σ_P L_{k,j} ā_l = 0 unless 4 ∣ 3k-j-l; Σ_P L_{k,j} a_l = 0 unless 4 ∣ 3k-j+l | `selection_conj`, `selection` |
| Lemma FF1: W(b;P) = χ(N D) Wgeo(b(θ) D), and τ(χ_P) = χ(N D) g | `weilSum_eq`, `gaussSum_eq`, `weilK_eq_geo` |
| additive step: Σ_{n monic, deg k} ψ_P(n m) = q^k ψ₀(m_{d-1-k}) [deg m ≤ d-1-k] | `sum_monic_psi` |
| functional equation τ(φ⁻¹) a_k(φ) = q^k g(φ⁻¹) a_{d-1-k}(φ⁻¹), for χ_P and for any φ with φ on F^× nontrivial | `functional_equation`, `functional_equation_K` |
| (L4), exact part: τ(χ⁻¹_P) a_{d-1}(χ_P) = q^{d-1} g(χ^{-d}) | `tau_mul_charSum_top` |
| τ(ω) τ(ω⁻¹) = ω(-1) q^d | `tauK_mul_tauK_inv` |
| (L1) Mellin form: (q^d-1) L_{k,j} = (q-1) Σ_{φ on F^× = ε} a_k(χ_P φ²) a_j(φ⁻¹) | `level_mellin` |
| (L2) duality: q^{2d} L_{k,j} = q^{k+j} g(ε^{-3}) g(ε) Σ_{m1,m2} χ̄_P(m2) W_ε(m1/m2²) | `level_duality` |
| the family formula of 15.1 (L2 written through FF1) | `level_family` |

(L2) assumes that ε and ε³ are nontrivial on F^×. This holds when χ has order 4 and d is odd.

## Not formalized

The l-adic input is cited, not formalized. That is (L3), the Riemann-hypothesis part of (L4), the purity
statements, the Descent Lemma, and the Betti-number bounds. None of it is in Mathlib.

## Verification

- `lake build` builds everything with no `sorry`.
- The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
- The fully elaborated types and definition bodies are byte-identical in `Challenge` and in the
  development. `comparator.json` is set up as in MeanPowerResidue; the `lake comparator` run is pending.

## AI assistance

The Lean code was written by Claude (Anthropic) under the author's direction. All proofs are
machine-checked.

## Author

Joseph S. Farland (ORCID [0009-0007-6809-804X](https://orcid.org/0009-0007-6809-804X)). Apache-2.0.
