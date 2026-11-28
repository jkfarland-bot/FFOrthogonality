module

public import Mathlib

@[expose] public section

/-!
# Basic definitions

`F` is a finite field, `χ : MulChar F ℂ`, and `P : F[X]` is a polynomial (monic irreducible in
the applications). The residue character is `χ_P(n) = χ(N_{K/F}(n mod P))` with
`K = AdjoinRoot P`, and `ε(c) = χ(c)^d` with `d = deg P`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The monic polynomial `X^k + ∑_{i<k} c_i X^i`. -/
noncomputable def monicOf (k : ℕ) (c : Fin k → F) : F[X] :=
  X ^ k + ∑ i : Fin k, C (c i) * X ^ (i : ℕ)

/-- The residue character `χ_P(n) = χ(N(n mod P))`. -/
noncomputable def chiP (χ : MulChar F ℂ) (P : F[X]) (n : F[X]) : ℂ :=
  χ (Algebra.norm F (AdjoinRoot.mk P n))

/-- The level sum `L_{k,j}(P)`: the sum over monic `n` of degree `k` with `deg (n^2 mod P) = j` of
`χ_P(n) ε(lc(n^2 mod P))`, where `ε(c) = χ(c)^(deg P)`. -/
noncomputable def level (χ : MulChar F ℂ) (P : F[X]) (k j : ℕ) : ℂ :=
  ∑ c : Fin k → F,
    if (monicOf k c ^ 2 %ₘ P) ≠ 0 ∧ (monicOf k c ^ 2 %ₘ P).natDegree = j then
      chiP χ P (monicOf k c) * χ ((monicOf k c ^ 2 %ₘ P).leadingCoeff) ^ P.natDegree
    else 0

/-- The character sum `a_l(χ_P)` over monic polynomials of degree `l`. -/
noncomputable def charSum (χ : MulChar F ℂ) (P : F[X]) (l : ℕ) : ℂ :=
  ∑ c : Fin l → F, chiP χ P (monicOf l c)

/-- The companion `C_F = ∑_{monic n, deg n < d} χ_P(n) ε(lc(n^2 mod P))`. -/
noncomputable def CF (χ : MulChar F ℂ) (P : F[X]) : ℂ :=
  ∑ k ∈ Finset.range P.natDegree, ∑ c : Fin k → F,
    chiP χ P (monicOf k c) * χ ((monicOf k c ^ 2 %ₘ P).leadingCoeff) ^ P.natDegree

/-- The Bernoulli coordinate `β_F = L(1, χ_P) = ∑_{l < d} a_l(χ_P)`. -/
noncomputable def betaF (χ : MulChar F ℂ) (P : F[X]) : ℂ :=
  ∑ l ∈ Finset.range P.natDegree, charSum χ P l

theorem monicOf_monic (k : ℕ) (c : Fin k → F) : (monicOf k c).Monic := by
  unfold monicOf
  exact Polynomial.monic_X_pow_add (degree_sum_fin_lt c)

theorem natDegree_monicOf (k : ℕ) (c : Fin k → F) : (monicOf k c).natDegree = k := by
  unfold monicOf
  rw [natDegree_add_eq_left_of_degree_lt]
  · simp
  · rw [degree_X_pow]; exact degree_sum_fin_lt c

theorem coeff_monicOf (k : ℕ) (c : Fin k → F) (i : Fin k) : (monicOf k c).coeff i = c i := by
  unfold monicOf
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]
  · simp

/-- Every monic polynomial of degree `k` is `monicOf k c` for its lower coefficients. -/
theorem eq_monicOf {n : F[X]} (hn : n.Monic) {k : ℕ} (hk : n.natDegree = k) :
    n = monicOf k (fun i => n.coeff i) := by
  ext m
  unfold monicOf
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rcases lt_trichotomy m k with h | h | h
  · rw [if_neg (by omega), zero_add, Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun h' => hb (Fin.ext h'.symm)), mul_zero]
    · simp
  · subst h
    rw [if_pos rfl, Finset.sum_eq_zero (fun i _ => by rw [if_neg (by omega), mul_zero])]
    rw [← hk, hn.coeff_natDegree]; simp
  · rw [if_neg (by omega), Finset.sum_eq_zero (fun i _ => by rw [if_neg (by omega), mul_zero])]
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

end FFOrthogonality
