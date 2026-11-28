module

public import FFOrthogonality.FunctionalEquation

@[expose] public section

/-!
# The functional equation for an arbitrary character of `F_P^×`

For `φ : MulChar F_P ℂ` put `a_k(φ) = Σ_{n monic, deg n = k} φ(n)`,
`τ(φ) = Σ_{y ∈ F_P} φ(y) ψ₀(Tr(y/D))`, and `g(φ) = Σ_{t ∈ F} φ(t) ψ₀(t)`.
If `φ|_{F^×}` is nontrivial and `ψ₀` is primitive, then for `k + l + 1 = d`,
`τ(φ⁻¹) a_k(φ) = q^k g(φ⁻¹) a_l(φ⁻¹)`.
-/

open Polynomial AdjoinRoot

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section General

variable (P : F[X]) [hirr : Fact (Irreducible P)]

local notation "K" => AdjoinRoot P

/-- `a_k(φ)`. -/
noncomputable def charSumK (φ : MulChar K ℂ) (k : ℕ) : ℂ :=
  ∑ c : Fin k → F, φ (mk P (monicOf k c))

/-- `τ(φ) = Σ_y φ(y) ψ_P(y)`. -/
noncomputable def tauK (φ : MulChar K ℂ) (ψ₀ : AddChar F ℂ) : ℂ :=
  ∑ y : K, φ y * ψ₀ (Algebra.trace F K (y / aeval (root P) (derivative P)))

/-- `g(φ|_F) = Σ_{t ∈ F} φ(t) ψ₀(t)`. -/
noncomputable def gaussK (φ : MulChar K ℂ) (ψ₀ : AddChar F ℂ) : ℂ :=
  ∑ t : F, φ (algebraMap F K t) * ψ₀ t

theorem phi_C_mul (φ : MulChar K ℂ) (t : F) (g : F[X]) :
    φ (mk P (C t * g)) = φ (algebraMap F K t) * φ (mk P g) := by
  rw [map_mul, mk_C, ← AdjoinRoot.algebraMap_eq, map_mul]

theorem sum_phi_vecPoly_eq_zero (φ : MulChar K ℂ) {s : F} (hs0 : s ≠ 0)
    (hs : φ (algebraMap F K s) ≠ 1) (n : ℕ) : ∑ c : Fin n → F, φ (mk P (vecPoly c)) = 0 := by
  refine eq_zero_of_eq_mul' ?_ hs
  rw [Finset.mul_sum]
  let e : (Fin n → F) ≃ (Fin n → F) :=
    { toFun := fun c => s • c, invFun := fun c => s⁻¹ • c,
      left_inv := fun c => by simp [smul_smul, inv_mul_cancel₀ hs0],
      right_inv := fun c => by simp [smul_smul, mul_inv_cancel₀ hs0] }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  show φ (mk P (vecPoly (s • c))) = _
  rw [vecPoly_smul, phi_C_mul]

theorem phi_ne_one {φ : MulChar K ℂ} {s : F} (hs0 : s ≠ 0) (hs : φ (algebraMap F K s) ≠ 1) :
    φ ≠ 1 := by
  rintro rfl
  exact hs (MulChar.one_apply (isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr hs0)))

theorem phi_inv_apply_ne_one {φ : MulChar K ℂ} {s : F} (hs0 : s ≠ 0)
    (hs : φ (algebraMap F K s) ≠ 1) : φ⁻¹ (algebraMap F K s) ≠ 1 := by
  have hu : algebraMap F K s ≠ 0 := (_root_.map_ne_zero _).mpr hs0
  rw [MulChar.inv_apply']
  intro h
  apply hs
  have := congrArg (φ (algebraMap F K s) * ·) h
  simp only [mul_one] at this
  rw [← this, ← map_mul, mul_inv_cancel₀ hu, MulChar.map_one]

/-- Gauss inversion for an arbitrary nontrivial `φ`. -/
theorem gauss_inversion_K (hP : P.Monic) (φ : MulChar K ℂ) (hφ : φ ≠ 1) (ψ₀ : AddChar F ℂ)
    (x : K) :
    ∑ y : K, φ⁻¹ y * ψ₀ (Algebra.trace F K (x * y / aeval (root P) (derivative P))) =
      φ x * tauK P φ⁻¹ ψ₀ := by
  unfold tauK
  by_cases hx : x = 0
  · subst hx
    rw [MulChar.map_zero, zero_mul]
    simp only [zero_mul, zero_div, map_zero, AddChar.map_zero_eq_one, mul_one]
    exact MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hφ)
  · rw [Finset.mul_sum]
    refine Fintype.sum_bijective (x * ·) (mulLeft_bijective₀ x hx) _ _ fun y => ?_
    have h1 : φ x * φ⁻¹ x = 1 := by
      rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hx, MulChar.map_one]
    rw [map_mul φ⁻¹, ← mul_assoc, ← mul_assoc, h1, one_mul]

/-- **Functional equation** for an arbitrary `φ` with `φ|_{F^×}` nontrivial. -/
theorem functional_equation_K (hP : P.Monic) (φ : MulChar K ℂ) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) {s : F} (hs0 : s ≠ 0) (hs : φ (algebraMap F K s) ≠ 1) {k l : ℕ}
    (hkl : k + l + 1 = P.natDegree) :
    tauK P φ⁻¹ ψ₀ * charSumK P φ k =
      (Fintype.card F : ℂ) ^ k * gaussK P φ⁻¹ ψ₀ * charSumK P φ⁻¹ l := by
  have hk : k < P.natDegree := by omega
  have hd : 0 < P.natDegree := by omega
  have hs' := phi_inv_apply_ne_one P hs0 hs
  -- Step B: Gauss inversion and the additive step
  have hB : tauK P φ⁻¹ ψ₀ * charSumK P φ k =
      ∑ c : Fin P.natDegree → F, φ⁻¹ (mk P (vecPoly c)) *
        (if vecPoly c = 0 ∨ (vecPoly c).natDegree + k ≤ P.natDegree - 1 then
          (Fintype.card F : ℂ) ^ k * ψ₀ ((vecPoly c).coeff (P.natDegree - 1 - k)) else 0) := by
    unfold charSumK
    rw [Finset.mul_sum]
    simp_rw [mul_comm (tauK P φ⁻¹ ψ₀), ← gauss_inversion_K P hP φ (phi_ne_one P hs0 hs) ψ₀]
    simp_rw [sum_adjoinRoot_eq P hP, ← (mk P).map_mul, ← coeff_top_modByMonic_eq_trace P hP,
      ← topLin_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
    rw [sum_monic_psi hP hψ (natDegree_vecPoly_lt hd c) hk]
  -- Step D: the degree `≤ l` sum
  have hD : ∑ c : Fin (l + 1) → F, φ⁻¹ (mk P (vecPoly c)) * ψ₀ ((vecPoly c).coeff l) =
      gaussK P φ⁻¹ ψ₀ * charSumK P φ⁻¹ l := by
    rw [← (Fin.snocEquiv (fun _ => F)).sum_comp, Fintype.sum_prod_type]
    unfold gaussK
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hco : ∀ c' : Fin l → F, (C t * X ^ l + vecPoly c').coeff l = t := by
      intro c'
      rw [coeff_add, coeff_C_mul_X_pow, if_pos rfl,
        coeff_eq_zero_of_degree_lt (degree_vecPoly_lt c'), add_zero]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, vecPoly_snoc, hco]
    by_cases ht : t = 0
    · subst ht
      simp only [C_0, zero_mul, zero_add, map_zero, MulChar.map_zero, AddChar.map_zero_eq_one,
        mul_one]
      exact sum_phi_vecPoly_eq_zero P φ⁻¹ hs0 hs' l
    · unfold charSumK
      rw [Finset.mul_sum, ← Finset.sum_mul]
      let e : (Fin l → F) ≃ (Fin l → F) :=
        { toFun := fun c => t • c, invFun := fun c => t⁻¹ • c,
          left_inv := fun c => by simp [smul_smul, inv_mul_cancel₀ ht],
          right_inv := fun c => by simp [smul_smul, mul_inv_cancel₀ ht] }
      rw [← e.sum_comp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      show φ⁻¹ (mk P (C t * X ^ l + vecPoly (t • c))) * ψ₀ t = _
      have : C t * X ^ l + vecPoly (t • c) = C t * monicOf l c := by
        rw [vecPoly_smul, monicOf, mul_add]; rfl
      rw [this, phi_C_mul]
      ring
  rw [hB, mul_assoc, ← hD, Finset.mul_sum]
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hl : P.natDegree - 1 - k = l := by omega
  rw [hl]
  have e1 : (∑ c ∈ Finset.univ.filter (fun c : Fin P.natDegree → F =>
        vecPoly c = 0 ∨ (vecPoly c).natDegree + k ≤ P.natDegree - 1),
        φ⁻¹ (mk P (vecPoly c)) * ((Fintype.card F : ℂ) ^ k * ψ₀ ((vecPoly c).coeff l))) =
      ∑ g ∈ (polysLT P.natDegree).filter
        (fun g : F[X] => g = 0 ∨ g.natDegree + k ≤ P.natDegree - 1),
        φ⁻¹ (mk P g) * ((Fintype.card F : ℂ) ^ k * ψ₀ (g.coeff l)) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact sum_vecPoly (fun g => if g = 0 ∨ g.natDegree + k ≤ P.natDegree - 1 then
      φ⁻¹ (mk P g) * ((Fintype.card F : ℂ) ^ k * ψ₀ (g.coeff l)) else 0)
  rw [e1, sum_vecPoly (fun g => (Fintype.card F : ℂ) ^ k * (φ⁻¹ (mk P g) * ψ₀ (g.coeff l)))]
  refine Finset.sum_congr ?_ fun g _ => by ring
  ext g
  rw [Finset.mem_filter, mem_polysLT, mem_polysLT]
  by_cases hg : g = 0
  · subst hg; simp
  · rw [degree_eq_natDegree hg]
    norm_cast
    constructor
    · rintro ⟨-, h | h⟩
      · exact absurd h hg
      · omega
    · intro h; exact ⟨by omega, Or.inr (by omega)⟩

end General

end FFOrthogonality
