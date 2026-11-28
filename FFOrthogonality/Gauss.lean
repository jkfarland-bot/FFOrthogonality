module

public import FFOrthogonality.Basic
public import FFOrthogonality.Euler

@[expose] public section

/-!
# Lemma FF1: the residue-character Weil sum is a twisted geometric Weil sum

Let `P` be monic irreducible of degree `d`, `θ` its root, `D = P'(θ)`, and `ψ₀` an additive
character of `F`. The residue additive character is `ψ_P(x) = ψ₀(x_{d-1})`, where `x_{d-1}` is the
top coefficient of `x mod P`. Put

* `W(b; P) = Σ_{deg y < d} χ_P(y) ψ_P(b y^2 + y)`;
* `Wgeo(c) = Σ_{y ∈ F_P} χ(N y) ψ₀(Tr(c y^2 + y))`.

Then `W(b; P) = χ(N D) Wgeo(b(θ) D)`. In particular `τ(χ_P) = χ(N D) g` (take `b = 0`).
-/

open Polynomial AdjoinRoot

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The polynomial `Σ_{i<d} c_i X^i`. -/
noncomputable def vecPoly {d : ℕ} (c : Fin d → F) : F[X] := ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

noncomputable instance instFintypeAdjoinRoot (P : F[X]) [hirr : Fact (Irreducible P)] :
    Fintype (AdjoinRoot P) := by
  haveI : Module.Finite F (AdjoinRoot P) := (AdjoinRoot.powerBasis hirr.out.ne_zero).finite
  haveI : Finite (AdjoinRoot P) := Module.finite_of_finite F
  exact Fintype.ofFinite _

/-- The residue additive character `ψ_P(g) = ψ₀((g mod P)_{d-1})`. -/
noncomputable def psiP (ψ₀ : AddChar F ℂ) (P g : F[X]) : ℂ :=
  ψ₀ ((g %ₘ P).coeff (P.natDegree - 1))

/-- The arithmetic Weil sum `W(b; P) = Σ_{deg y < d} χ_P(y) ψ_P(b y^2 + y)`. -/
noncomputable def weilSum (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (P b : F[X]) : ℂ :=
  ∑ c : Fin P.natDegree → F,
    chiP χ P (vecPoly c) * psiP ψ₀ P (b * vecPoly c ^ 2 + vecPoly c)

/-- The geometric Weil sum `Wgeo(x) = Σ_{y ∈ F_P} χ(N y) ψ₀(Tr(x y^2 + y))`. -/
noncomputable def weilGeo (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (P : F[X]) [Fact (Irreducible P)]
    (x : AdjoinRoot P) : ℂ :=
  ∑ y : AdjoinRoot P,
    χ (Algebra.norm F y) * ψ₀ (Algebra.trace F (AdjoinRoot P) (x * y ^ 2 + y))

section
variable (P : F[X]) [hirr : Fact (Irreducible P)]

/-- The power basis `1, θ, ..., θ^(d-1)`, indexed by `Fin d`. -/
noncomputable def rootBasis (hP : P.Monic) : Module.Basis (Fin P.natDegree) F (AdjoinRoot P) :=
  (powerBasis' hP).basis.reindex (finCongr rfl)

theorem mk_vecPoly (hP : P.Monic) (c : Fin P.natDegree → F) :
    mk P (vecPoly c) = (rootBasis P hP).equivFun.symm c := by
  rw [Module.Basis.equivFun_symm_apply, vecPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rootBasis, Module.Basis.reindex_apply, map_mul, map_pow, mk_C, mk_X, PowerBasis.coe_basis,
    Algebra.smul_def]
  rfl

theorem derivative_root_ne_zero : aeval (root P) (derivative P) ≠ 0 :=
  (PerfectField.separable_of_irreducible hirr.out).aeval_derivative_ne_zero (AdjoinRoot.aeval_eq P ▸ mk_self)

/-- **Lemma FF1.** `W(b; P) = χ(N D) Wgeo(b(θ) D)` with `D = P'(θ)`. -/
theorem weilSum_eq (hP : P.Monic) (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (b : F[X]) :
    weilSum χ ψ₀ P b =
      χ (Algebra.norm F (aeval (root P) (derivative P))) *
        weilGeo χ ψ₀ P (mk P b * aeval (root P) (derivative P)) := by
  set D := aeval (root P) (derivative P) with hDdef
  have hD : D ≠ 0 := derivative_root_ne_zero P
  unfold weilSum weilGeo psiP chiP
  simp_rw [coeff_top_modByMonic_eq_trace P hP]
  -- reindex the residues y by the elements of `F_P`
  let e : (Fin P.natDegree → F) ≃ AdjoinRoot P := (rootBasis P hP).equivFun.symm.toEquiv
  have he : ∀ c, mk P (vecPoly c) = e c := fun c => mk_vecPoly P hP c
  simp_rw [(mk P).map_add, (mk P).map_mul, (mk P).map_pow, he]
  rw [Equiv.sum_comp e (fun y => χ (Algebra.norm F y) *
    ψ₀ (Algebra.trace F (AdjoinRoot P) ((mk P b * y ^ 2 + y) / D)))]
  -- substitute y = D z
  rw [Finset.mul_sum]
  refine (Fintype.sum_bijective _ (mulLeft_bijective₀ D hD) _ _ fun z => ?_).symm
  have h : (mk P b * (D * z) ^ 2 + D * z) / D = mk P b * (D * z ^ 2) + z := by
    field_simp
  rw [map_mul (Algebra.norm F), map_mul χ, h]
  ring_nf

/-- The Gauss sum case `b = 0`: `τ(χ_P) = χ(N D) g`. -/
theorem gaussSum_eq (hP : P.Monic) (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) :
    weilSum χ ψ₀ P 0 =
      χ (Algebra.norm F (aeval (root P) (derivative P))) *
        ∑ y : AdjoinRoot P, χ (Algebra.norm F y) * ψ₀ (Algebra.trace F (AdjoinRoot P) y) := by
  rw [weilSum_eq P hP]
  unfold weilGeo
  simp

end

end FFOrthogonality
