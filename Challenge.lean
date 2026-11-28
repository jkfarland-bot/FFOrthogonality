module

public import Mathlib

@[expose] public section

/-!
# FFOrthogonality: statements

Statement surface for the comparator. It restates, with their exact library definitions, the objects the
results are about, and states each result with `sorry`. `Solution.lean` proves every statement with the
same name and type, using the development in `FFOrthogonality/`.
-/

-- from FFOrthogonality/Basic.lean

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

end FFOrthogonality


-- from FFOrthogonality/Euler.lean

open Polynomial AdjoinRoot Module

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F]

section

variable (P : F[X]) [hirr : Fact (Irreducible P)]

/-- **Euler's identities.** `Tr(θ^r / P'(θ)) = [r = d - 1]` for `r < d`. -/
theorem trace_root_pow_div_derivative (hP : P.Monic) {r : ℕ} (hr : r < P.natDegree) :
    Algebra.trace F (AdjoinRoot P) (root P ^ r / aeval (root P) (derivative P)) =
      if r = P.natDegree - 1 then 1 else 0 := by
  sorry

/-- **Coefficient extraction.** The coefficient of `X^(d-1)` in `g mod P` is
`Tr(g(θ) / P'(θ))`. -/
theorem coeff_top_modByMonic_eq_trace (hP : P.Monic) (g : F[X]) :
    (g %ₘ P).coeff (P.natDegree - 1) =
      Algebra.trace F (AdjoinRoot P) (mk P g / aeval (root P) (derivative P)) := by
  sorry

end

end FFOrthogonality


-- from FFOrthogonality/LowLevels.lean

open Polynomial

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- (L5): for `2k < deg P`, `L_{k,j}(P) = [j = 2k] a_k(χ_P)`. -/
theorem level_low (χ : MulChar F ℂ) {P : F[X]} (hP : P.Monic) {k : ℕ}
    (hk : 2 * k < P.natDegree) (j : ℕ) :
    level χ P k j = if j = 2 * k then charSum χ P k else 0 := by
  sorry

end FFOrthogonality


-- from FFOrthogonality/Decomposition.lean

open Polynomial

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem CF_eq_sum_levels (χ : MulChar F ℂ) {P : F[X]} (hP : P.Monic) (hd : 0 < P.natDegree) :
    CF χ P = ∑ k ∈ Finset.range P.natDegree, ∑ j ∈ Finset.range P.natDegree, level χ P k j := by
  sorry

end FFOrthogonality


-- from FFOrthogonality/Scaling.lean

open Polynomial

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `scalePoly a k p = a^k * p(a⁻¹ X)`. -/
noncomputable def scalePoly (a : F) (k : ℕ) (p : F[X]) : F[X] :=
  C (a ^ k) * p.comp (C a⁻¹ * X)

section Adjoin

variable {P : F[X]} (hP : P.Monic) {a : F} (ha : a ≠ 0)

include hP ha in
/-- `χ_{P_a}(n_a) = χ(a)^(k d) χ_P(n)` where `n_a = a^k n(X/a)`. -/
theorem chiP_scalePoly (χ : MulChar F ℂ) (k : ℕ) (n : F[X]) :
    chiP χ (scalePoly a P.natDegree P) (scalePoly a k n) = χ a ^ (k * P.natDegree) * chiP χ P n := by
  sorry

include hP ha in
/-- (L6) for levels: `L_{k,j}(P_a) = χ(a)^(3kd) χ(a⁻¹)^(jd) L_{k,j}(P)`. -/
theorem level_scale (χ : MulChar F ℂ) (hd : 0 < P.natDegree) (k j : ℕ) :
    level χ (scalePoly a P.natDegree P) k j =
      χ a ^ (3 * k * P.natDegree) * χ a⁻¹ ^ (j * P.natDegree) * level χ P k j := by
  sorry

include hP ha in
/-- (L6) for character sums: `a_l(P_a) = χ(a)^(ld) a_l(P)`. -/
theorem charSum_scale (χ : MulChar F ℂ) (l : ℕ) :
    charSum χ (scalePoly a P.natDegree P) l = χ a ^ (l * P.natDegree) * charSum χ P l := by
  sorry

end Adjoin

end FFOrthogonality


-- from FFOrthogonality/Selection.lean

open Polynomial ComplexConjugate

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- The sum of `f` over monic irreducible polynomials of degree `d`. -/
noncomputable def sumIrr (d : ℕ) (f : F[X] → ℂ) : ℂ :=
  ∑ c : Fin d → F, if Irreducible (monicOf d c) then f (monicOf d c) else 0

/-- Root scaling permutes the monic irreducibles of degree `d`. -/
theorem sumIrr_scale {a : F} (ha : a ≠ 0) (d : ℕ) (f : F[X] → ℂ) :
    sumIrr d f = sumIrr d (fun P => f (scalePoly a d P)) := by
  sorry

section OrderFour

variable {ζ : ℂ}

end OrderFour

/-- **Selection rule** (conjugated pairing). If `χ` takes a value `ζ` with `ζ^2 = -1` (so `χ` has
order 4) and `d` is odd, then `Σ_P L_{k,j}(P) conj(a_l(P)) = 0` unless `4 ∣ k + j + l`
(equivalently `4 ∣ 3k - j - l`). -/
theorem selection_conj (χ : MulChar F ℂ) {d : ℕ} (hd : Odd d) {a : F} (hζ : χ a ^ 2 = -1)
    (k j l : ℕ) (hkjl : ¬ 4 ∣ k + j + l) :
    sumIrr d (fun P => level χ P k j * conj (charSum χ P l)) = 0 := by
  sorry

/-- **Selection rule** (unconjugated pairing): `Σ_P L_{k,j}(P) a_l(P) = 0` unless
`4 ∣ 3k + 3j + l` (equivalently `4 ∣ 3k - j + l`). -/
theorem selection (χ : MulChar F ℂ) {d : ℕ} (hd : Odd d) {a : F} (hζ : χ a ^ 2 = -1)
    (k j l : ℕ) (hkjl : ¬ 4 ∣ 3 * k + 3 * j + l) :
    sumIrr d (fun P => level χ P k j * charSum χ P l) = 0 := by
  sorry

end FFOrthogonality


-- from FFOrthogonality/LevelZero.lean

open Polynomial

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- (L5b): for odd `d`, monic irreducible `P` and `1 ≤ k < d`, `L_{k,0}(P) = 0`. -/
theorem level_zero (χ : MulChar F ℂ) {P : F[X]} (hP : P.Monic) (hirr : Irreducible P)
    (hd : Odd P.natDegree) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < P.natDegree) :
    level χ P k 0 = 0 := by
  sorry

end FFOrthogonality


-- from FFOrthogonality/Gauss.lean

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

/-- **Lemma FF1.** `W(b; P) = χ(N D) Wgeo(b(θ) D)` with `D = P'(θ)`. -/
theorem weilSum_eq (hP : P.Monic) (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (b : F[X]) :
    weilSum χ ψ₀ P b =
      χ (Algebra.norm F (aeval (root P) (derivative P))) *
        weilGeo χ ψ₀ P (mk P b * aeval (root P) (derivative P)) := by
  sorry

/-- The Gauss sum case `b = 0`: `τ(χ_P) = χ(N D) g`. -/
theorem gaussSum_eq (hP : P.Monic) (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) :
    weilSum χ ψ₀ P 0 =
      χ (Algebra.norm F (aeval (root P) (derivative P))) *
        ∑ y : AdjoinRoot P, χ (Algebra.norm F y) * ψ₀ (Algebra.trace F (AdjoinRoot P) y) := by
  sorry

end

end FFOrthogonality


-- from FFOrthogonality/FunctionalEquation.lean

open Polynomial AdjoinRoot

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The top-coefficient functional `T(g) = (g mod P)_{d-1}`. -/
noncomputable def topLin (P : F[X]) : F[X] →ₗ[F] F :=
  (lcoeff F (P.natDegree - 1)).comp (modByMonicHom P)

/-- **The additive step.** For `m` reduced mod `P` and `ψ₀` primitive,
`Σ_{n monic of degree k} ψ₀(T(n m)) = [m = 0 ∨ deg m + k ≤ d-1] q^k ψ₀(m_{d-1-k})`. -/
theorem sum_monic_psi {P : F[X]} (hP : P.Monic) {ψ₀ : AddChar F ℂ} (hψ : ψ₀.IsPrimitive)
    {m : F[X]} (hm : m.natDegree < P.natDegree) {k : ℕ} (hk : k < P.natDegree) :
    ∑ c : Fin k → F, ψ₀ (topLin P (monicOf k c * m)) =
      if m = 0 ∨ m.natDegree + k ≤ P.natDegree - 1 then
        (Fintype.card F : ℂ) ^ k * ψ₀ (m.coeff (P.natDegree - 1 - k))
      else 0 := by
  sorry

/-- The Gauss sum `τ(χ_P) = Σ_{deg y < d} χ_P(y) ψ_P(y)`. -/
noncomputable def tauP (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (P : F[X]) : ℂ :=
  ∑ c : Fin P.natDegree → F, chiP χ P (vecPoly c) * ψ₀ (topLin P (vecPoly c))

/-- The Gauss sum over `F` of the character `t ↦ χ(t)^d`. -/
noncomputable def gaussF (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (d : ℕ) : ℂ :=
  ∑ t : F, χ t ^ d * ψ₀ t

section FE

variable (P : F[X]) [hirr : Fact (Irreducible P)]

/-- **The functional equation.** For `k + l + 1 = d`, a primitive `ψ₀`, and `s ∈ F^×` with
`χ(s)^d ≠ 1`: `τ(χ⁻¹_P) a_k(χ_P) = q^k g(χ⁻ᵈ) a_l(χ⁻¹_P)`. -/
theorem functional_equation (hP : P.Monic) (χ : MulChar F ℂ) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) {s : F} (hs0 : s ≠ 0) (hs : χ s ^ P.natDegree ≠ 1) {k l : ℕ}
    (hkl : k + l + 1 = P.natDegree) :
    tauP χ⁻¹ ψ₀ P * charSum χ P k =
      (Fintype.card F : ℂ) ^ k * gaussF χ⁻¹ ψ₀ P.natDegree * charSum χ⁻¹ P l := by
  sorry

/-- **(L4), exact part.** `τ(χ⁻¹_P) a_{d-1}(χ_P) = q^(d-1) g(χ⁻ᵈ)`. -/
theorem tau_mul_charSum_top (hP : P.Monic) (χ : MulChar F ℂ) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) {s : F} (hs0 : s ≠ 0) (hs : χ s ^ P.natDegree ≠ 1) :
    tauP χ⁻¹ ψ₀ P * charSum χ P (P.natDegree - 1) =
      (Fintype.card F : ℂ) ^ (P.natDegree - 1) * gaussF χ⁻¹ ψ₀ P.natDegree := by
  sorry

end FE

end FFOrthogonality


-- from FFOrthogonality/GeneralFE.lean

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

/-- **Functional equation** for an arbitrary `φ` with `φ|_{F^×}` nontrivial. -/
theorem functional_equation_K (hP : P.Monic) (φ : MulChar K ℂ) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) {s : F} (hs0 : s ≠ 0) (hs : φ (algebraMap F K s) ≠ 1) {k l : ℕ}
    (hkl : k + l + 1 = P.natDegree) :
    tauK P φ⁻¹ ψ₀ * charSumK P φ k =
      (Fintype.card F : ℂ) ^ k * gaussK P φ⁻¹ ψ₀ * charSumK P φ⁻¹ l := by
  sorry

end General

end FFOrthogonality


-- from FFOrthogonality/Mellin.lean

open Polynomial AdjoinRoot

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section Mellin

variable (P : F[X]) [hirr : Fact (Irreducible P)]

local notation "K" => AdjoinRoot P

noncomputable instance instFintypeMulCharK : Fintype (MulChar K ℂ) := Fintype.ofFinite _

/-- The residue character `χ_P = χ ∘ N` as a character of `F_P`. -/
noncomputable def normChar (χ : MulChar F ℂ) : MulChar K ℂ where
  toFun y := χ (Algebra.norm F y)
  map_one' := by simp
  map_mul' x y := by simp
  map_nonunit' y hy := by
    have hy0 : y = 0 := by
      by_contra h; exact hy (isUnit_iff_ne_zero.mpr h)
    subst hy0
    have : Module.Finite F K := (AdjoinRoot.powerBasis hirr.out.ne_zero).finite
    rw [Algebra.norm_zero, MulChar.map_zero]

/-- The restriction condition `φ|_{F^×} = ε`. -/
def RestrictsTo (χ : MulChar F ℂ) (φ : MulChar K ℂ) : Prop :=
  ∀ t : F, φ (algebraMap F K t) = χ t ^ P.natDegree

open Classical in
/-- **(L1) Mellin form.** For `k, j < d`:
`(q^d - 1) L_{k,j}(P) = (q - 1) Σ_{φ|_{F^×} = ε} a_k(χ_P φ^2) a_j(φ⁻¹)`. -/
theorem level_mellin (hP : P.Monic) (χ : MulChar F ℂ) {k j : ℕ} (hk : k < P.natDegree)
    (hj : j < P.natDegree) :
    ((Fintype.card F : ℂ) ^ P.natDegree - 1) * level χ P k j =
      ((Fintype.card F : ℂ) - 1) * ∑ φ ∈ Finset.univ.filter (RestrictsTo P χ),
        charSumK P (normChar P χ * φ ^ 2) k * charSumK P φ⁻¹ j := by
  sorry

end Mellin

end FFOrthogonality


-- from FFOrthogonality/Duality.lean

open Polynomial AdjoinRoot

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section Duality

variable (P : F[X]) [hirr : Fact (Irreducible P)]

local notation "K" => AdjoinRoot P

/-- The residue additive character on `F_P`: `ψ_P(x) = ψ₀(Tr(x/D))`. -/
noncomputable def psiK (ψ₀ : AddChar F ℂ) (x : K) : ℂ :=
  ψ₀ (Algebra.trace F K (x / aeval (root P) (derivative P)))

/-- `τ(ω) τ(ω⁻¹) = ω(-1) q^d` for `ω ≠ 1`. -/
theorem tauK_mul_tauK_inv (hP : P.Monic) (ω : MulChar K ℂ) (hω : ω ≠ 1) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) :
    tauK P ω ψ₀ * tauK P ω⁻¹ ψ₀ = ω (-1) * (Fintype.card F : ℂ) ^ P.natDegree := by
  sorry

/-- `W(b; P) = Σ_z χ_P(z) ψ_P(b z^2 + z)` on `F_P`. -/
noncomputable def weilK (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (b : K) : ℂ :=
  ∑ z : K, normChar P χ z * psiK P ψ₀ (b * z ^ 2 + z)

/-- `W_ε(b; P) = Σ_{t ∈ F} ε̄(t) W(t b; P)`, with `ε̄(t) = χ⁻¹(t)^d`. -/
noncomputable def weilEps (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (b : K) : ℂ :=
  ∑ t : F, χ⁻¹ t ^ P.natDegree * weilK P χ ψ₀ (algebraMap F K t * b)

open Classical in
/-- **(L2) Duality.** Let `ψ₀` be primitive, and let `s ∈ F^×` with `ε(s) ≠ 1` and `ε(s)^3 ≠ 1`,
where `ε(s) = χ(s)^d`. For `k + k2 + 1 = d` and `j + k1 + 1 = d`,

`q^(2d) L_{k,j}(P) = q^(k+j) g(ε^(-3)) g(ε) Σ_{deg m1 = k1, deg m2 = k2} χ̄_P(m2) W_ε(m1/m2^2; P)`. -/
theorem level_duality (hP : P.Monic) (χ : MulChar F ℂ) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) {s : F} (hs0 : s ≠ 0) (hs1 : χ s ^ P.natDegree ≠ 1)
    (hs3 : (χ s ^ P.natDegree) ^ 3 ≠ 1) {k j k1 k2 : ℕ} (hk : k + k2 + 1 = P.natDegree)
    (hj : j + k1 + 1 = P.natDegree) :
    (Fintype.card F : ℂ) ^ (2 * P.natDegree) * level χ P k j =
      (Fintype.card F : ℂ) ^ (k + j) *
        (gaussF χ⁻¹ ψ₀ (3 * P.natDegree) * gaussF χ ψ₀ P.natDegree) *
        ∑ c1 : Fin k1 → F, ∑ c2 : Fin k2 → F,
          (normChar P χ)⁻¹ (mk P (monicOf k2 c2)) *
            weilEps P χ ψ₀ (mk P (monicOf k1 c1) * ((mk P (monicOf k2 c2))⁻¹) ^ 2) := by
  sorry

/-- Lemma FF1 on `F_P`: `W(b; P) = χ_P(D) Wgeo(b D)`. -/
theorem weilK_eq_geo (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (b : K) :
    weilK P χ ψ₀ b = normChar P χ (aeval (root P) (derivative P)) *
      weilGeo χ ψ₀ P (b * aeval (root P) (derivative P)) := by
  sorry

open Classical in
/-- **The family formula of 15.1**: (L2) with each `W` written through Lemma FF1, so that
`q^(2d) L_{k,j} = q^(k+j) g(ε^(-3)) g(ε) χ_P(D) Σ_{m1,m2} χ̄_P(m2) Σ_t ε̄(t) Wgeo(t D m1/m2^2)`. -/
theorem level_family (hP : P.Monic) (χ : MulChar F ℂ) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) {s : F} (hs0 : s ≠ 0) (hs1 : χ s ^ P.natDegree ≠ 1)
    (hs3 : (χ s ^ P.natDegree) ^ 3 ≠ 1) {k j k1 k2 : ℕ} (hk : k + k2 + 1 = P.natDegree)
    (hj : j + k1 + 1 = P.natDegree) :
    (Fintype.card F : ℂ) ^ (2 * P.natDegree) * level χ P k j =
      (Fintype.card F : ℂ) ^ (k + j) *
        (gaussF χ⁻¹ ψ₀ (3 * P.natDegree) * gaussF χ ψ₀ P.natDegree) *
        normChar P χ (aeval (root P) (derivative P)) *
        ∑ c1 : Fin k1 → F, ∑ c2 : Fin k2 → F,
          (normChar P χ)⁻¹ (mk P (monicOf k2 c2)) * ∑ t : F, χ⁻¹ t ^ P.natDegree *
            weilGeo χ ψ₀ P (algebraMap F K t * aeval (root P) (derivative P) *
              (mk P (monicOf k1 c1) * ((mk P (monicOf k2 c2))⁻¹) ^ 2)) := by
  sorry

end Duality

end FFOrthogonality
