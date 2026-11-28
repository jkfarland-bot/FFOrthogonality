module

public import FFOrthogonality.Gauss

@[expose] public section

/-!
# The functional equation for `a_k(χ_P)`

Notation: `d = deg P`, `l = d - 1 - k`, and `T(g) = (g mod P)_{d-1}` (so `ψ_P(g) = ψ₀(T g)`).

**Additive step.** For `m` reduced mod `P`,
`Σ_{n monic, deg n = k} ψ_P(n m) = q^k ψ₀(m_l)` if `deg m ≤ l`, and `0` otherwise.

**Functional equation.** If `ψ₀` is primitive and `χ^d` is nontrivial on `F^×`, then for `k < d`,
`τ(χ⁻¹_P) a_k(χ_P) = q^k g(χ⁻ᵈ) a_l(χ⁻¹_P)`, where `g(ρ) = Σ_{t ∈ F} ρ(t) ψ₀(t)`.
-/

open Polynomial AdjoinRoot

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The top-coefficient functional `T(g) = (g mod P)_{d-1}`. -/
noncomputable def topLin (P : F[X]) : F[X] →ₗ[F] F :=
  (lcoeff F (P.natDegree - 1)).comp (modByMonicHom P)

theorem topLin_apply (P g : F[X]) : topLin P g = (g %ₘ P).coeff (P.natDegree - 1) := rfl

theorem topLin_of_natDegree_le {P : F[X]} (hP : P.Monic) (hd : 0 < P.natDegree) {g : F[X]}
    (hg : g.natDegree ≤ P.natDegree - 1) : topLin P g = g.coeff (P.natDegree - 1) := by
  rw [topLin_apply, (modByMonic_eq_self_iff hP).mpr (degree_lt_degree (by omega))]

theorem monicOf_mul (k : ℕ) (c : Fin k → F) (m : F[X]) :
    monicOf k c * m = X ^ k * m + ∑ i : Fin k, c i • (X ^ (i : ℕ) * m) := by
  unfold monicOf
  rw [add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_C_mul, mul_assoc]

theorem addChar_sum {ι : Type*} (ψ : AddChar F ℂ) (s : Finset ι) (f : ι → F) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- The annihilator computation: for `m` reduced, `T(X^i m) = 0` for all `i < k` iff
`m = 0` or `deg m + k ≤ d - 1`. -/
theorem topLin_X_pow_mul_eq_zero_iff {P : F[X]} (hP : P.Monic) {m : F[X]}
    (hm : m.natDegree < P.natDegree) (k : ℕ) :
    (∀ i < k, topLin P (X ^ i * m) = 0) ↔ (m = 0 ∨ m.natDegree + k ≤ P.natDegree - 1) := by
  have hd : 0 < P.natDegree := by omega
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨hm0, hlt⟩ := hcon
    set i := P.natDegree - 1 - m.natDegree
    have hi : i < k := by omega
    have hdeg : (X ^ i * m).natDegree = P.natDegree - 1 := by
      rw [natDegree_X_pow_mul i hm0]; omega
    have := h i hi
    rw [topLin_of_natDegree_le hP hd hdeg.le, ← hdeg, coeff_natDegree, leadingCoeff_mul, leadingCoeff_X_pow, one_mul]
      at this
    exact hm0 (leadingCoeff_eq_zero.mp this)
  · rintro (rfl | hle) i hi
    · simp
    · by_cases hm0 : m = 0
      · simp [hm0]
      have hdeg : (X ^ i * m).natDegree < P.natDegree - 1 := by
        rw [natDegree_X_pow_mul i hm0]; omega
      rw [topLin_of_natDegree_le hP hd hdeg.le, coeff_eq_zero_of_natDegree_lt hdeg]

/-- **The additive step.** For `m` reduced mod `P` and `ψ₀` primitive,
`Σ_{n monic of degree k} ψ₀(T(n m)) = [m = 0 ∨ deg m + k ≤ d-1] q^k ψ₀(m_{d-1-k})`. -/
theorem sum_monic_psi {P : F[X]} (hP : P.Monic) {ψ₀ : AddChar F ℂ} (hψ : ψ₀.IsPrimitive)
    {m : F[X]} (hm : m.natDegree < P.natDegree) {k : ℕ} (hk : k < P.natDegree) :
    ∑ c : Fin k → F, ψ₀ (topLin P (monicOf k c * m)) =
      if m = 0 ∨ m.natDegree + k ≤ P.natDegree - 1 then
        (Fintype.card F : ℂ) ^ k * ψ₀ (m.coeff (P.natDegree - 1 - k))
      else 0 := by
  have hd : 0 < P.natDegree := by omega
  simp_rw [monicOf_mul, map_add, map_sum, map_smul, smul_eq_mul, AddChar.map_add_eq_mul,
    addChar_sum]
  rw [← Finset.mul_sum]
  have hprod : ∑ c : Fin k → F, ∏ i : Fin k, ψ₀ (c i * topLin P (X ^ (i : ℕ) * m)) =
      ∏ i : Fin k, ∑ x : F, ψ₀ (x * topLin P (X ^ (i : ℕ) * m)) :=
    (Fintype.prod_sum (fun (i : Fin k) (x : F) => ψ₀ (x * topLin P (X ^ (i : ℕ) * m)))).symm
  rw [hprod]
  simp_rw [AddChar.sum_mulShift _ hψ]
  simp_rw [apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_zero]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hiff : (∀ i : Fin k, topLin P (X ^ (i : ℕ) * m) = 0) ↔
      (m = 0 ∨ m.natDegree + k ≤ P.natDegree - 1) := by
    rw [← topLin_X_pow_mul_eq_zero_iff hP hm k]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩
  by_cases hc : m = 0 ∨ m.natDegree + k ≤ P.natDegree - 1
  · rw [if_pos (hiff.mpr hc), if_pos hc, mul_comm]
    congr 2
    rcases hc with rfl | hc
    · simp
    · have hdeg : (X ^ k * m).natDegree ≤ P.natDegree - 1 := by
        by_cases hm0 : m = 0
        · simp [hm0]
        · rw [natDegree_X_pow_mul k hm0]; omega
      rw [topLin_of_natDegree_le hP hd hdeg, coeff_X_pow_mul']
      rw [if_pos (by omega)]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, mul_zero]

/-! ### Polynomials of bounded degree -/

theorem coeff_vecPoly {n : ℕ} (c : Fin n → F) (i : Fin n) : (vecPoly c).coeff i = c i := by
  unfold vecPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]
  · simp

theorem vecPoly_injective (n : ℕ) : Function.Injective (vecPoly : (Fin n → F) → F[X]) := by
  intro c c' h
  funext i
  rw [← coeff_vecPoly c i, ← coeff_vecPoly c' i, h]

theorem degree_vecPoly_lt {n : ℕ} (c : Fin n → F) : (vecPoly c).degree < n := by
  unfold vecPoly; exact degree_sum_fin_lt c

theorem natDegree_vecPoly_lt {n : ℕ} (hn : 0 < n) (c : Fin n → F) : (vecPoly c).natDegree < n := by
  by_cases h : vecPoly c = 0
  · rw [h, natDegree_zero]; exact hn
  · exact (natDegree_lt_iff_degree_lt h).mpr (degree_vecPoly_lt c)

theorem eq_vecPoly_of_degree_lt {n : ℕ} {g : F[X]} (hg : g.degree < n) :
    g = vecPoly (fun i : Fin n => g.coeff i) := by
  ext m
  unfold vecPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hm : m < n
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]
    · simp
  · rw [Finset.sum_eq_zero (fun i _ => by rw [if_neg (by omega), mul_zero])]
    exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hg (by exact_mod_cast (not_lt.mp hm)))

/-- The finset of polynomials of degree `< n`. -/
noncomputable def polysLT (n : ℕ) : Finset F[X] := Finset.univ.image (vecPoly : (Fin n → F) → F[X])

theorem mem_polysLT {n : ℕ} {g : F[X]} : g ∈ polysLT n ↔ g.degree < n := by
  unfold polysLT
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, -, rfl⟩; exact degree_vecPoly_lt c
  · intro hg; exact ⟨_, Finset.mem_univ _, (eq_vecPoly_of_degree_lt hg).symm⟩

theorem sum_vecPoly {n : ℕ} (h : F[X] → ℂ) :
    ∑ c : Fin n → F, h (vecPoly c) = ∑ g ∈ polysLT n, h g := by
  unfold polysLT
  rw [Finset.sum_image (fun c _ c' _ hcc' => vecPoly_injective n hcc')]

theorem vecPoly_snoc {l : ℕ} (c' : Fin l → F) (t : F) :
    vecPoly (Fin.snoc c' t : Fin (l + 1) → F) = C t * X ^ l + vecPoly c' := by
  unfold vecPoly
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  ring

theorem vecPoly_smul {n : ℕ} (s : F) (c : Fin n → F) : vecPoly (s • c) = C s * vecPoly c := by
  unfold vecPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc]

/-- `χ_P(t g) = χ(t)^d χ_P(g)` for `t ∈ F`. -/
theorem chiP_C_mul (χ : MulChar F ℂ) {P : F[X]} (hP : P.Monic) (t : F) (g : F[X]) :
    chiP χ P (C t * g) = χ t ^ P.natDegree * chiP χ P g := by
  unfold chiP
  have : FiniteDimensional F (AdjoinRoot P) := (powerBasis' hP).finite
  rw [map_mul, mk_C, ← AdjoinRoot.algebraMap_eq, map_mul, Algebra.norm_algebraMap,
    (powerBasis' hP).finrank, map_mul, map_pow]
  rfl

theorem eq_zero_of_eq_mul' {S z : ℂ} (h : S = z * S) (hz : z ≠ 1) : S = 0 := by
  have : (z - 1) * S = 0 := by rw [sub_mul, ← h, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hz)

/-- The sum of `χ_P` over all polynomials of degree `< n` vanishes when `χ^d ≠ 1` on `F^×`. -/
theorem sum_chiP_vecPoly_eq_zero (χ : MulChar F ℂ) {P : F[X]} (hP : P.Monic) {s : F}
    (hs0 : s ≠ 0) (hs : χ s ^ P.natDegree ≠ 1) (n : ℕ) :
    ∑ c : Fin n → F, chiP χ P (vecPoly c) = 0 := by
  refine eq_zero_of_eq_mul' ?_ hs
  rw [Finset.mul_sum]
  let e : (Fin n → F) ≃ (Fin n → F) :=
    { toFun := fun c => s • c, invFun := fun c => s⁻¹ • c,
      left_inv := fun c => by simp [smul_smul, inv_mul_cancel₀ hs0],
      right_inv := fun c => by simp [smul_smul, mul_inv_cancel₀ hs0] }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  show chiP χ P (vecPoly (s • c)) = _
  rw [vecPoly_smul, chiP_C_mul χ hP]

/-! ### Gauss inversion and the functional equation -/

/-- The Gauss sum `τ(χ_P) = Σ_{deg y < d} χ_P(y) ψ_P(y)`. -/
noncomputable def tauP (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (P : F[X]) : ℂ :=
  ∑ c : Fin P.natDegree → F, chiP χ P (vecPoly c) * ψ₀ (topLin P (vecPoly c))

/-- The Gauss sum over `F` of the character `t ↦ χ(t)^d`. -/
noncomputable def gaussF (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (d : ℕ) : ℂ :=
  ∑ t : F, χ t ^ d * ψ₀ t

theorem chi_inv_pow_ne_one (χ : MulChar F ℂ) {s : F} (hs0 : s ≠ 0) {d : ℕ}
    (hs : χ s ^ d ≠ 1) : χ⁻¹ s ^ d ≠ 1 := by
  have h1 : χ s * χ⁻¹ s = 1 := by
    rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hs0, MulChar.map_one]
  intro h
  apply hs
  calc χ s ^ d = χ s ^ d * (χ⁻¹ s) ^ d := by rw [h, mul_one]
    _ = 1 := by rw [← mul_pow, h1, one_pow]

section FE

variable (P : F[X]) [hirr : Fact (Irreducible P)]

theorem sum_adjoinRoot_eq (hP : P.Monic) (f : AdjoinRoot P → ℂ) :
    ∑ y : AdjoinRoot P, f y = ∑ c : Fin P.natDegree → F, f (mk P (vecPoly c)) := by
  rw [← ((rootBasis P hP).equivFun.symm.toEquiv).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mk_vecPoly P hP]; rfl

/-- **Gauss inversion** in `F_P`. -/
theorem gauss_inversion (hP : P.Monic) (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) {s : F}
    (hs0 : s ≠ 0) (hs : χ s ^ P.natDegree ≠ 1) (x : AdjoinRoot P) :
    ∑ y : AdjoinRoot P, χ⁻¹ (Algebra.norm F y) *
        ψ₀ (Algebra.trace F (AdjoinRoot P) (x * y / aeval (root P) (derivative P))) =
      χ (Algebra.norm F x) * ∑ y : AdjoinRoot P, χ⁻¹ (Algebra.norm F y) *
        ψ₀ (Algebra.trace F (AdjoinRoot P) (y / aeval (root P) (derivative P))) := by
  have : FiniteDimensional F (AdjoinRoot P) := (powerBasis' hP).finite
  by_cases hx : x = 0
  · subst hx
    rw [Algebra.norm_zero, MulChar.map_zero, zero_mul]
    simp only [zero_mul, zero_div, map_zero, AddChar.map_zero_eq_one, mul_one]
    rw [sum_adjoinRoot_eq P hP]
    exact sum_chiP_vecPoly_eq_zero χ⁻¹ hP hs0 (chi_inv_pow_ne_one χ hs0 hs) _
  · rw [Finset.mul_sum]
    refine Fintype.sum_bijective (x * ·) (mulLeft_bijective₀ x hx) _ _ fun y => ?_
    have hN : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
    have h1 : χ (Algebra.norm F x) * χ⁻¹ (Algebra.norm F x) = 1 := by
      rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hN, MulChar.map_one]
    rw [map_mul (Algebra.norm F), map_mul χ⁻¹, ← mul_assoc, ← mul_assoc, h1, one_mul]

/-- Gauss inversion for residues: `Σ_y χ⁻¹_P(y) ψ_P(n y) = χ_P(n) τ(χ⁻¹_P)`. -/
theorem gauss_inversion_vecPoly (hP : P.Monic) (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) {s : F}
    (hs0 : s ≠ 0) (hs : χ s ^ P.natDegree ≠ 1) (n : F[X]) :
    ∑ c : Fin P.natDegree → F, chiP χ⁻¹ P (vecPoly c) * ψ₀ (topLin P (n * vecPoly c)) =
      chiP χ P n * tauP χ⁻¹ ψ₀ P := by
  unfold tauP chiP
  simp_rw [topLin_apply, coeff_top_modByMonic_eq_trace P hP, (mk P).map_mul]
  have h := gauss_inversion P hP χ ψ₀ hs0 hs (mk P n)
  rw [sum_adjoinRoot_eq P hP, sum_adjoinRoot_eq P hP] at h
  exact h

/-- Step B: `τ(χ⁻¹_P) a_k(χ_P) = Σ_y χ⁻¹_P(y) Σ_n ψ_P(n y)`, evaluated by the additive step. -/
theorem tau_mul_charSum (hP : P.Monic) (χ : MulChar F ℂ) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) {s : F} (hs0 : s ≠ 0) (hs : χ s ^ P.natDegree ≠ 1) {k : ℕ}
    (hk : k < P.natDegree) :
    tauP χ⁻¹ ψ₀ P * charSum χ P k =
      ∑ c : Fin P.natDegree → F, chiP χ⁻¹ P (vecPoly c) *
        (if vecPoly c = 0 ∨ (vecPoly c).natDegree + k ≤ P.natDegree - 1 then
          (Fintype.card F : ℂ) ^ k * ψ₀ ((vecPoly c).coeff (P.natDegree - 1 - k)) else 0) := by
  have hd : 0 < P.natDegree := by omega
  unfold charSum
  rw [Finset.mul_sum]
  simp_rw [mul_comm (tauP χ⁻¹ ψ₀ P), ← gauss_inversion_vecPoly P hP χ ψ₀ hs0 hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, sum_monic_psi hP hψ (natDegree_vecPoly_lt hd c) hk]

/-- Step D: the sum over residues of degree `≤ l` is `g · a_l`. -/
theorem sum_low_eq (hP : P.Monic) (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) {s : F} (hs0 : s ≠ 0)
    (hs : χ s ^ P.natDegree ≠ 1) (l : ℕ) :
    ∑ c : Fin (l + 1) → F, chiP χ P (vecPoly c) * ψ₀ ((vecPoly c).coeff l) =
      gaussF χ ψ₀ P.natDegree * charSum χ P l := by
  have hd : 0 < P.natDegree := by
    by_contra h
    rw [show P.natDegree = 0 by omega, pow_zero] at hs; exact hs rfl
  rw [← (Fin.snocEquiv (fun _ => F)).sum_comp, Fintype.sum_prod_type]
  unfold gaussF
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hco : ∀ c' : Fin l → F, (C t * X ^ l + vecPoly c').coeff l = t := by
    intro c'
    rw [coeff_add, coeff_C_mul_X_pow, if_pos rfl,
      coeff_eq_zero_of_degree_lt (degree_vecPoly_lt c'), add_zero]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, vecPoly_snoc, hco]
  by_cases ht : t = 0
  · subst ht
    rw [MulChar.map_zero, zero_pow hd.ne', zero_mul, zero_mul]
    simp only [C_0, zero_mul, zero_add, AddChar.map_zero_eq_one, mul_one]
    exact sum_chiP_vecPoly_eq_zero χ hP hs0 hs l
  · unfold charSum
    rw [Finset.mul_sum, ← Finset.sum_mul]
    let e : (Fin l → F) ≃ (Fin l → F) :=
      { toFun := fun c => t • c, invFun := fun c => t⁻¹ • c,
        left_inv := fun c => by simp [smul_smul, inv_mul_cancel₀ ht],
        right_inv := fun c => by simp [smul_smul, mul_inv_cancel₀ ht] }
    rw [← e.sum_comp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    show chiP χ P (C t * X ^ l + vecPoly (t • c)) * ψ₀ t = _
    have : C t * X ^ l + vecPoly (t • c) = C t * monicOf l c := by
      rw [vecPoly_smul, monicOf, mul_add]; rfl
    rw [this, chiP_C_mul χ hP]
    ring

/-- **The functional equation.** For `k + l + 1 = d`, a primitive `ψ₀`, and `s ∈ F^×` with
`χ(s)^d ≠ 1`: `τ(χ⁻¹_P) a_k(χ_P) = q^k g(χ⁻ᵈ) a_l(χ⁻¹_P)`. -/
theorem functional_equation (hP : P.Monic) (χ : MulChar F ℂ) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) {s : F} (hs0 : s ≠ 0) (hs : χ s ^ P.natDegree ≠ 1) {k l : ℕ}
    (hkl : k + l + 1 = P.natDegree) :
    tauP χ⁻¹ ψ₀ P * charSum χ P k =
      (Fintype.card F : ℂ) ^ k * gaussF χ⁻¹ ψ₀ P.natDegree * charSum χ⁻¹ P l := by
  have hk : k < P.natDegree := by omega
  have hd : 0 < P.natDegree := by omega
  rw [tau_mul_charSum P hP χ hψ hs0 hs hk, mul_assoc,
    ← sum_low_eq P hP χ⁻¹ ψ₀ hs0 (chi_inv_pow_ne_one χ hs0 hs) l, Finset.mul_sum]
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hl : P.natDegree - 1 - k = l := by omega
  rw [hl]
  have e1 : (∑ c ∈ Finset.univ.filter (fun c : Fin P.natDegree → F =>
        vecPoly c = 0 ∨ (vecPoly c).natDegree + k ≤ P.natDegree - 1),
        chiP χ⁻¹ P (vecPoly c) * ((Fintype.card F : ℂ) ^ k * ψ₀ ((vecPoly c).coeff l))) =
      ∑ g ∈ (polysLT P.natDegree).filter
        (fun g : F[X] => g = 0 ∨ g.natDegree + k ≤ P.natDegree - 1),
        chiP χ⁻¹ P g * ((Fintype.card F : ℂ) ^ k * ψ₀ (g.coeff l)) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact sum_vecPoly (fun g => if g = 0 ∨ g.natDegree + k ≤ P.natDegree - 1 then
      chiP χ⁻¹ P g * ((Fintype.card F : ℂ) ^ k * ψ₀ (g.coeff l)) else 0)
  rw [e1, sum_vecPoly (fun g => (Fintype.card F : ℂ) ^ k * (chiP χ⁻¹ P g * ψ₀ (g.coeff l)))]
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

theorem charSum_zero (χ : MulChar F ℂ) (hP : P.Monic) : charSum χ P 0 = 1 := by
  have : FiniteDimensional F (AdjoinRoot P) := (powerBasis' hP).finite
  unfold charSum chiP monicOf
  simp

/-- **(L4), exact part.** `τ(χ⁻¹_P) a_{d-1}(χ_P) = q^(d-1) g(χ⁻ᵈ)`. -/
theorem tau_mul_charSum_top (hP : P.Monic) (χ : MulChar F ℂ) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) {s : F} (hs0 : s ≠ 0) (hs : χ s ^ P.natDegree ≠ 1) :
    tauP χ⁻¹ ψ₀ P * charSum χ P (P.natDegree - 1) =
      (Fintype.card F : ℂ) ^ (P.natDegree - 1) * gaussF χ⁻¹ ψ₀ P.natDegree := by
  have hd : 0 < P.natDegree := hirr.out.natDegree_pos
  rw [functional_equation P hP χ hψ hs0 hs (k := P.natDegree - 1) (l := 0) (by omega),
    charSum_zero P χ⁻¹ hP, mul_one]

end FE

end FFOrthogonality
