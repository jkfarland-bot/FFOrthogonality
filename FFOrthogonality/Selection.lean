module

public import FFOrthogonality.Scaling

@[expose] public section

/-!
# The selection rule

Sums over monic irreducible `P` of degree `d` are invariant under `P ↦ P_a`. Combined with (L6),
this gives `Σ_P L_{k,j}(P) conj(a_l(P)) = 0` unless `4 ∣ 3k - j - l`, when `χ` has order 4 and
`d` is odd (equivalently `4 ∣ k + j + l`), and `Σ_P L_{k,j}(P) a_l(P) = 0` unless
`4 ∣ 3k - j + l`.
-/

open Polynomial ComplexConjugate

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- The sum of `f` over monic irreducible polynomials of degree `d`. -/
noncomputable def sumIrr (d : ℕ) (f : F[X] → ℂ) : ℂ :=
  ∑ c : Fin d → F, if Irreducible (monicOf d c) then f (monicOf d c) else 0

theorem irreducible_scalePoly {a : F} (ha : a ≠ 0) (k : ℕ) (p : F[X]) :
    Irreducible (scalePoly a k p) ↔ Irreducible p := by
  let _ : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha)
  have e : p.comp (C a⁻¹ * X) = algEquivCMulXAddC a⁻¹ 0 p := by
    simp [algEquivCMulXAddC_apply, comp_eq_aeval]
  unfold scalePoly
  rw [irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.mk0 _ (pow_ne_zero _ ha))), e,
    MulEquiv.irreducible_iff]

/-- Root scaling permutes the monic irreducibles of degree `d`. -/
theorem sumIrr_scale {a : F} (ha : a ≠ 0) (d : ℕ) (f : F[X] → ℂ) :
    sumIrr d f = sumIrr d (fun P => f (scalePoly a d P)) := by
  classical
  unfold sumIrr
  rw [← (scaleEquiv ha d).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : monicOf d (scaleEquiv ha d c) = scalePoly a d (monicOf d c) := by
    simpa [scaleEquiv, natDegree_monicOf] using monicOf_scaleVec ha d c
  rw [e]
  by_cases h : Irreducible (monicOf d c)
  · rw [if_pos ((irreducible_scalePoly ha d _).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((irreducible_scalePoly ha d _).mp h')), if_neg h]

/-- `Σ_P f(P) = Σ_P g(P)` when `f` and `g` agree on monic irreducibles of degree `d`. -/
theorem sumIrr_congr {d : ℕ} {f g : F[X] → ℂ}
    (h : ∀ c : Fin d → F, Irreducible (monicOf d c) → f (monicOf d c) = g (monicOf d c)) :
    sumIrr d f = sumIrr d g := by
  classical
  unfold sumIrr
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · exact h c hc
  · rfl

theorem sumIrr_mul_left (d : ℕ) (z : ℂ) (f : F[X] → ℂ) :
    sumIrr d (fun P => z * f P) = z * sumIrr d f := by
  classical
  unfold sumIrr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- The twisted invariance behind the selection rule (conjugated version). -/
theorem sumIrr_level_conj_scale (χ : MulChar F ℂ) {d : ℕ} (hd : 0 < d) {a : F} (ha : a ≠ 0)
    (k j l : ℕ) :
    sumIrr d (fun P => level χ P k j * conj (charSum χ P l)) =
      χ a ^ (3 * k * d) * χ a⁻¹ ^ (j * d) * conj (χ a ^ (l * d)) *
        sumIrr d (fun P => level χ P k j * conj (charSum χ P l)) := by
  conv_lhs => rw [sumIrr_scale ha d]
  rw [← sumIrr_mul_left]
  refine sumIrr_congr fun c _ => ?_
  have hm := monicOf_monic d c
  have hn := natDegree_monicOf d c
  have h1 := level_scale hm ha χ (by rw [hn]; exact hd) k j
  have h2 := charSum_scale hm ha χ l
  rw [hn] at h1 h2
  rw [h1, h2, map_mul]
  ring

/-- The twisted invariance (unconjugated version). -/
theorem sumIrr_level_scale (χ : MulChar F ℂ) {d : ℕ} (hd : 0 < d) {a : F} (ha : a ≠ 0)
    (k j l : ℕ) :
    sumIrr d (fun P => level χ P k j * charSum χ P l) =
      χ a ^ (3 * k * d) * χ a⁻¹ ^ (j * d) * χ a ^ (l * d) *
        sumIrr d (fun P => level χ P k j * charSum χ P l) := by
  conv_lhs => rw [sumIrr_scale ha d]
  rw [← sumIrr_mul_left]
  refine sumIrr_congr fun c _ => ?_
  have hm := monicOf_monic d c
  have hn := natDegree_monicOf d c
  have h1 := level_scale hm ha χ (by rw [hn]; exact hd) k j
  have h2 := charSum_scale hm ha χ l
  rw [hn] at h1 h2
  rw [h1, h2]
  ring

section OrderFour

variable {ζ : ℂ}

theorem pow_eq_one_iff_of_sq_eq_neg_one (hζ : ζ ^ 2 = -1) (n : ℕ) : ζ ^ n = 1 ↔ 4 ∣ n := by
  have h4 : ζ ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hζ]; norm_num
  have hn : ζ ^ n = ζ ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h4, one_pow, one_mul]
  rw [hn, Nat.dvd_iff_mod_eq_zero]
  have hζ1 : ζ ≠ 1 := fun h => by rw [h] at hζ; norm_num at hζ
  have hζm1 : ζ ≠ -1 := fun h => by rw [h] at hζ; norm_num at hζ
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (n % 4)
  · simp
  · simp [hζ1]
  · simp [hζ]; norm_num
  · constructor
    · intro h
      exfalso
      apply hζm1
      have : ζ ^ 3 = -ζ := by rw [pow_succ, hζ]; ring
      rw [this] at h
      linear_combination -h
    · intro h; norm_num at h

theorem conj_of_sq_eq_neg_one (hζ : ζ ^ 2 = -1) : conj ζ = -ζ := by
  have h : (ζ - Complex.I) * (ζ + Complex.I) = 0 := by
    ring_nf; rw [hζ, Complex.I_sq]; ring
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, Complex.conj_I]
  · rw [eq_neg_of_add_eq_zero_left h, map_neg, Complex.conj_I]

end OrderFour

theorem chi_inv_of_sq_eq_neg_one (χ : MulChar F ℂ) {a : F} (hζ : χ a ^ 2 = -1) :
    χ a⁻¹ = -χ a := by
  have ha : a ≠ 0 := by
    rintro rfl; rw [MulChar.map_zero] at hζ; norm_num at hζ
  have h1 : χ a⁻¹ * χ a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, MulChar.map_one]
  have h2 : (-χ a) * χ a = 1 := by rw [neg_mul, ← sq, hζ, neg_neg]
  exact mul_right_cancel₀ (by rintro h; rw [h] at hζ; norm_num at hζ) (h1.trans h2.symm)

theorem ne_zero_of_chi_sq (χ : MulChar F ℂ) {a : F} (hζ : χ a ^ 2 = -1) : a ≠ 0 := by
  rintro rfl; rw [MulChar.map_zero] at hζ; norm_num at hζ

private theorem eq_zero_of_eq_mul {S z : ℂ} (h : S = z * S) (hz : z ≠ 1) : S = 0 := by
  have : (z - 1) * S = 0 := by rw [sub_mul, ← h, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hz)

private theorem four_dvd_of_odd {d m : ℕ} (hd : Odd d) (h : 4 ∣ d * m) : 4 ∣ m := by
  have hc : Nat.Coprime 4 d := (Nat.coprime_two_left.mpr hd).pow_left 2
  exact hc.dvd_of_dvd_mul_left h

/-- **Selection rule** (conjugated pairing). If `χ` takes a value `ζ` with `ζ^2 = -1` (so `χ` has
order 4) and `d` is odd, then `Σ_P L_{k,j}(P) conj(a_l(P)) = 0` unless `4 ∣ k + j + l`
(equivalently `4 ∣ 3k - j - l`). -/
theorem selection_conj (χ : MulChar F ℂ) {d : ℕ} (hd : Odd d) {a : F} (hζ : χ a ^ 2 = -1)
    (k j l : ℕ) (hkjl : ¬ 4 ∣ k + j + l) :
    sumIrr d (fun P => level χ P k j * conj (charSum χ P l)) = 0 := by
  have ha := ne_zero_of_chi_sq χ hζ
  refine eq_zero_of_eq_mul (sumIrr_level_conj_scale χ hd.pos ha k j l) ?_
  have h3 : -χ a = χ a ^ 3 := by rw [pow_succ, hζ]; ring
  rw [chi_inv_of_sq_eq_neg_one χ hζ, map_pow, conj_of_sq_eq_neg_one hζ, h3, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add,
    show 3 * k * d + 3 * (j * d) + 3 * (l * d) = d * (3 * (k + j + l)) by ring]
  intro h
  have := four_dvd_of_odd hd ((pow_eq_one_iff_of_sq_eq_neg_one hζ _).mp h)
  omega

/-- **Selection rule** (unconjugated pairing): `Σ_P L_{k,j}(P) a_l(P) = 0` unless
`4 ∣ 3k + 3j + l` (equivalently `4 ∣ 3k - j + l`). -/
theorem selection (χ : MulChar F ℂ) {d : ℕ} (hd : Odd d) {a : F} (hζ : χ a ^ 2 = -1)
    (k j l : ℕ) (hkjl : ¬ 4 ∣ 3 * k + 3 * j + l) :
    sumIrr d (fun P => level χ P k j * charSum χ P l) = 0 := by
  have ha := ne_zero_of_chi_sq χ hζ
  refine eq_zero_of_eq_mul (sumIrr_level_scale χ hd.pos ha k j l) ?_
  have h3 : -χ a = χ a ^ 3 := by rw [pow_succ, hζ]; ring
  rw [chi_inv_of_sq_eq_neg_one χ hζ, h3, ← pow_mul, ← pow_add, ← pow_add,
    show 3 * k * d + 3 * (j * d) + l * d = d * (3 * k + 3 * j + l) by ring]
  exact fun h => hkjl (four_dvd_of_odd hd ((pow_eq_one_iff_of_sq_eq_neg_one hζ _).mp h))

/-- The integer form of the conjugated condition. -/
theorem four_dvd_conj_iff (k j l : ℕ) : 4 ∣ k + j + l ↔ (4 : ℤ) ∣ 3 * k - j - l := by omega

/-- The integer form of the unconjugated condition. -/
theorem four_dvd_iff (k j l : ℕ) : 4 ∣ 3 * k + 3 * j + l ↔ (4 : ℤ) ∣ 3 * k - j + l := by omega

end FFOrthogonality
