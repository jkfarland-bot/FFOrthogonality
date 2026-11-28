module

public import FFOrthogonality.Basic

@[expose] public section

/-!
# (L6) Root scaling

For `a ∈ Fˣ` and a polynomial `p` of degree `k`, `scalePoly a k p = a^k p(X/a)` multiplies the
roots by `a`. On monic polynomials it acts on coefficients by `c_i ↦ a^(k-i) c_i`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `scalePoly a k p = a^k * p(a⁻¹ X)`. -/
noncomputable def scalePoly (a : F) (k : ℕ) (p : F[X]) : F[X] :=
  C (a ^ k) * p.comp (C a⁻¹ * X)

/-- The coefficient action `c_i ↦ a^(k-i) c_i`. -/
def scaleVec (a : F) (k : ℕ) (c : Fin k → F) : Fin k → F := fun i => a ^ (k - i) * c i

/-- `scaleVec` as an equivalence, for `a ≠ 0`. -/
def scaleEquiv {a : F} (ha : a ≠ 0) (k : ℕ) : (Fin k → F) ≃ (Fin k → F) where
  toFun := scaleVec a k
  invFun := scaleVec a⁻¹ k
  left_inv c := by
    funext i; simp only [scaleVec, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha),
      one_mul]
  right_inv c := by
    funext i; simp only [scaleVec, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha),
      one_mul]

theorem monicOf_scaleVec {a : F} (ha : a ≠ 0) (k : ℕ) (c : Fin k → F) :
    monicOf k (scaleVec a k c) = scalePoly a k (monicOf k c) := by
  unfold monicOf scalePoly scaleVec
  simp only [add_comp, X_pow_comp, sum_comp, mul_comp, C_comp, mul_add, Finset.mul_sum, mul_pow,
    ← C_pow, ← mul_assoc, ← C_mul]
  congr 1
  · rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ha), C_1, one_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [inv_pow, pow_sub₀ a ha i.isLt.le]
    ring_nf

theorem scalePoly_monic {a : F} (ha : a ≠ 0) {n : F[X]} (hn : n.Monic) :
    (scalePoly a n.natDegree n).Monic := by
  rw [eq_monicOf hn rfl, natDegree_monicOf, ← monicOf_scaleVec ha]
  exact monicOf_monic _ _

theorem natDegree_scalePoly {a : F} (ha : a ≠ 0) (k : ℕ) (p : F[X]) :
    (scalePoly a k p).natDegree = p.natDegree := by
  unfold scalePoly
  rw [natDegree_C_mul (pow_ne_zero _ ha), natDegree_comp, natDegree_C_mul_X _ (inv_ne_zero ha),
    mul_one]

theorem leadingCoeff_scalePoly {a : F} (ha : a ≠ 0) (k : ℕ) (p : F[X]) :
    (scalePoly a k p).leadingCoeff = a ^ k * p.leadingCoeff * a⁻¹ ^ p.natDegree := by
  unfold scalePoly
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by
    rw [natDegree_C_mul_X _ (inv_ne_zero ha)]; exact one_ne_zero), leadingCoeff_C_mul_X, mul_assoc]

theorem scalePoly_eq_zero {a : F} (ha : a ≠ 0) (k : ℕ) (p : F[X]) :
    scalePoly a k p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    have := leadingCoeff_scalePoly ha k p
    rw [h, leadingCoeff_zero] at this
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (leadingCoeff_ne_zero.mpr hp))
      (pow_ne_zero _ (inv_ne_zero ha))) this.symm
  · rintro rfl; simp [scalePoly]

theorem scalePoly_mul (a : F) (k l : ℕ) (p q : F[X]) :
    scalePoly a (k + l) (p * q) = scalePoly a k p * scalePoly a l q := by
  unfold scalePoly
  rw [mul_comp, pow_add, C_mul]; ring


theorem aeval_scalePoly {A : Type*} [CommRing A] [Algebra F A] (a : F) (k : ℕ) (p : F[X]) (x : A) :
    aeval x (scalePoly a k p) = algebraMap F A (a ^ k) * aeval (algebraMap F A a⁻¹ * x) p := by
  unfold scalePoly
  rw [map_mul, aeval_C, aeval_comp, map_mul, aeval_C, aeval_X]

section Adjoin

variable {P : F[X]} (hP : P.Monic) {a : F} (ha : a ≠ 0)

include hP ha in
theorem aeval_inv_root_scaled :
    aeval (algebraMap F (AdjoinRoot (scalePoly a P.natDegree P)) a⁻¹ *
      AdjoinRoot.root (scalePoly a P.natDegree P)) P = 0 := by
  have h := AdjoinRoot.aeval_eq (f := scalePoly a P.natDegree P) (scalePoly a P.natDegree P)
  rw [AdjoinRoot.mk_self, aeval_scalePoly] at h
  have hu : IsUnit (algebraMap F (AdjoinRoot (scalePoly a P.natDegree P)) (a ^ P.natDegree)) :=
    (IsUnit.mk0 _ (pow_ne_zero _ ha)).map _
  exact (hu.mul_right_eq_zero).mp h

include hP ha in
theorem aeval_mul_root_scaled :
    aeval (algebraMap F (AdjoinRoot P) a * AdjoinRoot.root P) (scalePoly a P.natDegree P) = 0 := by
  rw [aeval_scalePoly, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul,
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, mul_zero]

include hP ha in
/-- The algebra isomorphism `F[X]/(P) ≃ F[X]/(P_a)` with `θ ↦ a⁻¹ θ_a`. -/
noncomputable def scaleAlgEquiv :
    AdjoinRoot P ≃ₐ[F] AdjoinRoot (scalePoly a P.natDegree P) :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom P (Algebra.ofId F _)
      (algebraMap F _ a⁻¹ * AdjoinRoot.root (scalePoly a P.natDegree P))
      (by
        rw [Algebra.toRingHom_ofId, ← aeval_def]; exact aeval_inv_root_scaled hP ha))
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId F _) (algebraMap F (AdjoinRoot P) a * AdjoinRoot.root P)
      (by
        rw [Algebra.toRingHom_ofId, ← aeval_def]; exact aeval_mul_root_scaled hP ha))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, map_mul, AlgHom.commutes,
        AlgHom.id_apply]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, map_mul, AlgHom.commutes,
        AlgHom.id_apply]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]))

theorem scaleAlgEquiv_mk (n : F[X]) :
    scaleAlgEquiv hP ha (AdjoinRoot.mk P n) =
      aeval (algebraMap F _ a⁻¹ * AdjoinRoot.root (scalePoly a P.natDegree P)) n := by
  simp [scaleAlgEquiv, AlgEquiv.ofAlgHom_apply, AdjoinRoot.liftAlgHom_mk, aeval_def,
    Algebra.ofId]

include hP ha in
theorem scalePoly_self_monic : (scalePoly a P.natDegree P).Monic := scalePoly_monic ha hP

include hP ha in
theorem natDegree_scalePoly_self : (scalePoly a P.natDegree P).natDegree = P.natDegree :=
  natDegree_scalePoly ha _ _

include hP ha in
/-- `χ_{P_a}(n_a) = χ(a)^(k d) χ_P(n)` where `n_a = a^k n(X/a)`. -/
theorem chiP_scalePoly (χ : MulChar F ℂ) (k : ℕ) (n : F[X]) :
    chiP χ (scalePoly a P.natDegree P) (scalePoly a k n) = χ a ^ (k * P.natDegree) * chiP χ P n := by
  unfold chiP
  have hPa := scalePoly_self_monic hP ha
  have hfin : Module.finrank F (AdjoinRoot (scalePoly a P.natDegree P)) = P.natDegree := by
    rw [(AdjoinRoot.powerBasis' hPa).finrank]
    exact natDegree_scalePoly_self hP ha
  have : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis' hP).finite
  have : FiniteDimensional F (AdjoinRoot (scalePoly a P.natDegree P)) :=
    (AdjoinRoot.powerBasis' hPa).finite
  rw [← AdjoinRoot.aeval_eq, aeval_scalePoly, ← scaleAlgEquiv_mk hP ha, map_mul,
    Algebra.norm_algebraMap, hfin, ← Algebra.norm_eq_of_algEquiv (scaleAlgEquiv hP ha), map_mul, ← pow_mul,
    map_pow]

theorem scalePoly_add (a : F) (k : ℕ) (p q : F[X]) :
    scalePoly a k (p + q) = scalePoly a k p + scalePoly a k q := by
  unfold scalePoly; rw [add_comp, mul_add]

include hP ha in
/-- `(n_a)^2 mod P_a = a^(2k) r(X/a)` where `r = n^2 mod P`. -/
theorem sq_modByMonic_scale (hd : 0 < P.natDegree) (k : ℕ) (n : F[X]) :
    scalePoly a k n ^ 2 %ₘ scalePoly a P.natDegree P = scalePoly a (2 * k) (n ^ 2 %ₘ P) := by
  have hPa := scalePoly_self_monic hP ha
  have e1 : scalePoly a k n ^ 2 = scalePoly a (2 * k) (n ^ 2) := by
    rw [sq, sq, two_mul, scalePoly_mul]
  have hdiv : scalePoly a P.natDegree P ∣
      scalePoly a k n ^ 2 - scalePoly a (2 * k) (n ^ 2 %ₘ P) := by
    have e2 : scalePoly a (2 * k) (n ^ 2) =
        scalePoly a (2 * k) (n ^ 2 %ₘ P) + scalePoly a (2 * k) (P * (n ^ 2 /ₘ P)) := by
      rw [← scalePoly_add, modByMonic_add_div]
    rw [e1, e2, add_sub_cancel_left]
    refine ⟨C (a ^ (2 * k) * (a ^ P.natDegree)⁻¹) * (n ^ 2 /ₘ P).comp (C a⁻¹ * X), ?_⟩
    have hc : C (a ^ P.natDegree) * C ((a ^ P.natDegree)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (pow_ne_zero _ ha), C_1]
    unfold scalePoly
    rw [mul_comp, C_mul]
    linear_combination (-(C (a ^ (2 * k)) * P.comp (C a⁻¹ * X) *
      (n ^ 2 /ₘ P).comp (C a⁻¹ * X))) * hc
  rw [modByMonic_eq_of_dvd_sub hPa hdiv, modByMonic_eq_self_iff hPa]
  apply degree_lt_degree
  rw [natDegree_scalePoly ha, natDegree_scalePoly_self hP ha]
  exact natDegree_modByMonic_lt _ hP (fun h => by simp [h] at hd)

include hP ha in
/-- (L6) for levels: `L_{k,j}(P_a) = χ(a)^(3kd) χ(a⁻¹)^(jd) L_{k,j}(P)`. -/
theorem level_scale (χ : MulChar F ℂ) (hd : 0 < P.natDegree) (k j : ℕ) :
    level χ (scalePoly a P.natDegree P) k j =
      χ a ^ (3 * k * P.natDegree) * χ a⁻¹ ^ (j * P.natDegree) * level χ P k j := by
  unfold level
  rw [← (scaleEquiv ha k).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [scaleEquiv, Equiv.coe_fn_mk, monicOf_scaleVec ha, sq_modByMonic_scale hP ha hd,
    ne_eq, scalePoly_eq_zero ha, natDegree_scalePoly ha, natDegree_scalePoly_self hP ha]
  split_ifs with h
  · rw [chiP_scalePoly hP ha, leadingCoeff_scalePoly ha, h.2, map_mul, map_mul, map_pow,
      map_pow, mul_pow, mul_pow]
    ring
  · rw [mul_zero]

include hP ha in
/-- (L6) for character sums: `a_l(P_a) = χ(a)^(ld) a_l(P)`. -/
theorem charSum_scale (χ : MulChar F ℂ) (l : ℕ) :
    charSum χ (scalePoly a P.natDegree P) l = χ a ^ (l * P.natDegree) * charSum χ P l := by
  unfold charSum
  rw [← (scaleEquiv ha l).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [scaleEquiv, Equiv.coe_fn_mk, monicOf_scaleVec ha, chiP_scalePoly hP ha]

end Adjoin

end FFOrthogonality
