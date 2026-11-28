module

public import FFOrthogonality.Basic

@[expose] public section

/-!
# (L5) Low levels

If `2k < d = deg P`, then for every monic `n` of degree `k` we have `n^2 mod P = n^2`, which is
monic of degree `2k`. Hence `L_{k,j} = [j = 2k] a_k`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sq_modByMonic_of_low {P : F[X]} (hP : P.Monic) {k : ℕ} (hk : 2 * k < P.natDegree)
    (c : Fin k → F) : monicOf k c ^ 2 %ₘ P = monicOf k c ^ 2 := by
  rw [modByMonic_eq_self_iff hP]
  have hm := monicOf_monic k c
  rw [degree_eq_natDegree (hm.pow 2).ne_zero, degree_eq_natDegree hP.ne_zero,
    hm.natDegree_pow, natDegree_monicOf]
  exact_mod_cast (by omega : 2 * k < P.natDegree)

/-- (L5): for `2k < deg P`, `L_{k,j}(P) = [j = 2k] a_k(χ_P)`. -/
theorem level_low (χ : MulChar F ℂ) {P : F[X]} (hP : P.Monic) {k : ℕ}
    (hk : 2 * k < P.natDegree) (j : ℕ) :
    level χ P k j = if j = 2 * k then charSum χ P k else 0 := by
  unfold level charSum
  have hm := fun c : Fin k → F => monicOf_monic k c
  simp_rw [sq_modByMonic_of_low hP hk]
  split_ifs with hj
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [if_pos ⟨(hm c).pow 2 |>.ne_zero, by
      rw [(hm c).natDegree_pow, natDegree_monicOf]; omega⟩,
      ((hm c).pow 2).leadingCoeff, MulChar.map_one, one_pow, mul_one]
  · refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    rintro ⟨-, h⟩
    rw [(hm c).natDegree_pow, natDegree_monicOf] at h
    omega

/-- For `2k < deg P`, the full level row sums to `a_k`. -/
theorem sum_level_low (χ : MulChar F ℂ) {P : F[X]} (hP : P.Monic) {k : ℕ}
    (hk : 2 * k < P.natDegree) :
    ∑ j ∈ Finset.range P.natDegree, level χ P k j = charSum χ P k := by
  simp_rw [level_low χ hP hk]
  rw [Finset.sum_ite_eq' (Finset.range P.natDegree) (2 * k)]
  rw [if_pos (Finset.mem_range.mpr hk)]

end FFOrthogonality
