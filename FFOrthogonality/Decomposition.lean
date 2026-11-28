module

public import FFOrthogonality.Basic

@[expose] public section

/-!
# C_F as the sum of its levels

`C_F = ∑_{k<d} ∑_{j<d} L_{k,j}`. The term with `n^2 mod P = 0` contributes `χ(0)^d = 0`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem CF_eq_sum_levels (χ : MulChar F ℂ) {P : F[X]} (hP : P.Monic) (hd : 0 < P.natDegree) :
    CF χ P = ∑ k ∈ Finset.range P.natDegree, ∑ j ∈ Finset.range P.natDegree, level χ P k j := by
  unfold CF level
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  set r := monicOf k c ^ 2 %ₘ P
  by_cases hr : r = 0
  · rw [hr, leadingCoeff_zero, MulChar.map_zero, zero_pow hd.ne', mul_zero]
    exact (Finset.sum_eq_zero fun j _ => by simp).symm
  · have hlt : r.natDegree < P.natDegree := by
      have hP1 : P ≠ 1 := fun h => by simp [h] at hd
      exact natDegree_modByMonic_lt _ hP hP1
    rw [Finset.sum_eq_single r.natDegree]
    · rw [if_pos ⟨hr, rfl⟩]
    · intro j _ hj
      rw [if_neg (fun h => hj h.2.symm)]
    · intro h
      exact absurd (Finset.mem_range.mpr hlt) h

end FFOrthogonality
