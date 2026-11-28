module

public import FFOrthogonality.Basic

@[expose] public section

/-!
# (L5b) The level `j = 0` is empty for odd `d`

Let `P` be monic irreducible of odd degree `d` and `1 ≤ k < d`. If `n` is monic of degree `k` and
`n^2 ≡ c (mod P)` with `c ∈ Fˣ`, then `c^d = N(n(θ))^2` is a square in `F`, so `c = b^2` with
`b ∈ F` (as `d` is odd). Then `P ∣ (n - b)(n + b)`, which is impossible since both factors are
nonzero of degree `k < d`. Hence `L_{k,0}(P) = 0`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem isSquare_of_pow_odd {c : F} (hc : c ≠ 0) {d : ℕ} (hd : Odd d) (h : IsSquare (c ^ d)) :
    IsSquare c := by
  obtain ⟨m, rfl⟩ := hd
  obtain ⟨s, hs⟩ := h
  refine ⟨s / c ^ m, ?_⟩
  have hcm : c ^ m ≠ 0 := pow_ne_zero _ hc
  field_simp
  rw [sq s, ← hs]; ring

theorem no_level_zero {P : F[X]} (hP : P.Monic) (hirr : Irreducible P) (hd : Odd P.natDegree)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < P.natDegree) (c : Fin k → F) :
    ¬ ((monicOf k c ^ 2 %ₘ P) ≠ 0 ∧ (monicOf k c ^ 2 %ₘ P).natDegree = 0) := by
  rintro ⟨hr0, hr⟩
  set n := monicOf k c with hn
  set r := n ^ 2 %ₘ P with hrdef
  have hnm : n.Monic := monicOf_monic k c
  have hnk : n.natDegree = k := natDegree_monicOf k c
  set c0 := r.coeff 0
  have hrC : r = C c0 := eq_C_of_natDegree_eq_zero hr
  have hc0 : c0 ≠ 0 := fun h => hr0 (by rw [hrC, h, C_0])
  -- n^2 ≡ c0 (mod P)
  have hdvd : P ∣ n ^ 2 - C c0 := by
    have h := modByMonic_add_div (n ^ 2) P
    refine ⟨n ^ 2 /ₘ P, ?_⟩
    rw [← hrC]
    linear_combination -h
  -- c0^d is a square
  have : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis' hP).finite
  have hfin : Module.finrank F (AdjoinRoot P) = P.natDegree :=
    (AdjoinRoot.powerBasis' hP).finrank
  have hmk : AdjoinRoot.mk P (n ^ 2) = algebraMap F (AdjoinRoot P) c0 := by
    rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← sub_eq_zero, ← map_sub,
      AdjoinRoot.mk_eq_zero]
    exact hdvd
  have hsq : IsSquare (c0 ^ P.natDegree) := by
    refine ⟨Algebra.norm F (AdjoinRoot.mk P n), ?_⟩
    rw [← map_mul, ← map_mul, ← sq, hmk, Algebra.norm_algebraMap, hfin]
  obtain ⟨b, hb⟩ := isSquare_of_pow_odd hc0 hd hsq
  -- P ∣ (n - b)(n + b)
  have hfac : n ^ 2 - C c0 = (n - C b) * (n + C b) := by
    rw [hb, C_mul]; ring
  rw [hfac] at hdvd
  have hk0 : k ≠ 0 := by omega
  rcases hirr.prime.dvd_or_dvd hdvd with h | h
  · have hne : n - C b ≠ 0 := fun h0 => by
      have := congrArg natDegree h0
      rw [natDegree_sub_C, hnk, natDegree_zero] at this; exact hk0 this
    have := natDegree_le_of_dvd h hne
    rw [natDegree_sub_C, hnk] at this; omega
  · have hne : n + C b ≠ 0 := fun h0 => by
      have := congrArg natDegree h0
      rw [natDegree_add_C, hnk, natDegree_zero] at this; exact hk0 this
    have := natDegree_le_of_dvd h hne
    rw [natDegree_add_C, hnk] at this; omega

/-- (L5b): for odd `d`, monic irreducible `P` and `1 ≤ k < d`, `L_{k,0}(P) = 0`. -/
theorem level_zero (χ : MulChar F ℂ) {P : F[X]} (hP : P.Monic) (hirr : Irreducible P)
    (hd : Odd P.natDegree) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < P.natDegree) :
    level χ P k 0 = 0 := by
  unfold level
  exact Finset.sum_eq_zero fun c _ => if_neg (no_level_zero hP hirr hd hk1 hkd c)

end FFOrthogonality
