module

public import Mathlib

@[expose] public section

/-!
# Euler's identities for `Tr(θ^r / P'(θ))`

For a monic irreducible `P` of degree `d` over a finite field `F`, with `θ` the root of `P` in
`AdjoinRoot P`, we have `Tr(θ^r / P'(θ)) = 0` for `r < d - 1` and `= 1` for `r = d - 1`.
-/

open Polynomial AdjoinRoot Module

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F]

section
variable (P : F[X]) [hirr : Fact (Irreducible P)]

omit [Fintype F] in
theorem minpoly_root_eq (hP : P.Monic) : minpoly F (root P) = P := by
  rw [minpoly_root hirr.out.ne_zero, hP.leadingCoeff, inv_one, C_1, mul_one]

/-- **Euler's identities.** `Tr(θ^r / P'(θ)) = [r = d - 1]` for `r < d`. -/
theorem trace_root_pow_div_derivative (hP : P.Monic) {r : ℕ} (hr : r < P.natDegree) :
    Algebra.trace F (AdjoinRoot P) (root P ^ r / aeval (root P) (derivative P)) =
      if r = P.natDegree - 1 then 1 else 0 := by
  have hd : 0 < P.natDegree := by omega
  have : FiniteDimensional F (AdjoinRoot P) := (powerBasis' hP).finite
  set pb := powerBasis' hP with hpb
  have hdim : pb.dim = P.natDegree := rfl
  have hgen : pb.gen = root P := rfl
  let top : Fin pb.dim := ⟨P.natDegree - 1, by rw [hdim]; omega⟩
  let rr : Fin pb.dim := ⟨r, by rw [hdim]; exact hr⟩
  have key := (Module.Basis.traceDual_eq_iff (K := F) (L := AdjoinRoot P)
    (b := pb.basis)).mp rfl top rr
  rw [Module.Basis.traceDual_powerBasis_eq, hgen, minpoly_root_eq P hP] at key
  have hint : IsIntegral F (root P) := Algebra.IsIntegral.isIntegral _
  have hmon : (minpolyDiv F (root P)).Monic := minpolyDiv_monic hint
  have hdeg : (minpolyDiv F (root P)).natDegree = P.natDegree - 1 := by
    have := natDegree_minpolyDiv_succ (R := F) (x := root P) hint
    rw [minpoly_root_eq P hP] at this
    omega
  have hc : (minpolyDiv F (root P)).coeff (P.natDegree - 1) = 1 := by
    rw [← hdeg]; exact hmon.coeff_natDegree
  have htop : ((top : Fin pb.dim) : ℕ) = P.natDegree - 1 := rfl
  rw [htop, hc] at key
  simp only [Algebra.traceForm_apply, PowerBasis.coe_basis, hgen] at key
  have hrr : ((rr : Fin pb.dim) : ℕ) = r := rfl
  rw [hrr] at key
  rw [div_eq_mul_one_div, mul_comm, key]
  simp only [rr, top, Fin.mk.injEq]

/-- **Coefficient extraction.** The coefficient of `X^(d-1)` in `g mod P` is
`Tr(g(θ) / P'(θ))`. -/
theorem coeff_top_modByMonic_eq_trace (hP : P.Monic) (g : F[X]) :
    (g %ₘ P).coeff (P.natDegree - 1) =
      Algebra.trace F (AdjoinRoot P) (mk P g / aeval (root P) (derivative P)) := by
  have hd : 0 < P.natDegree := hirr.out.natDegree_pos
  have hP1 : P ≠ 1 := fun h => by simp [h] at hd
  have e : mk P g = aeval (root P) (g %ₘ P) := by
    rw [AdjoinRoot.aeval_eq, ← AdjoinRoot.modByMonicHom_mk hP]
    exact (AdjoinRoot.mk_leftInverse hP (mk P g)).symm
  rw [e, aeval_eq_sum_range' (natDegree_modByMonic_lt g hP hP1), Finset.sum_div, map_sum]
  rw [Finset.sum_congr rfl fun i hi => by
    rw [smul_div_assoc, LinearMap.map_smul,
      trace_root_pow_div_derivative P hP (Finset.mem_range.mp hi)]]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range P.natDegree) (P.natDegree - 1),
    if_pos (Finset.mem_range.mpr (by omega))]

end

end FFOrthogonality
