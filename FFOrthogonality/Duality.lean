module

public import FFOrthogonality.Mellin

@[expose] public section

/-!
# (L2) The duality for the levels

Applying the functional equation to both factors of the Mellin form (L1) and undoing the Mellin
transform gives, for `k + k2 + 1 = d` and `j + k1 + 1 = d`,

`q^(2d) L_{k,j}(P) = q^(k+j) g(ε^(-3)) g(ε) Σ_{deg m1 = k1, deg m2 = k2} χ̄_P(m2) W_ε(m1/m2^2; P)`,

where `W(b; P) = Σ_z χ_P(z) ψ_P(b z^2 + z)` and `W_ε(b) = Σ_{t ∈ F} ε̄(t) W(t b)`.
-/

open Polynomial AdjoinRoot

set_option linter.unusedSectionVars false

namespace FFOrthogonality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The variant of the additive step with no monic term:
`Σ_{deg y < k} ψ₀(T(y m)) = q^k [m = 0 ∨ deg m + k ≤ d - 1]` for `m` reduced. -/
theorem sum_vecPoly_psi {P : F[X]} (hP : P.Monic) {ψ₀ : AddChar F ℂ} (hψ : ψ₀.IsPrimitive)
    {m : F[X]} (hm : m.natDegree < P.natDegree) (k : ℕ) :
    ∑ c : Fin k → F, ψ₀ (topLin P (vecPoly c * m)) =
      if m = 0 ∨ m.natDegree + k ≤ P.natDegree - 1 then (Fintype.card F : ℂ) ^ k else 0 := by
  have hexp : ∀ c : Fin k → F, vecPoly c * m = ∑ i : Fin k, c i • (X ^ (i : ℕ) * m) := by
    intro c
    unfold vecPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_C_mul, mul_assoc]
  simp_rw [hexp, map_sum, map_smul, smul_eq_mul, addChar_sum]
  rw [(Fintype.prod_sum (fun (i : Fin k) (x : F) => ψ₀ (x * topLin P (X ^ (i : ℕ) * m)))).symm]
  simp_rw [AddChar.sum_mulShift _ hψ]
  simp_rw [apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_zero]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hiff : (∀ i : Fin k, topLin P (X ^ (i : ℕ) * m) = 0) ↔
      (m = 0 ∨ m.natDegree + k ≤ P.natDegree - 1) := by
    rw [← topLin_X_pow_mul_eq_zero_iff hP hm k]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩
  by_cases hc : m = 0 ∨ m.natDegree + k ≤ P.natDegree - 1
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]

section Duality

variable (P : F[X]) [hirr : Fact (Irreducible P)]

local notation "K" => AdjoinRoot P

/-- The residue additive character on `F_P`: `ψ_P(x) = ψ₀(Tr(x/D))`. -/
noncomputable def psiK (ψ₀ : AddChar F ℂ) (x : K) : ℂ :=
  ψ₀ (Algebra.trace F K (x / aeval (root P) (derivative P)))

theorem psiK_add (ψ₀ : AddChar F ℂ) (x y : K) : psiK P ψ₀ (x + y) = psiK P ψ₀ x * psiK P ψ₀ y := by
  unfold psiK; rw [add_div, map_add, AddChar.map_add_eq_mul]

theorem psiK_zero (ψ₀ : AddChar F ℂ) : psiK P ψ₀ 0 = 1 := by
  unfold psiK; simp

/-- Additive orthogonality on `F_P`. -/
theorem sum_psiK_mul (hP : P.Monic) {ψ₀ : AddChar F ℂ} (hψ : ψ₀.IsPrimitive) (b : K) :
    ∑ x : K, psiK P ψ₀ (x * b) = if b = 0 then (Fintype.card F : ℂ) ^ P.natDegree else 0 := by
  have hd : 0 < P.natDegree := hirr.out.natDegree_pos
  set m := AdjoinRoot.modByMonicHom hP b with hmdef
  have hmb : mk P m = b := AdjoinRoot.mk_leftInverse hP b
  have hm : m.natDegree < P.natDegree := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [hmdef, AdjoinRoot.modByMonicHom_mk]
    exact natDegree_modByMonic_lt _ hP (fun h => by simp [h] at hd)
  unfold psiK
  rw [sum_adjoinRoot_eq P hP]
  simp_rw [← hmb, ← (mk P).map_mul, ← coeff_top_modByMonic_eq_trace P hP, ← topLin_apply]
  rw [sum_vecPoly_psi hP hψ hm]
  have hb : (m = 0 ∨ m.natDegree + P.natDegree ≤ P.natDegree - 1) ↔ mk P m = 0 := by
    constructor
    · rintro (h | h)
      · rw [h, map_zero]
      · omega
    · intro h
      left
      rw [AdjoinRoot.mk_eq_zero] at h
      by_contra hne
      have := natDegree_le_of_dvd h hne
      omega
  simp only [hb]

theorem tauK_eq (φ : MulChar K ℂ) (ψ₀ : AddChar F ℂ) :
    tauK P φ ψ₀ = ∑ y : K, φ y * psiK P ψ₀ y := rfl

/-- `τ(ω) τ(ω⁻¹) = ω(-1) q^d` for `ω ≠ 1`. -/
theorem tauK_mul_tauK_inv (hP : P.Monic) (ω : MulChar K ℂ) (hω : ω ≠ 1) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) :
    tauK P ω ψ₀ * tauK P ω⁻¹ ψ₀ = ω (-1) * (Fintype.card F : ℂ) ^ P.natDegree := by
  have hinv := gauss_inversion_K P hP ω hω ψ₀
  -- `ω(x) τ(ω⁻¹) = Σ_y ω⁻¹(y) ψ(x y)`
  rw [tauK, Finset.sum_mul]
  have h1 : ∀ x : K, ω x * psiK P ψ₀ x * tauK P ω⁻¹ ψ₀ =
      ∑ y : K, ω⁻¹ y * psiK P ψ₀ (x * (1 + y)) := by
    intro x
    rw [mul_comm (ω x), mul_assoc, ← hinv x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_add, mul_one, psiK_add]
    unfold psiK
    ring
  simp_rw [show ∀ x : K, ω x * ψ₀ (Algebra.trace F K (x / aeval (root P) (derivative P))) *
      tauK P ω⁻¹ ψ₀ = ω x * psiK P ψ₀ x * tauK P ω⁻¹ ψ₀ from fun _ => rfl, h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_psiK_mul P hP hψ]
  rw [Finset.sum_eq_single (-1 : K)]
  · rw [if_pos (by ring), MulChar.inv_apply', inv_neg, inv_one]
  · intro y _ hy
    rw [if_neg (fun h => hy (by linear_combination h)), mul_zero]
  · simp

/-- `W(b; P) = Σ_z χ_P(z) ψ_P(b z^2 + z)` on `F_P`. -/
noncomputable def weilK (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (b : K) : ℂ :=
  ∑ z : K, normChar P χ z * psiK P ψ₀ (b * z ^ 2 + z)

/-- `W_ε(b; P) = Σ_{t ∈ F} ε̄(t) W(t b; P)`, with `ε̄(t) = χ⁻¹(t)^d`. -/
noncomputable def weilEps (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (b : K) : ℂ :=
  ∑ t : F, χ⁻¹ t ^ P.natDegree * weilK P χ ψ₀ (algebraMap F K t * b)

theorem normChar_algebraMap (hP : P.Monic) (χ : MulChar F ℂ) (t : F) :
    normChar P χ (algebraMap F K t) = χ t ^ P.natDegree := by
  have : FiniteDimensional F K := (powerBasis' hP).finite
  show χ (Algebra.norm F (algebraMap F K t)) = _
  rw [Algebra.norm_algebraMap, (powerBasis' hP).finrank, map_pow]
  rfl

/-- (L2c): the functional equation applied to both Mellin factors. -/
theorem mellin_factor_dual (hP : P.Monic) (χ : MulChar F ℂ) {ψ₀ : AddChar F ℂ}
    (hψ : ψ₀.IsPrimitive) {s : F} (hs0 : s ≠ 0) (hs1 : χ s ^ P.natDegree ≠ 1)
    (hs3 : (χ s ^ P.natDegree) ^ 3 ≠ 1) {k j k1 k2 : ℕ} (hk : k + k2 + 1 = P.natDegree)
    (hj : j + k1 + 1 = P.natDegree) (φ : MulChar K ℂ) (hφ : RestrictsTo P χ φ) :
    (Fintype.card F : ℂ) ^ (2 * P.natDegree) *
        (charSumK P (normChar P χ * φ ^ 2) k * charSumK P φ⁻¹ j) =
      (Fintype.card F : ℂ) ^ (k + j) *
        (gaussF χ⁻¹ ψ₀ (3 * P.natDegree) * gaussF χ ψ₀ P.natDegree) *
        (tauK P (normChar P χ * φ ^ 2) ψ₀ * tauK P φ⁻¹ ψ₀ *
          (charSumK P (normChar P χ * φ ^ 2)⁻¹ k2 * charSumK P φ k1)) := by
  set ω := normChar P χ * φ ^ 2 with hωdef
  have hωs : ω (algebraMap F K s) = (χ s ^ P.natDegree) ^ 3 := by
    rw [hωdef, MulChar.mul_apply, MulChar.pow_apply' _ two_ne_zero, normChar_algebraMap P hP,
      hφ s]
    ring
  have hω1 : ω (algebraMap F K s) ≠ 1 := by rw [hωs]; exact hs3
  have hφs : φ (algebraMap F K s) ≠ 1 := by rw [hφ s]; exact hs1
  have hφi : φ⁻¹ (algebraMap F K s) ≠ 1 := phi_inv_apply_ne_one P hs0 hφs
  have fe1 := functional_equation_K P hP ω hψ hs0 hω1 hk
  have fe2 := functional_equation_K P hP φ⁻¹ hψ hs0 hφi hj
  rw [inv_inv] at fe2
  have gs1 := tauK_mul_tauK_inv P hP ω (phi_ne_one P hs0 hω1) hψ
  have gs2 := tauK_mul_tauK_inv P hP φ⁻¹ (phi_ne_one P hs0 hφi) hψ
  rw [inv_inv] at gs2
  -- the signs
  have hsign : ω (-1) * φ⁻¹ (-1) = 1 := by
    have hm1 : (-1 : K) = algebraMap F K (-1) := by rw [map_neg, map_one]
    rw [hm1, MulChar.inv_apply', ← map_inv₀, hωdef, MulChar.mul_apply,
      MulChar.pow_apply' _ two_ne_zero, normChar_algebraMap P hP, hφ _, hφ _, inv_neg, inv_one]
    have h2 : χ (-1) ^ 2 = 1 := by rw [← map_pow]; simp
    calc χ (-1) ^ P.natDegree * (χ (-1) ^ P.natDegree) ^ 2 * χ (-1) ^ P.natDegree
        = (χ (-1) ^ 2) ^ (2 * P.natDegree) := by ring
      _ = 1 := by rw [h2, one_pow]
  -- the Gauss sums over `F`
  have hg1 : gaussK P ω⁻¹ ψ₀ = gaussF χ⁻¹ ψ₀ (3 * P.natDegree) := by
    unfold gaussK gaussF
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MulChar.inv_apply', ← map_inv₀, hωdef, MulChar.mul_apply,
      MulChar.pow_apply' _ two_ne_zero, normChar_algebraMap P hP, hφ _, ← MulChar.inv_apply']
    ring
  have hg2 : gaussK P φ ψ₀ = gaussF χ ψ₀ P.natDegree := by
    unfold gaussK gaussF
    exact Finset.sum_congr rfl fun t _ => by rw [hφ t]
  rw [hg1] at fe1
  rw [hg2] at fe2
  have hq : (Fintype.card F : ℂ) ^ (2 * P.natDegree) =
      (ω (-1) * (Fintype.card F : ℂ) ^ P.natDegree) *
        (φ⁻¹ (-1) * (Fintype.card F : ℂ) ^ P.natDegree) := by
    rw [show ω (-1) * (Fintype.card F : ℂ) ^ P.natDegree *
        (φ⁻¹ (-1) * (Fintype.card F : ℂ) ^ P.natDegree) =
        (ω (-1) * φ⁻¹ (-1)) * ((Fintype.card F : ℂ) ^ P.natDegree) ^ 2 by ring, hsign, one_mul,
      ← pow_mul, mul_comm]
  rw [hq, ← gs1, ← gs2]
  calc tauK P ω ψ₀ * tauK P ω⁻¹ ψ₀ * (tauK P φ⁻¹ ψ₀ * tauK P φ ψ₀) *
        (charSumK P ω k * charSumK P φ⁻¹ j)
      = tauK P ω ψ₀ * tauK P φ⁻¹ ψ₀ * ((tauK P ω⁻¹ ψ₀ * charSumK P ω k) *
          (tauK P φ ψ₀ * charSumK P φ⁻¹ j)) := by ring
    _ = _ := by rw [fe1, fe2, pow_add]; ring

/-- Collapsing the `y`-sum: `Σ_y [v y⁻¹ = 1] ψ(y) = [v ≠ 0] ψ(v)`. -/
theorem sum_inv_eq_one (ψ₀ : AddChar F ℂ) (v : K) :
    ∑ y : K, (if v * y⁻¹ = 1 then psiK P ψ₀ y else 0) = if v = 0 then 0 else psiK P ψ₀ v := by
  split_ifs with hv
  · refine Finset.sum_eq_zero fun y _ => if_neg ?_
    rw [hv, zero_mul]; exact zero_ne_one
  · rw [Finset.sum_eq_single v]
    · rw [if_pos (mul_inv_cancel₀ hv)]
    · intro y _ hy
      rw [if_neg]
      intro h
      apply hy
      have hy0 : y ≠ 0 := by rintro rfl; rw [inv_zero, mul_zero] at h; exact zero_ne_one h
      field_simp at h
      exact h.symm
    · simp

theorem sum_comm_five {α β γ δ ε : Type*} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (s : Finset α) (f : α → β → γ → δ → ε → ℂ) :
    ∑ a ∈ s, ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e : ε, f a b c d e =
      ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e : ε, ∑ a ∈ s, f a b c d e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]

theorem mul_sum_four {β γ δ ε : Type*} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (x : ℂ) (f : β → γ → δ → ε → ℂ) :
    x * ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e : ε, f b c d e =
      ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e : ε, x * f b c d e := by
  simp only [Finset.mul_sum]

theorem reorder_four {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (H : α → β → γ → δ → ℂ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, H a b c d =
      ∑ c : γ, ∑ b : β, ∑ d : δ, ∑ a : α, H a b c d := by
  calc ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, H a b c d
      = ∑ b : β, ∑ a : α, ∑ c : γ, ∑ d : δ, H a b c d := Finset.sum_comm
    _ = ∑ b : β, ∑ c : γ, ∑ a : α, ∑ d : δ, H a b c d :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ c : γ, ∑ b : β, ∑ a : α, ∑ d : δ, H a b c d := Finset.sum_comm
    _ = ∑ c : γ, ∑ b : β, ∑ d : δ, ∑ a : α, H a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

open Classical in
/-- (L2d) **Inverse Mellin step.** -/
theorem coset_dual_sum (hP : P.Monic) (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) {k1 k2 : ℕ}
    (hk1 : k1 < P.natDegree) (hk2 : k2 < P.natDegree) :
    ((Fintype.card F : ℂ) - 1) * ∑ φ ∈ Finset.univ.filter (RestrictsTo P χ),
        tauK P (normChar P χ * φ ^ 2) ψ₀ * tauK P φ⁻¹ ψ₀ *
          (charSumK P (normChar P χ * φ ^ 2)⁻¹ k2 * charSumK P φ k1) =
      ((Fintype.card F : ℂ) ^ P.natDegree - 1) *
        ∑ c1 : Fin k1 → F, ∑ c2 : Fin k2 → F,
          (normChar P χ)⁻¹ (mk P (monicOf k2 c2)) *
            weilEps P χ ψ₀ (mk P (monicOf k1 c1) * ((mk P (monicOf k2 c2))⁻¹) ^ 2) := by
  have hd : 0 < P.natDegree := hirr.out.natDegree_pos
  have hM2 : ∀ c, mk P (monicOf k2 c) ≠ 0 := fun c => mk_monicOf_ne_zero P hP hk2 c
  have hM1 : ∀ c, mk P (monicOf k1 c) ≠ 0 := fun c => mk_monicOf_ne_zero P hP hk1 c
  -- Step 1: expand the product for each `φ`, in the order `z, y, c2, c1`
  have step1 : ∀ φ : MulChar K ℂ,
      tauK P (normChar P χ * φ ^ 2) ψ₀ * tauK P φ⁻¹ ψ₀ *
          (charSumK P (normChar P χ * φ ^ 2)⁻¹ k2 * charSumK P φ k1) =
        ∑ z : K, ∑ y : K, ∑ c2 : Fin k2 → F, ∑ c1 : Fin k1 → F,
          normChar P χ z * (normChar P χ)⁻¹ (mk P (monicOf k2 c2)) * psiK P ψ₀ z *
            psiK P ψ₀ y *
            φ (z ^ 2 * y⁻¹ * ((mk P (monicOf k2 c2))⁻¹) ^ 2 * mk P (monicOf k1 c1)) := by
    intro φ
    rw [tauK_eq, tauK_eq]
    unfold charSumK
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [MulChar.mul_apply, MulChar.pow_apply' _ two_ne_zero, MulChar.inv_apply' φ,
      MulChar.inv_apply' (normChar P χ * φ ^ 2), MulChar.mul_apply,
      MulChar.pow_apply' _ two_ne_zero, MulChar.inv_apply' (normChar P χ)]
    simp only [map_mul, map_pow]
    ring
  -- Step 2: the coset sum, term by term
  have step2 : ∀ (z y : K) (c2 : Fin k2 → F) (c1 : Fin k1 → F),
      ((Fintype.card F : ℂ) - 1) * ∑ φ ∈ Finset.univ.filter (RestrictsTo P χ),
        normChar P χ z * (normChar P χ)⁻¹ (mk P (monicOf k2 c2)) * psiK P ψ₀ z *
          psiK P ψ₀ y *
          φ (z ^ 2 * y⁻¹ * ((mk P (monicOf k2 c2))⁻¹) ^ 2 * mk P (monicOf k1 c1)) =
      ((Fintype.card F : ℂ) ^ P.natDegree - 1) *
        ∑ t : F, normChar P χ z * (normChar P χ)⁻¹ (mk P (monicOf k2 c2)) * psiK P ψ₀ z *
          (χ⁻¹ t ^ P.natDegree *
            (if (algebraMap F K t * z ^ 2 * ((mk P (monicOf k2 c2))⁻¹) ^ 2 *
                mk P (monicOf k1 c1)) * y⁻¹ = 1 then psiK P ψ₀ y else 0)) := by
    intro z y c2 c1
    rw [← Finset.mul_sum, mul_left_comm, sum_coset P hP χ, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : algebraMap F K t * (z ^ 2 * y⁻¹ * ((mk P (monicOf k2 c2))⁻¹) ^ 2 *
        mk P (monicOf k1 c1)) = (algebraMap F K t * z ^ 2 * ((mk P (monicOf k2 c2))⁻¹) ^ 2 *
        mk P (monicOf k1 c1)) * y⁻¹ := by ring
    rw [this]
    split_ifs <;> ring
  -- Step 3: collapse `y`
  have step3 : ∀ (z : K) (c2 : Fin k2 → F) (c1 : Fin k1 → F),
      ∑ y : K, ∑ t : F, normChar P χ z * (normChar P χ)⁻¹ (mk P (monicOf k2 c2)) *
          psiK P ψ₀ z *
          (χ⁻¹ t ^ P.natDegree *
            (if (algebraMap F K t * z ^ 2 * ((mk P (monicOf k2 c2))⁻¹) ^ 2 *
                mk P (monicOf k1 c1)) * y⁻¹ = 1 then psiK P ψ₀ y else 0)) =
      ∑ t : F, (normChar P χ)⁻¹ (mk P (monicOf k2 c2)) * (χ⁻¹ t ^ P.natDegree *
        (normChar P χ z * psiK P ψ₀ (algebraMap F K t * (mk P (monicOf k1 c1) *
          ((mk P (monicOf k2 c2))⁻¹) ^ 2) * z ^ 2 + z))) := by
    intro z c2 c1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [← Finset.mul_sum]
    rw [sum_inv_eq_one P ψ₀]
    split_ifs with hv
    · have : t = 0 ∨ z = 0 := by
        have h2 := hv
        simp only [mul_eq_zero, pow_eq_zero_iff two_ne_zero, inv_eq_zero, hM2 c2, hM1 c1,
          or_false, FaithfulSMul.algebraMap_eq_zero_iff] at h2
        exact h2
      rcases this with rfl | rfl
      · rw [MulChar.map_zero, zero_pow hd.ne']; ring
      · rw [MulChar.map_zero]; ring
    · rw [show algebraMap F K t * (mk P (monicOf k1 c1) * ((mk P (monicOf k2 c2))⁻¹) ^ 2) *
          z ^ 2 + z = z + algebraMap F K t * z ^ 2 * ((mk P (monicOf k2 c2))⁻¹) ^ 2 *
          mk P (monicOf k1 c1) by ring, psiK_add]
      ring
  -- assemble
  rw [Finset.sum_congr rfl fun φ _ => step1 φ, sum_comm_five, mul_sum_four]
  simp only [step2]
  rw [← mul_sum_four]
  congr 1
  -- move `y` innermost, then collapse
  have reorder : ∀ z : K,
      ∑ y : K, ∑ c2 : Fin k2 → F, ∑ c1 : Fin k1 → F, ∑ t : F,
        normChar P χ z * (normChar P χ)⁻¹ (mk P (monicOf k2 c2)) * psiK P ψ₀ z *
          (χ⁻¹ t ^ P.natDegree *
            (if (algebraMap F K t * z ^ 2 * ((mk P (monicOf k2 c2))⁻¹) ^ 2 *
                mk P (monicOf k1 c1)) * y⁻¹ = 1 then psiK P ψ₀ y else 0)) =
      ∑ c2 : Fin k2 → F, ∑ c1 : Fin k1 → F, ∑ t : F,
        (normChar P χ)⁻¹ (mk P (monicOf k2 c2)) * (χ⁻¹ t ^ P.natDegree *
          (normChar P χ z * psiK P ψ₀ (algebraMap F K t * (mk P (monicOf k1 c1) *
            ((mk P (monicOf k2 c2))⁻¹) ^ 2) * z ^ 2 + z))) := by
    intro z
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    exact step3 z c2 c1
  simp_rw [reorder]
  -- `Σ_z Σ_c2 Σ_c1 Σ_t` into `Σ_c1 Σ_c2 Σ_t Σ_z`
  refine (reorder_four _).trans ?_
  refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
  unfold weilEps weilK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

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
  have hd : 0 < P.natDegree := hirr.out.natDegree_pos
  have hq1 : (Fintype.card F : ℂ) ^ P.natDegree - 1 ≠ 0 := by
    rw [sub_ne_zero]
    have h2 : 1 < Fintype.card F := Fintype.one_lt_card
    have : 1 < Fintype.card F ^ P.natDegree := Nat.one_lt_pow hd.ne' h2
    exact_mod_cast this.ne'
  have hL1 := level_mellin P hP χ (k := k) (j := j) (by omega) (by omega)
  have hL2d := coset_dual_sum P hP χ ψ₀ (k1 := k1) (k2 := k2) (by omega) (by omega)
  apply mul_left_cancel₀ hq1
  calc ((Fintype.card F : ℂ) ^ P.natDegree - 1) *
        ((Fintype.card F : ℂ) ^ (2 * P.natDegree) * level χ P k j)
      = (Fintype.card F : ℂ) ^ (2 * P.natDegree) *
          (((Fintype.card F : ℂ) ^ P.natDegree - 1) * level χ P k j) := by ring
    _ = (Fintype.card F : ℂ) ^ (2 * P.natDegree) * (((Fintype.card F : ℂ) - 1) *
          ∑ φ ∈ Finset.univ.filter (RestrictsTo P χ),
            charSumK P (normChar P χ * φ ^ 2) k * charSumK P φ⁻¹ j) := by rw [hL1]
    _ = ((Fintype.card F : ℂ) - 1) * ∑ φ ∈ Finset.univ.filter (RestrictsTo P χ),
          (Fintype.card F : ℂ) ^ (2 * P.natDegree) *
            (charSumK P (normChar P χ * φ ^ 2) k * charSumK P φ⁻¹ j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun φ _ => by ring
    _ = ((Fintype.card F : ℂ) - 1) * ∑ φ ∈ Finset.univ.filter (RestrictsTo P χ),
          (Fintype.card F : ℂ) ^ (k + j) *
            (gaussF χ⁻¹ ψ₀ (3 * P.natDegree) * gaussF χ ψ₀ P.natDegree) *
            (tauK P (normChar P χ * φ ^ 2) ψ₀ * tauK P φ⁻¹ ψ₀ *
              (charSumK P (normChar P χ * φ ^ 2)⁻¹ k2 * charSumK P φ k1)) := by
        congr 1
        refine Finset.sum_congr rfl fun φ hφ => ?_
        exact mellin_factor_dual P hP χ hψ hs0 hs1 hs3 hk hj φ (Finset.mem_filter.mp hφ).2
    _ = (Fintype.card F : ℂ) ^ (k + j) *
          (gaussF χ⁻¹ ψ₀ (3 * P.natDegree) * gaussF χ ψ₀ P.natDegree) *
          (((Fintype.card F : ℂ) - 1) * ∑ φ ∈ Finset.univ.filter (RestrictsTo P χ),
            tauK P (normChar P χ * φ ^ 2) ψ₀ * tauK P φ⁻¹ ψ₀ *
              (charSumK P (normChar P χ * φ ^ 2)⁻¹ k2 * charSumK P φ k1)) := by
        rw [← Finset.mul_sum]; ring
    _ = _ := by rw [hL2d]; ring

/-- Lemma FF1 on `F_P`: `W(b; P) = χ_P(D) Wgeo(b D)`. -/
theorem weilK_eq_geo (χ : MulChar F ℂ) (ψ₀ : AddChar F ℂ) (b : K) :
    weilK P χ ψ₀ b = normChar P χ (aeval (root P) (derivative P)) *
      weilGeo χ ψ₀ P (b * aeval (root P) (derivative P)) := by
  set D := aeval (root P) (derivative P)
  have hD : D ≠ 0 := derivative_root_ne_zero P
  unfold weilK weilGeo psiK
  rw [Finset.mul_sum]
  refine (Fintype.sum_bijective (D * ·) (mulLeft_bijective₀ D hD) _ _ fun w => ?_).symm
  have h : (b * (D * w) ^ 2 + D * w) / D = b * D * w ^ 2 + w := by field_simp
  rw [map_mul, h]
  have e : ∀ x : K, normChar P χ x = χ (Algebra.norm F x) := fun _ => rfl
  rw [e, e]
  ring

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
  rw [level_duality P hP χ hψ hs0 hs1 hs3 hk hj]
  rw [mul_assoc ((Fintype.card F : ℂ) ^ (k + j) *
    (gaussF χ⁻¹ ψ₀ (3 * P.natDegree) * gaussF χ ψ₀ P.natDegree))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c2 _ => ?_
  unfold weilEps
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [weilK_eq_geo]
  ring_nf

end Duality

end FFOrthogonality
