module

public import FFOrthogonality.GeneralFE

@[expose] public section

/-!
# (L1) The Mellin form of the levels

Characters `φ` of `F_P^×` with `φ|_{F^×} = ε` (where `ε(t) = χ(t)^d`) form a coset of size
`(q^d - 1)/(q - 1)`. Orthogonality over that coset gives

`(q^d - 1) L_{k,j}(P) = (q - 1) Σ_{φ|_{F^×} = ε} a_k(χ_P φ^2) a_j(φ⁻¹)`.
-/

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

theorem normChar_mk (χ : MulChar F ℂ) (g : F[X]) : normChar P χ (mk P g) = chiP χ P g := rfl

theorem card_adjoinRoot (hP : P.Monic) : Fintype.card K = Fintype.card F ^ P.natDegree := by
  rw [Module.card_fintype (rootBasis P hP), Fintype.card_fin]

/-- Orthogonality over all characters of `F_P^×`. -/
theorem sum_mulChar_K (hP : P.Monic) (a : K) :
    ∑ φ : MulChar K ℂ, φ a = if a = 1 then ((Fintype.card F : ℂ) ^ P.natDegree - 1) else 0 := by
  have : NeZero (Monoid.exponent Kˣ : ℂ) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  split_ifs with ha
  · subst ha
    simp only [MulChar.map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h1 := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units,
      card_adjoinRoot P hP] at h1
    rw [h1, Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos), Nat.cast_pow, Nat.cast_one]
  · obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity K ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' ↦ rfl

/-- The restriction condition `φ|_{F^×} = ε`. -/
def RestrictsTo (χ : MulChar F ℂ) (φ : MulChar K ℂ) : Prop :=
  ∀ t : F, φ (algebraMap F K t) = χ t ^ P.natDegree

open Classical in
/-- The indicator of the restriction condition, as a sum over `F`. -/
theorem sum_restrict (hP : P.Monic) (χ : MulChar F ℂ) (φ : MulChar K ℂ) :
    ∑ t : F, φ (algebraMap F K t) * χ⁻¹ t ^ P.natDegree =
      if RestrictsTo P χ φ then ((Fintype.card F : ℂ) - 1) else 0 := by
  have hd : 0 < P.natDegree := hirr.out.natDegree_pos
  split_ifs with h
  · have : ∀ t : F, φ (algebraMap F K t) * χ⁻¹ t ^ P.natDegree = if t = 0 then 0 else 1 := by
      intro t
      split_ifs with ht
      · subst ht; rw [map_zero, MulChar.map_zero, zero_mul]
      · rw [h t, ← mul_pow, MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ ht,
          MulChar.map_one, one_pow]
    simp_rw [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_ne' Finset.univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · unfold RestrictsTo at h
    push Not at h
    obtain ⟨t₀, ht₀⟩ := h
    have ht₀0 : t₀ ≠ 0 := by
      rintro rfl; rw [map_zero, MulChar.map_zero, MulChar.map_zero, zero_pow hd.ne'] at ht₀
      exact ht₀ rfl
    set z := φ (algebraMap F K t₀) * χ⁻¹ t₀ ^ P.natDegree
    have hz : z ≠ 1 := by
      intro hz
      apply ht₀
      have h1 : χ⁻¹ t₀ * χ t₀ = 1 := by
        rw [MulChar.inv_apply', ← map_mul, inv_mul_cancel₀ ht₀0, MulChar.map_one]
      calc φ (algebraMap F K t₀) = z * χ t₀ ^ P.natDegree := by
            rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
        _ = χ t₀ ^ P.natDegree := by rw [hz, one_mul]
    refine eq_zero_of_eq_mul' ?_ hz
    rw [Finset.mul_sum]
    symm
    refine Fintype.sum_bijective (t₀ * ·) (mulLeft_bijective₀ t₀ ht₀0) _ _ fun t => ?_
    simp only [z, map_mul, mul_pow]
    ring

open Classical in
/-- **Coset orthogonality.** `(q-1) Σ_{φ|=ε} φ(u) = (q^d-1) Σ_t [t u = 1] χ⁻¹(t)^d`. -/
theorem sum_coset (hP : P.Monic) (χ : MulChar F ℂ) (u : K) :
    ((Fintype.card F : ℂ) - 1) *
        ∑ φ ∈ Finset.univ.filter (RestrictsTo P χ), φ u =
      ((Fintype.card F : ℂ) ^ P.natDegree - 1) *
        ∑ t : F, if algebraMap F K t * u = 1 then χ⁻¹ t ^ P.natDegree else 0 := by
  rw [Finset.sum_filter, Finset.mul_sum]
  have : ∀ φ : MulChar K ℂ, ((Fintype.card F : ℂ) - 1) * (if RestrictsTo P χ φ then φ u else 0) =
      ∑ t : F, χ⁻¹ t ^ P.natDegree * φ (algebraMap F K t * u) := by
    intro φ
    have hsum : ∑ t : F, χ⁻¹ t ^ P.natDegree * φ (algebraMap F K t * u) =
        (∑ t : F, φ (algebraMap F K t) * χ⁻¹ t ^ P.natDegree) * φ u := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul]; ring
    rw [hsum, sum_restrict P hP χ φ]
    split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, sum_mulChar_K P hP]
  split_ifs <;> ring

theorem eq_of_mk_eq (hP : P.Monic) {g g' : F[X]} (hg : g.degree < P.degree)
    (hg' : g'.degree < P.degree) (h : mk P g = mk P g') : g = g' := by
  rw [AdjoinRoot.mk_eq_mk] at h
  by_contra hne
  have hne' : g - g' ≠ 0 := sub_ne_zero.mpr hne
  have h1 := natDegree_le_of_dvd h hne'
  have h2 : (g - g').degree < P.degree := lt_of_le_of_lt (degree_sub_le _ _) (max_lt hg hg')
  rw [degree_eq_natDegree hne', degree_eq_natDegree hP.ne_zero] at h2
  exact absurd (by exact_mod_cast h2) (not_lt.mpr h1)

theorem mk_monicOf_ne_zero (hP : P.Monic) {j : ℕ} (hj : j < P.natDegree) (c : Fin j → F) :
    mk P (monicOf j c) ≠ 0 := by
  intro h
  rw [AdjoinRoot.mk_eq_zero] at h
  have := natDegree_le_of_dvd h (monicOf_monic j c).ne_zero
  rw [natDegree_monicOf] at this; omega

theorem degree_monicOf_lt (hP : P.Monic) {j : ℕ} (hj : j < P.natDegree) (c : Fin j → F) :
    (monicOf j c).degree < P.degree := by
  rw [degree_eq_natDegree (monicOf_monic j c).ne_zero, degree_eq_natDegree hP.ne_zero,
    natDegree_monicOf]
  exact_mod_cast hj

/-- The core count: for `r` reduced and `j < d`,
`Σ_{m monic, deg m = j} Σ_t [t r = m] χ⁻¹(t)^d = [r ≠ 0, deg r = j] ε(lc r)`. -/
theorem core_count (hP : P.Monic) (χ : MulChar F ℂ) {r : F[X]} (hr : r.degree < P.degree)
    {j : ℕ} (hj : j < P.natDegree) :
    ∑ c : Fin j → F, ∑ t : F,
        (if algebraMap F K t * (mk P r * (mk P (monicOf j c))⁻¹) = 1 then
          χ⁻¹ t ^ P.natDegree else 0) =
      if r ≠ 0 ∧ r.natDegree = j then χ r.leadingCoeff ^ P.natDegree else 0 := by
  -- the condition is `C t * r = monicOf j c`
  have hcond : ∀ (t : F) (c : Fin j → F),
      (algebraMap F K t * (mk P r * (mk P (monicOf j c))⁻¹) = 1) ↔ C t * r = monicOf j c := by
    intro t c
    have hm := mk_monicOf_ne_zero P hP hj c
    rw [← mul_assoc, mul_inv_eq_one₀ hm, AdjoinRoot.algebraMap_eq, ← mk_C, ← map_mul]
    constructor
    · intro h
      have hdeg : (C t * r).degree < P.degree := by
        by_cases ht : t = 0
        · rw [ht, C_0, zero_mul, degree_zero]
          exact bot_lt_iff_ne_bot.mpr (fun h' => hP.ne_zero (degree_eq_bot.mp h'))
        · rw [degree_C_mul ht]; exact hr
      exact eq_of_mk_eq P hP hdeg (degree_monicOf_lt P hP hj c) h
    · intro h; rw [h]
  simp_rw [hcond]
  rw [Finset.sum_comm]
  -- for fixed `t`, at most one `c` works
  have hinner : ∀ t : F, (∑ c : Fin j → F, if C t * r = monicOf j c then
      χ⁻¹ t ^ P.natDegree else 0) =
      if (C t * r).Monic ∧ (C t * r).natDegree = j then χ⁻¹ t ^ P.natDegree else 0 := by
    intro t
    split_ifs with hQ
    · rw [Finset.sum_eq_single (fun i : Fin j => (C t * r).coeff i)]
      · rw [if_pos (eq_monicOf hQ.1 hQ.2)]
      · intro c _ hc
        rw [if_neg]
        intro h
        apply hc
        funext i
        rw [h, coeff_monicOf]
      · simp
    · refine Finset.sum_eq_zero fun c _ => if_neg ?_
      intro h
      exact hQ ⟨h ▸ monicOf_monic j c, h ▸ natDegree_monicOf j c⟩
  simp_rw [hinner]
  by_cases hr0 : r ≠ 0 ∧ r.natDegree = j
  · rw [if_pos hr0, Finset.sum_eq_single r.leadingCoeff⁻¹]
    · have hlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr0.1
      rw [if_pos]
      · rw [MulChar.inv_apply', inv_inv]
      · refine ⟨?_, ?_⟩
        · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
        · rw [natDegree_C_mul (inv_ne_zero hlc), hr0.2]
    · intro t _ ht
      rw [if_neg]
      rintro ⟨hmon, -⟩
      apply ht
      rw [Monic, leadingCoeff_mul, leadingCoeff_C] at hmon
      exact eq_inv_of_mul_eq_one_left hmon
    · simp
  · rw [if_neg hr0]
    refine Finset.sum_eq_zero fun t _ => if_neg ?_
    rintro ⟨hmon, hdeg⟩
    apply hr0
    have ht : t ≠ 0 := by
      rintro rfl; rw [C_0, zero_mul] at hmon; exact hmon.ne_zero rfl
    refine ⟨fun h => by rw [h, mul_zero] at hmon; exact hmon.ne_zero rfl, ?_⟩
    rw [natDegree_C_mul ht] at hdeg; exact hdeg

open Classical in
/-- **(L1) Mellin form.** For `k, j < d`:
`(q^d - 1) L_{k,j}(P) = (q - 1) Σ_{φ|_{F^×} = ε} a_k(χ_P φ^2) a_j(φ⁻¹)`. -/
theorem level_mellin (hP : P.Monic) (χ : MulChar F ℂ) {k j : ℕ} (hk : k < P.natDegree)
    (hj : j < P.natDegree) :
    ((Fintype.card F : ℂ) ^ P.natDegree - 1) * level χ P k j =
      ((Fintype.card F : ℂ) - 1) * ∑ φ ∈ Finset.univ.filter (RestrictsTo P χ),
        charSumK P (normChar P χ * φ ^ 2) k * charSumK P φ⁻¹ j := by
  set u : (Fin k → F) → (Fin j → F) → K := fun c c' =>
    mk P (monicOf k c ^ 2 %ₘ P) * (mk P (monicOf j c'))⁻¹ with hu
  have hmk : ∀ g : F[X], mk P (g %ₘ P) = mk P g := fun g => by
    rw [← AdjoinRoot.modByMonicHom_mk hP]; exact AdjoinRoot.mk_leftInverse hP _
  have step1 : ∀ φ : MulChar K ℂ,
      charSumK P (normChar P χ * φ ^ 2) k * charSumK P φ⁻¹ j =
        ∑ c : Fin k → F, ∑ c' : Fin j → F, chiP χ P (monicOf k c) * φ (u c c') := by
    intro φ
    unfold charSumK
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    simp only [hu]
    rw [MulChar.mul_apply, normChar_mk, MulChar.inv_apply', map_mul, hmk, map_pow, map_pow,
      MulChar.pow_apply' φ two_ne_zero]
    ring
  simp_rw [step1]
  rw [Finset.sum_comm, Finset.mul_sum]
  have step2 : ∀ c : Fin k → F,
      ((Fintype.card F : ℂ) - 1) * ∑ φ ∈ Finset.univ.filter (RestrictsTo P χ),
        ∑ c' : Fin j → F, chiP χ P (monicOf k c) * φ (u c c') =
      chiP χ P (monicOf k c) * ((Fintype.card F : ℂ) ^ P.natDegree - 1) *
        ∑ c' : Fin j → F, ∑ t : F,
          (if algebraMap F K t * u c c' = 1 then χ⁻¹ t ^ P.natDegree else 0) := by
    intro c
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.mul_sum, mul_left_comm, sum_coset P hP χ]
    ring
  simp_rw [step2]
  unfold level
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hr : (monicOf k c ^ 2 %ₘ P).degree < P.degree := degree_modByMonic_lt _ hP
  simp only [hu]
  rw [core_count P hP χ hr hj]
  split_ifs <;> ring

end Mellin

end FFOrthogonality
