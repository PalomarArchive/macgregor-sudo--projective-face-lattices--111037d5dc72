module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.Basic

/-!
# Injective second-order symbols

Let `V`, `W`, `G` be finite-dimensional real inner product spaces and
`A : (V →L V →L W) →L G` a linear map on `W`-valued bilinear forms on `V`. Its symbol at a
covector `ξ` is `c ↦ A (ξ ⊗ ξ ⊗ c)`; the symbol is injective when this map is injective for every
nonzero `ξ`. By compactness of the unit spheres an injective symbol has a uniform lower bound
`m ‖ξ‖² ‖c‖ ≤ ‖A (ξ ⊗ ξ ⊗ c)‖`, and splitting into real and imaginary parts gives the same bound
for complex amplitudes `c`, written in orthonormal coordinates. This is the algebraic half of the
`L²` estimate for injectively elliptic operators with constant coefficients; see
J. Van Schaftingen, *Injective ellipticity, cancelling operators, and endpoint
Gagliardo–Nirenberg–Sobolev inequalities for vector fields*, Section 5.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace ProjectiveFaces.Plancherel

variable {V W G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The rank-one symmetric bilinear form `(u, v) ↦ ⟪ξ,u⟫ ⟪ξ,v⟫ c`, i.e. `ξ ⊗ ξ ⊗ c`. -/
def rankOne (ξ : V) (c : W) : V →L[ℝ] V →L[ℝ] W :=
  ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] W) (innerSL ℝ ξ)
    (ContinuousLinearMap.smulRightL ℝ V W (innerSL ℝ ξ) c)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem rankOne_eq (ξ : V) (c : W) :
    rankOne ξ c = (innerSL ℝ ξ).smulRight ((innerSL ℝ ξ).smulRight c) := rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
@[simp] theorem rankOne_apply (ξ : V) (c : W) (u v : V) :
    rankOne ξ c u v = (⟪ξ, u⟫ * ⟪ξ, v⟫) • c := by
  simp [rankOne_eq, smul_smul]

omit [FiniteDimensional ℝ W] in
theorem continuous_rankOne : Continuous fun p : V × W => rankOne p.1 p.2 := by
  refine continuous_clm_apply.2 fun u => continuous_clm_apply.2 fun v => ?_
  simp only [rankOne_apply]
  fun_prop

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem rankOne_smul (s t : ℝ) (ξ : V) (c : W) :
    rankOne (s • ξ) (t • c) = (s ^ 2 * t) • rankOne ξ c := by
  ext u v
  simp only [rankOne_apply, smul_apply, inner_smul_left, smul_smul,
    RCLike.conj_to_real]
  congr 1
  ring

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem rankOne_sum {κ : Type*} [Fintype κ] (ξ : V) (p : κ → ℝ) (c : κ → W) :
    rankOne ξ (∑ i, p i • c i) = ∑ i, p i • rankOne ξ (c i) := by
  ext u v
  simp [Finset.smul_sum, smul_smul, mul_comm]

omit [FiniteDimensional ℝ G] in
/-- **Uniform lower bound for an injective symbol.** If `c ↦ A (ξ ⊗ ξ ⊗ c)` is injective for every
nonzero covector `ξ`, then `m ‖ξ‖² ‖c‖ ≤ ‖A (ξ ⊗ ξ ⊗ c)‖` for some `m > 0`. -/
theorem symbol_lower_bound (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G)
    (hA : ∀ ξ : V →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Injective fun c : W => A (ξ.smulRight (ξ.smulRight c))) :
    ∃ m : ℝ, 0 < m ∧ ∀ (ξ : V) (c : W), m * (‖ξ‖ ^ 2 * ‖c‖) ≤ ‖A (rankOne ξ c)‖ := by
  have hpos : ∀ (ξ : V) (c : W), ξ ≠ 0 → c ≠ 0 → 0 < ‖A (rankOne ξ c)‖ := by
    intro ξ c hξ hc
    rw [norm_pos_iff]
    intro h0
    have hξ' : innerSL ℝ ξ ≠ 0 := by
      intro h; apply hξ
      have := congrArg (fun L => L ξ) h
      simpa using this
    have := hA _ hξ' (a₁ := c) (a₂ := 0) (by simpa [← rankOne_eq] using h0)
    exact hc this
  set S : Set (V × W) := Metric.sphere (0 : V) 1 ×ˢ Metric.sphere (0 : W) 1
  by_cases hS : S.Nonempty
  · have hSc : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
    have hcont : ContinuousOn (fun p : V × W => ‖A (rankOne p.1 p.2)‖) S :=
      (A.continuous.comp continuous_rankOne).norm.continuousOn
    obtain ⟨p, hpS, hmin⟩ := hSc.exists_isMinOn hS hcont
    have hp1 : ‖p.1‖ = 1 := by simpa using hpS.1
    have hp2 : ‖p.2‖ = 1 := by simpa using hpS.2
    refine ⟨‖A (rankOne p.1 p.2)‖, hpos _ _ (by rw [← norm_ne_zero_iff, hp1]; norm_num)
      (by rw [← norm_ne_zero_iff, hp2]; norm_num), fun ξ c => ?_⟩
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hmem : (‖ξ‖⁻¹ • ξ, ‖c‖⁻¹ • c) ∈ S := by
      refine ⟨?_, ?_⟩ <;> simp [norm_smul, hξn.ne', hcn.ne']
    have h1 : ‖A (rankOne p.1 p.2)‖ ≤ ‖A (rankOne (‖ξ‖⁻¹ • ξ) (‖c‖⁻¹ • c))‖ := by
      have := isMinOn_iff.1 hmin _ hmem
      exact this
    have heq : rankOne ξ c = (‖ξ‖ ^ 2 * ‖c‖) • rankOne (‖ξ‖⁻¹ • ξ) (‖c‖⁻¹ • c) := by
      rw [rankOne_smul, smul_smul]
      conv_lhs => rw [← one_smul ℝ (rankOne ξ c)]
      congr 1
      field_simp
    rw [heq, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [h1, mul_nonneg (sq_nonneg ‖ξ‖) (norm_nonneg c)]
  · refine ⟨1, one_pos, fun ξ c => ?_⟩
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    exact absurd ⟨(‖ξ‖⁻¹ • ξ, ‖c‖⁻¹ • c), by
      refine ⟨?_, ?_⟩ <;> simp [norm_smul, norm_ne_zero_iff.2 hξ, norm_ne_zero_iff.2 hc]⟩ hS

section Coordinates

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

omit [FiniteDimensional ℝ W] in
/-- Norm of a vector from its coordinates in an orthonormal basis. -/
theorem norm_sq_sum_smul (b : OrthonormalBasis κ ℝ W) (r : κ → ℝ) :
    ‖∑ c, r c • b c‖ ^ 2 = ∑ c, r c ^ 2 := by
  rw [← b.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  classical
  rw [inner_sum]
  simp only [inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Real.norm_eq_abs, sq_abs]

omit [FiniteDimensional ℝ G] in
/-- Parseval's identity in a real orthonormal basis. -/
theorem sum_inner_sq (g : OrthonormalBasis δ ℝ G) (y : G) :
    ∑ d, ⟪g d, y⟫ ^ 2 = ‖y‖ ^ 2 := by
  rw [← g.sum_sq_norm_inner_right]
  simp [Real.norm_eq_abs, sq_abs]

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ G] in
/-- The symbol applied to a combination of basis vectors. -/
theorem sum_inner_symbol (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G) (b : OrthonormalBasis κ ℝ W)
    (y : G) (ξ : V) (r : κ → ℝ) :
    ∑ c, ⟪y, A (rankOne ξ (b c))⟫ * r c = ⟪y, A (rankOne ξ (∑ c, r c • b c))⟫ := by
  rw [rankOne_sum, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

/-- **Complexified symbol bound.** With `m` from `symbol_lower_bound` and orthonormal bases
`b` of `W` and `g` of `G`, every complex amplitude vector `Φ` satisfies
`m² ‖ξ‖⁴ ∑ |Φ_c|² ≤ ∑_d |∑_c ⟪g_d, A (ξ ⊗ ξ ⊗ b_c)⟫ Φ_c|²`; the real and imaginary parts are
bounded separately. -/
theorem complex_symbol_bound (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G) {m : ℝ}
    (hbound : ∀ (ξ : V) (c : W), m * (‖ξ‖ ^ 2 * ‖c‖) ≤ ‖A (rankOne ξ c)‖) (hm : 0 ≤ m)
    (b : OrthonormalBasis κ ℝ W) (g : OrthonormalBasis δ ℝ G) (ξ : V) (Φ : κ → ℂ) :
    m ^ 2 * (‖ξ‖ ^ 4 * ∑ c, ‖Φ c‖ ^ 2) ≤
      ∑ d, ‖∑ c, ((⟪g d, A (rankOne ξ (b c))⟫ : ℝ) : ℂ) * Φ c‖ ^ 2 := by
  set P : W := ∑ c, (Φ c).re • b c
  set Q : W := ∑ c, (Φ c).im • b c
  have hterm : ∀ d, ‖∑ c, ((⟪g d, A (rankOne ξ (b c))⟫ : ℝ) : ℂ) * Φ c‖ ^ 2 =
      ⟪g d, A (rankOne ξ P)⟫ ^ 2 + ⟪g d, A (rankOne ξ Q)⟫ ^ 2 := by
    intro d
    rw [← sum_inner_symbol, ← sum_inner_symbol, Complex.sq_norm, Complex.normSq_apply,
      Complex.re_sum, Complex.im_sum]
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, sum_inner_sq, sum_inner_sq]
  have hΦ : ∑ c, ‖Φ c‖ ^ 2 = ‖P‖ ^ 2 + ‖Q‖ ^ 2 := by
    rw [norm_sq_sum_smul, norm_sq_sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hΦ]
  have hP := hbound ξ P
  have hQ := hbound ξ Q
  have hP2 : (m * (‖ξ‖ ^ 2 * ‖P‖)) ^ 2 ≤ ‖A (rankOne ξ P)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hP 2
  have hQ2 : (m * (‖ξ‖ ^ 2 * ‖Q‖)) ^ 2 ≤ ‖A (rankOne ξ Q)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hQ 2
  nlinarith [hP2, hQ2]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A bilinear form is the sum of its coordinates times the elementary forms
`(u, v) ↦ ⟪e_a, u⟫ ⟪e_a', v⟫ b_c`. -/
theorem bilinear_expand (e : OrthonormalBasis ι ℝ V) (b : OrthonormalBasis κ ℝ W)
    (B : V →L[ℝ] V →L[ℝ] W) :
    B = ∑ a, ∑ a', ∑ c, ⟪b c, B (e a) (e a')⟫ •
      (innerSL ℝ (e a)).smulRight ((innerSL ℝ (e a')).smulRight (b c)) := by
  ext u v
  conv_lhs => rw [← e.sum_repr' u, ← e.sum_repr' v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (a : ι) _ => ?_
  refine Finset.sum_congr rfl fun (a' : ι) _ => ?_
  conv_lhs => rw [← b.sum_repr' (B (e a) (e a'))]
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [smul_smul]
  congr 1
  ring

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The rank-one form `ξ ⊗ ξ ⊗ b_c` in the elementary forms. -/
theorem rankOne_expand (e : OrthonormalBasis ι ℝ V) (b : OrthonormalBasis κ ℝ W) (ξ : V)
    (c : κ) :
    rankOne ξ (b c) = ∑ a, ∑ a', (⟪e a, ξ⟫ * ⟪e a', ξ⟫) •
      (innerSL ℝ (e a)).smulRight ((innerSL ℝ (e a')).smulRight (b c)) := by
  ext u v
  simp only [rankOne_apply, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, ← Finset.sum_smul]
  congr 1
  have h1 := e.sum_inner_mul_inner ξ u
  have h2 := e.sum_inner_mul_inner ξ v
  rw [← h1, ← h2, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [real_inner_comm ξ (e a), real_inner_comm ξ (e a')]
  ring

omit [FiniteDimensional ℝ V] in
/-- The operator norm is at most the sum of the norms on an orthonormal basis. -/
theorem opNorm_le_sum_basis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : OrthonormalBasis ι ℝ V) (T : V →L[ℝ] X) : ‖T‖ ≤ ∑ a, ‖T (e a)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun a _ => norm_nonneg _) fun u => ?_
  conv_lhs => rw [← e.sum_repr' u]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖⟪e a, u⟫‖ ≤ ‖e a‖ * ‖u‖ := by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
    _ = ‖u‖ := by rw [e.norm_eq_one, one_mul]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The operator norm of a bilinear form is controlled by its coordinates. -/
theorem norm_sq_le_card_sq_mul_sum (e : OrthonormalBasis ι ℝ V) (b : OrthonormalBasis κ ℝ W)
    (B : V →L[ℝ] V →L[ℝ] W) :
    ‖B‖ ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * ∑ a, ∑ a', ∑ c, ⟪b c, B (e a) (e a')⟫ ^ 2 := by
  have h1 : ‖B‖ ≤ ∑ a, ∑ a', ‖B (e a) (e a')‖ :=
    (opNorm_le_sum_basis e B).trans (Finset.sum_le_sum fun a _ => opNorm_le_sum_basis e _)
  have h2 : ‖B‖ ^ 2 ≤ (∑ a, ∑ a', ‖B (e a) (e a')‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hc : (0 : ℝ) ≤ Fintype.card ι := by positivity
  calc ‖B‖ ^ 2 ≤ (∑ a, ∑ a', ‖B (e a) (e a')‖) ^ 2 := h2
    _ ≤ (Fintype.card ι : ℝ) * ∑ a, (∑ a', ‖B (e a) (e a')‖) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun a => ∑ a', ‖B (e a) (e a')‖)
    _ ≤ (Fintype.card ι : ℝ) * ∑ a, ((Fintype.card ι : ℝ) * ∑ a', ‖B (e a) (e a')‖ ^ 2) := by
      gcongr with a
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun a' => ‖B (e a) (e a')‖)
    _ = (Fintype.card ι : ℝ) ^ 2 * ∑ a, ∑ a', ∑ c, ⟪b c, B (e a) (e a')⟫ ^ 2 := by
      simp_rw [sum_inner_sq b, ← Finset.mul_sum]
      ring

end Coordinates

end ProjectiveFaces.Plancherel
