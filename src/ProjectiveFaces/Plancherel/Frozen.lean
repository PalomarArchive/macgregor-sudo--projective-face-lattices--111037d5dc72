module

public import ProjectiveFaces.Plancherel.Hessian
public import ProjectiveFaces.Plancherel.Symbol

/-!
# The `L²` Hessian estimate for an injective constant-coefficient symbol

Let `V`, `W`, `G` be finite-dimensional real inner product spaces and
`A : (V →L V →L W) →L G` a linear map on `W`-valued bilinear forms on `V` whose symbol
`c ↦ A (ξ ⊗ ξ ⊗ c)` is injective for every nonzero covector `ξ`. Then there is a constant `C`
with `‖D²w‖_{L²} ≤ C ‖A (D²w)‖_{L²}` for every compactly supported `C²` map `w : V → W`.

The proof is the classical one: by Plancherel's theorem both sides are square integrals over
frequency space of `4π²` times the symbol applied to the Fourier transform of `w`, and the
symbol has a uniform lower bound on rank-one forms, extended to complex amplitudes by real and
imaginary parts. This is the case `p = 2` of the estimate for injectively elliptic operators,
J. Van Schaftingen, *Injective ellipticity, cancelling operators, and endpoint
Gagliardo–Nirenberg–Sobolev inequalities for vector fields*, Theorem 5.3 and (5.45);
for `p = 2` see also L. Hörmander, *The Analysis of Linear Partial Differential Operators II*,
Theorem 10.3.1 (the `L²` characterization of elliptic constant-coefficient operators).
-/

@[expose] public section

open MeasureTheory FourierTransform
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

noncomputable section

namespace ProjectiveFaces.Plancherel

variable {V W G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

section Proof

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- The coordinate functions `x ↦ ⟪b_c, w x⟫`. -/
def coord (b : OrthonormalBasis κ ℝ W) (w : V → W) (c : κ) : V → ℝ := fun y => ⟪b c, w y⟫

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W] in
theorem contDiff_coord (b : OrthonormalBasis κ ℝ W) {w : V → W} (hw : ContDiff ℝ 2 w) (c : κ) :
    ContDiff ℝ 2 (coord b w c) :=
  (innerSL ℝ (b c)).contDiff.comp hw

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ W] in
theorem hasCompactSupport_coord (b : OrthonormalBasis κ ℝ W) {w : V → W}
    (hwc : HasCompactSupport w) (c : κ) : HasCompactSupport (coord b w c) :=
  hwc.comp_left (g := fun y => ⟪b c, y⟫) (inner_zero_right _)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W] in
theorem hessian_coord (b : OrthonormalBasis κ ℝ W) {w : V → W} (hw : ContDiff ℝ 2 w) (c : κ)
    (x u v : V) :
    fderiv ℝ (fderiv ℝ (coord b w c)) x u v = ⟪b c, fderiv ℝ (fderiv ℝ w) x u v⟫ :=
  fderiv_fderiv_clm_comp (innerSL ℝ (b c)) hw x u v

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W] in
theorem continuous_hessian {w : V → W} (hw : ContDiff ℝ 2 w) :
    Continuous fun x => fderiv ℝ (fderiv ℝ w) x :=
  (hw.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W] in
theorem hasCompactSupport_hessian {w : V → W} (hwc : HasCompactSupport w) :
    HasCompactSupport fun x => fderiv ℝ (fderiv ℝ w) x :=
  (hwc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)

omit [FiniteDimensional ℝ W] in
/-- A continuous compactly supported real function has integrable square. -/
theorem integrable_sq_of_continuous {h : V → ℝ} (hc : Continuous h) (hcs : HasCompactSupport h) :
    Integrable fun x => h x ^ 2 := by
  have h1 : Continuous fun x => h x ^ 2 := by fun_prop
  exact h1.integrable_of_hasCompactSupport (hcs.comp_left (g := fun t : ℝ => t ^ 2) (by simp))

omit [FiniteDimensional ℝ W] in
/-- Swap a triple finite sum with an integral. -/
theorem integral_sum3 {f : ι → ι → κ → V → ℝ} (hf : ∀ a a' c, Integrable (f a a' c)) :
    ∫ ξ, ∑ a, ∑ a', ∑ c, f a a' c ξ = ∑ a, ∑ a', ∑ c, ∫ ξ, f a a' c ξ := by
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ =>
    integrable_finsetSum _ fun c _ => hf a a' c]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun a' _ => integrable_finsetSum _ fun c _ => hf a a' c]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [integral_finsetSum _ fun c _ => hf a a' c]

/-- Frequency-side bound for the Hessian. -/
theorem integral_norm_hessian_sq_le (e : OrthonormalBasis ι ℝ V) (b : OrthonormalBasis κ ℝ W)
    {w : V → W} (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) :
    ∫ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 *
      ∫ ξ, ∑ a, ∑ a', ∑ c, (4 * Real.pi ^ 2 * ⟪e a, ξ⟫ * ⟪e a', ξ⟫) ^ 2 *
        ‖fourierReal (coord b w c) ξ‖ ^ 2 := by
  have hint : ∀ a a' c, Integrable fun x =>
      (fderiv ℝ (fderiv ℝ (coord b w c)) x (e a) (e a')) ^ 2 := fun a a' c =>
    integrable_sq_of_continuous (continuous_hessian_apply (contDiff_coord b hw c) _ _)
      (hasCompactSupport_hessian_apply (hasCompactSupport_coord b hwc c) _ _)
  have hL : Integrable fun x => ‖fderiv ℝ (fderiv ℝ w) x‖ ^ 2 := by
    have h1 : Continuous fun x => ‖fderiv ℝ (fderiv ℝ w) x‖ ^ 2 := by
      have h0 : Continuous fun x => ‖fderiv ℝ (fderiv ℝ w) x‖ :=
        (continuous_norm (E := V →L[ℝ] V →L[ℝ] W)).comp (continuous_hessian hw)
      exact h0.pow 2
    have hcs : HasCompactSupport fun x => ‖fderiv ℝ (fderiv ℝ w) x‖ ^ 2 :=
      (hasCompactSupport_hessian hwc).comp_left
        (g := fun B : V →L[ℝ] V →L[ℝ] W => ‖B‖ ^ 2)
        (by simp [ContinuousLinearMap.opNorm_zero])
    exact h1.integrable_of_hasCompactSupport hcs

  calc ∫ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ^ 2
      ≤ ∫ x, (Fintype.card ι : ℝ) ^ 2 * ∑ a, ∑ a', ∑ c,
          (fderiv ℝ (fderiv ℝ (coord b w c)) x (e a) (e a')) ^ 2 := by
        refine integral_mono hL ((integrable_finsetSum _ fun a _ => integrable_finsetSum _
          fun a' _ => integrable_finsetSum _ fun c _ => hint a a' c).const_mul _) fun x => ?_
        simp only [hessian_coord b hw]
        exact norm_sq_le_card_sq_mul_sum e b _
    _ = (Fintype.card ι : ℝ) ^ 2 * ∑ a, ∑ a', ∑ c,
          ∫ x, (fderiv ℝ (fderiv ℝ (coord b w c)) x (e a) (e a')) ^ 2 := by
        rw [integral_const_mul, integral_sum3 hint]
    _ = (Fintype.card ι : ℝ) ^ 2 * ∑ a, ∑ a', ∑ c,
          ∫ ξ, (4 * Real.pi ^ 2 * ⟪e a, ξ⟫ * ⟪e a', ξ⟫) ^ 2 *
            ‖fourierReal (coord b w c) ξ‖ ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
          Finset.sum_congr rfl fun c _ => ?_
        exact integral_hessian_sq (contDiff_coord b hw c) (hasCompactSupport_coord b hwc c) _ _
    _ = _ := by
        rw [integral_sum3 fun a a' c => integrable_hessian_multiplier_sq
          (contDiff_coord b hw c) (hasCompactSupport_coord b hwc c) (e a) (e a')]

/-- The coefficient of `A` on the elementary form `(u, v) ↦ ⟪e_a,u⟫ ⟪e_a',v⟫ b_c` against `g_d`. -/
def symbolCoef (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G) (e : OrthonormalBasis ι ℝ V)
    (b : OrthonormalBasis κ ℝ W) (y : G) (i : ι × ι × κ) : ℝ :=
  ⟪y, A ((innerSL ℝ (e i.1)).smulRight ((innerSL ℝ (e i.2.1)).smulRight (b i.2.2)))⟫

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [FiniteDimensional ℝ G] in
theorem inner_symbol_hessian (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G) (e : OrthonormalBasis ι ℝ V)
    (b : OrthonormalBasis κ ℝ W) (y : G) {w : V → W} (hw : ContDiff ℝ 2 w) (x : V) :
    ⟪y, A (fderiv ℝ (fderiv ℝ w) x)⟫ = ∑ i : ι × ι × κ, symbolCoef A e b y i *
      fderiv ℝ (fderiv ℝ (coord b w i.2.2)) x (e i.1) (e i.2.1) := by
  conv_lhs => rw [bilinear_expand e b (fderiv ℝ (fderiv ℝ w) x)]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, Fintype.sum_prod_type,
    hessian_coord b hw, symbolCoef]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [FiniteDimensional ℝ G] in
theorem inner_symbol_rankOne (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G) (e : OrthonormalBasis ι ℝ V)
    (b : OrthonormalBasis κ ℝ W) (y : G) (ξ : V) (c : κ) :
    ⟪y, A (rankOne ξ (b c))⟫ =
      ∑ a, ∑ a', ⟪e a, ξ⟫ * ⟪e a', ξ⟫ * symbolCoef A e b y (a, a', c) := by
  rw [rankOne_expand e b ξ c]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, symbolCoef]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ G] in
theorem symbol_multiplier_sum (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G) (e : OrthonormalBasis ι ℝ V)
    (b : OrthonormalBasis κ ℝ W) (y : G) (Φ : κ → ℂ) (ξ : V) :
    ∑ i : ι × ι × κ, ((symbolCoef A e b y i * -(4 * Real.pi ^ 2 * ⟪e i.1, ξ⟫ * ⟪e i.2.1, ξ⟫) :
        ℝ) : ℂ) * Φ i.2.2 =
      ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) * ∑ c, ((⟪y, A (rankOne ξ (b c))⟫ : ℝ) : ℂ) * Φ c := by
  simp only [inner_symbol_rankOne A e b y ξ, Fintype.sum_prod_type, Finset.mul_sum,
    Complex.ofReal_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  ring

/-- Frequency-side form of one coordinate of `A (D²w)`, with integrability. -/
theorem integral_inner_symbol_sq (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G)
    (e : OrthonormalBasis ι ℝ V) (b : OrthonormalBasis κ ℝ W) (y : G) {w : V → W}
    (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) :
    (∫ x, ⟪y, A (fderiv ℝ (fderiv ℝ w) x)⟫ ^ 2 =
      ∫ ξ, (4 * Real.pi ^ 2) ^ 2 *
        ‖∑ c, ((⟪y, A (rankOne ξ (b c))⟫ : ℝ) : ℂ) * fourierReal (coord b w c) ξ‖ ^ 2) ∧
    Integrable fun ξ => (4 * Real.pi ^ 2) ^ 2 *
        ‖∑ c, ((⟪y, A (rankOne ξ (b c))⟫ : ℝ) : ℂ) * fourierReal (coord b w c) ξ‖ ^ 2 := by
  have hψ : ∀ i ∈ (Finset.univ : Finset (ι × ι × κ)), ContDiff ℝ 2 (coord b w i.2.2) :=
    fun i _ => contDiff_coord b hw i.2.2
  have hψc : ∀ i ∈ (Finset.univ : Finset (ι × ι × κ)), HasCompactSupport (coord b w i.2.2) :=
    fun i _ => hasCompactSupport_coord b hwc i.2.2
  have hpt : ∀ ξ, ‖∑ i : ι × ι × κ, ((symbolCoef A e b y i *
        -(4 * Real.pi ^ 2 * ⟪e i.1, ξ⟫ * ⟪e i.2.1, ξ⟫) : ℝ) : ℂ) *
          fourierReal (coord b w i.2.2) ξ‖ ^ 2 =
      (4 * Real.pi ^ 2) ^ 2 *
        ‖∑ c, ((⟪y, A (rankOne ξ (b c))⟫ : ℝ) : ℂ) * fourierReal (coord b w c) ξ‖ ^ 2 := by
    intro ξ
    rw [symbol_multiplier_sum A e b y (fun c => fourierReal (coord b w c) ξ) ξ, norm_mul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
  refine ⟨?_, ?_⟩
  · have h1 := integral_sum_hessian_sq Finset.univ (symbolCoef A e b y) (fun i => e i.1)
      (fun i => e i.2.1) (fun i => coord b w i.2.2) hψ hψc
    simp only [hpt] at h1
    rw [← h1]
    congr 1
    funext x
    rw [inner_symbol_hessian A e b y hw]
  · have h2 := integrable_sum_hessian_multiplier_sq Finset.univ (symbolCoef A e b y)
      (fun i => e i.1) (fun i => e i.2.1) (fun i => coord b w i.2.2) hψ hψc
    simp only [hpt] at h2
    exact h2

end Proof

/-- **Constant-coefficient `L²` estimate, integral form.** If the symbol of `A` is injective,
the square integral of the Hessian of every compactly supported `C²` map `w : V → W` is at most
a constant times the square integral of `A (D²w)`. -/
theorem frozenL2_integral (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G)
    (hA : ∀ ξ : V →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Injective fun c : W => A (ξ.smulRight (ξ.smulRight c))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : V → W, ContDiff ℝ 2 w → HasCompactSupport w →
      ∫ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ^ 2 ≤ C * ∫ x, ‖A (fderiv ℝ (fderiv ℝ w) x)‖ ^ 2 := by
  obtain ⟨m, hm, hbound⟩ := symbol_lower_bound A hA
  set e := stdOrthonormalBasis ℝ V
  set b := stdOrthonormalBasis ℝ W
  set g := stdOrthonormalBasis ℝ G
  set N : ℝ := (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ)
  refine ⟨N ^ 2 / m ^ 2, by positivity, fun w hw hwc => ?_⟩
  set T : V → ℝ := fun ξ => ∑ a, ∑ a', ∑ c, (4 * Real.pi ^ 2 * ⟪e a, ξ⟫ * ⟪e a', ξ⟫) ^ 2 *
    ‖fourierReal (coord b w c) ξ‖ ^ 2
  set R : Fin (Module.finrank ℝ G) → V → ℝ := fun d ξ => (4 * Real.pi ^ 2) ^ 2 *
    ‖∑ c, ((⟪g d, A (rankOne ξ (b c))⟫ : ℝ) : ℂ) * fourierReal (coord b w c) ξ‖ ^ 2
  have h1 : ∫ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ^ 2 ≤ N ^ 2 * ∫ ξ, T ξ :=
    integral_norm_hessian_sq_le e b hw hwc
  have hR := fun d => integral_inner_symbol_sq A e b (g d) hw hwc
  have hT_int : Integrable T := integrable_finsetSum _ fun a _ => integrable_finsetSum _
    fun a' _ => integrable_finsetSum _ fun c _ => integrable_hessian_multiplier_sq
      (contDiff_coord b hw c) (hasCompactSupport_coord b hwc c) (e a) (e a')
  have hS_int : Integrable fun ξ => ∑ d, R d ξ := integrable_finsetSum _ fun d _ => (hR d).2
  have hm2 : 0 < m ^ 2 := by positivity
  have hpt : ∀ ξ, T ξ ≤ (∑ d, R d ξ) / m ^ 2 := by
    intro ξ
    set Φ : _ → ℂ := fun c => fourierReal (coord b w c) ξ
    have hT : T ξ = (4 * Real.pi ^ 2) ^ 2 * (‖ξ‖ ^ 4 * ∑ c, ‖Φ c‖ ^ 2) := by
      have hξ : ‖ξ‖ ^ 4 = (∑ a, ⟪e a, ξ⟫ ^ 2) * ∑ a', ⟪e a', ξ⟫ ^ 2 := by
        rw [sum_inner_sq e ξ]; ring
      rw [hξ, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    have hS : ∑ d, R d ξ = (4 * Real.pi ^ 2) ^ 2 *
        ∑ d, ‖∑ c, ((⟪g d, A (rankOne ξ (b c))⟫ : ℝ) : ℂ) * Φ c‖ ^ 2 := by
      rw [Finset.mul_sum]
    have hc := complex_symbol_bound A hbound hm.le b g ξ Φ
    rw [hT, hS, le_div_iff₀ hm2]
    have h4 : (0 : ℝ) ≤ (4 * Real.pi ^ 2) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc h4]
  have hAint : ∀ d, Integrable fun x => ⟪g d, A (fderiv ℝ (fderiv ℝ w) x)⟫ ^ 2 := by
    intro d
    refine integrable_sq_of_continuous ?_ ?_
    · exact continuous_const.inner (A.continuous.comp (continuous_hessian hw))
    · exact (hasCompactSupport_hessian hwc).comp_left
        (g := fun B => ⟪g d, A B⟫) (by simp)
  have hA2 : ∫ x, ‖A (fderiv ℝ (fderiv ℝ w) x)‖ ^ 2 = ∑ d, ∫ ξ, R d ξ := by
    simp_rw [← sum_inner_sq g]
    rw [integral_finsetSum _ fun d _ => hAint d]
    exact Finset.sum_congr rfl fun d _ => (hR d).1
  calc ∫ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ^ 2 ≤ N ^ 2 * ∫ ξ, T ξ := h1
    _ ≤ N ^ 2 * ∫ ξ, (∑ d, R d ξ) / m ^ 2 := by
        exact mul_le_mul_of_nonneg_left (integral_mono hT_int (hS_int.div_const _) hpt)
          (by positivity)
    _ = N ^ 2 / m ^ 2 * ∫ x, ‖A (fderiv ℝ (fderiv ℝ w) x)‖ ^ 2 := by
        rw [hA2, integral_div, integral_finsetSum _ fun d _ => (hR d).2]
        ring

/-- **Constant-coefficient `L²` estimate.** Let `V`, `W`, `G` be finite-dimensional real inner
product spaces and `A` a linear map from `W`-valued bilinear forms on `V` to `G` such that for
every nonzero covector `ξ` the symbol `c ↦ A (ξ ⊗ ξ ⊗ c)` is injective. Then for some constant
`C`, every compactly supported `C²` map `w : V → W` satisfies
`‖D²w‖_{L²} ≤ C ‖A (D²w)‖_{L²}`. -/
theorem frozenL2 (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G)
    (hA : ∀ ξ : V →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Injective fun c : W => A (ξ.smulRight (ξ.smulRight c))) :
    ∃ C : ℝ≥0, ∀ w : V → W, ContDiff ℝ 2 w → HasCompactSupport w →
      eLpNorm (fun x => fderiv ℝ (fderiv ℝ w) x) 2 volume ≤
        C * eLpNorm (fun x => A (fderiv ℝ (fderiv ℝ w) x)) 2 volume := by
  obtain ⟨C, hC, h⟩ := frozenL2_integral A hA
  refine ⟨⟨Real.sqrt C, Real.sqrt_nonneg _⟩, fun w hw hwc => ?_⟩
  have hf : MemLp (fun x => fderiv ℝ (fderiv ℝ w) x) 2 :=
    Continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
      (f := fun x => fderiv ℝ (fderiv ℝ w) x) (continuous_hessian hw)
      (hasCompactSupport_hessian hwc)
  have hg : MemLp (fun x => A (fderiv ℝ (fderiv ℝ w) x)) 2 :=
    (A.continuous.comp (continuous_hessian hw)).memLp_of_hasCompactSupport
      ((hasCompactSupport_hessian hwc).comp_left (g := A) (map_zero A))
  have h0 := h w hw hwc
  have e1 : ∫ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ^ 2 =
      (eLpNorm (fun x => fderiv ℝ (fderiv ℝ w) x) 2 volume).toReal ^ 2 := by
    convert integral_norm_sq_eq (F := V →L[ℝ] V →L[ℝ] W) hf using 0
  have e2 := integral_norm_sq_eq hg
  rw [e1, e2] at h0
  set a := (eLpNorm (fun x => fderiv ℝ (fderiv ℝ w) x) 2 volume).toReal
  set c := (eLpNorm (fun x => A (fderiv ℝ (fderiv ℝ w) x)) 2 volume).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hac : a ≤ Real.sqrt C * c := by
    rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hc, ← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt h0
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
  calc ENNReal.ofReal a ≤ ENNReal.ofReal (Real.sqrt C * c) := ENNReal.ofReal_le_ofReal hac
    _ = _ := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      rw [ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _)]
      rfl

end ProjectiveFaces.Plancherel
