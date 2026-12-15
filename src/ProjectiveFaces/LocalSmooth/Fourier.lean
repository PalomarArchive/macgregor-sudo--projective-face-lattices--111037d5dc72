module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import ProjectiveFaces.Plancherel.Basic

/-!
# Smoothness of a compactly supported function from L² bounds on its differences

Let `u : V → ℂ` be continuous with compact support on a finite-dimensional real inner product
space. Suppose that for every order `j` there are `ρ > 0` and `C < ∞` with
`∫ ‖δ_h^j u‖² ≤ C ‖h‖^(2j)` whenever `‖h‖ ≤ ρ`, where `δ_h u (y) = u (y + h) - u y`. Then `u` is
`C^∞` (`contDiff_of_fwdDiff_bound`).

Proof: the Fourier transform turns `δ_h` into multiplication by `e^{2πi⟨h,ξ⟩} - 1`, and Plancherel's
theorem gives `∫ |e^{2πi⟨h,ξ⟩} - 1|^{2j} |û|² ≤ C ‖h‖^{2j}`. Since `|e^{2πiθ} - 1| ≥ 4|θ|` for
`|θ| ≤ 1/2`, steps `h = t e` along a unit vector `e` with `t → 0` give
`∫ |⟨e,ξ⟩|^{2j} |û|² < ∞` (monotone convergence). Summing over an orthonormal basis gives
`∫ ‖ξ‖^{2j} |û|² < ∞` for all `j`, hence `‖ξ‖^n û ∈ L¹` for all `n` (Cauchy–Schwarz against
`(1 + ‖ξ‖)^{-N}` with `2N > dim V`), and Fourier inversion together with differentiation under the
integral sign shows that `u` is smooth. This is the classical argument behind the characterisation
of Sobolev spaces by differences and the embedding `⋂ₖ Hᵏ ⊆ C^∞` (L. Hörmander, *The Analysis of
Linear Partial Differential Operators I*, Section 7.9; E. M. Stein, *Singular Integrals and
Differentiability Properties of Functions*, Chapter V, Section 4).
-/

@[expose] public section

open MeasureTheory FourierTransform Real
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace ProjectiveFaces.LocalSmooth

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section Differences

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]

theorem continuous_fwdDiff_iter {u : V → E} (hu : Continuous u) (h : V) (j : ℕ) :
    Continuous ((fwdDiff h)^[j] u) := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.comp (continuous_id.add continuous_const)).sub ih

theorem hasCompactSupport_fwdDiff_iter {u : V → E} (hu : HasCompactSupport u) (h : V) (j : ℕ) :
    HasCompactSupport ((fwdDiff h)^[j] u) := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.comp_homeomorph (Homeomorph.addRight h)).sub ih

end Differences

/-- The Fourier transform of a difference of integrable functions. -/
theorem fourier_sub_apply {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : V) :
    𝓕 (fun y => f y - g y) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

/-- The Fourier transform of a forward difference. -/
theorem fourier_fwdDiff {f : V → ℂ} (hf : Integrable f) (h ξ : V) :
    𝓕 (fwdDiff h f) ξ = ((𝐞 ⟪h, ξ⟫ : ℂ) - 1) * 𝓕 f ξ := by
  have h1 : 𝓕 (fun y => f (y + h)) ξ = (𝐞 ⟪h, ξ⟫ : ℂ) * 𝓕 f ξ := by
    have := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ V) f h) ξ
    simp only [Circle.smul_def] at this
    exact this
  have hfh : Integrable (fun y => f (y + h)) := hf.comp_add_right h
  change 𝓕 (fun y => f (y + h) - f y) ξ = _
  rw [fourier_sub_apply hfh hf, h1]
  ring

/-- The Fourier transform of an iterated forward difference of a continuous compactly supported
function. -/
theorem fourier_fwdDiff_iter {f : V → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (h ξ : V) (j : ℕ) :
    𝓕 ((fwdDiff h)^[j] f) ξ = ((𝐞 ⟪h, ξ⟫ : ℂ) - 1) ^ j * 𝓕 f ξ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', fourier_fwdDiff, ih]
    · ring
    exact (continuous_fwdDiff_iter hf h j).integrable_of_hasCompactSupport
      (hasCompactSupport_fwdDiff_iter hfc h j)

/-- Lower bound for the chord `|e^{2πiθ} - 1| ≥ 4|θ|` when `|θ| ≤ 1/2` (Jordan's inequality). -/
theorem four_mul_abs_le_norm_fourierChar_sub_one {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    4 * |θ| ≤ ‖(𝐞 θ : ℂ) - 1‖ := by
  rw [Real.fourierChar_apply,
    show (↑(2 * π * θ) : ℂ) * Complex.I = Complex.I * ↑(2 * π * θ) by ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * π * θ / 2 = π * θ by ring]
  have hpi := Real.pi_pos
  have key : 2 / π * (π * |θ|) ≤ Real.sin (π * |θ|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [abs_nonneg θ])
  have hs : Real.sin (π * |θ|) ≤ |Real.sin (π * θ)| := by
    rcases abs_cases θ with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact le_abs_self _
    · rw [h1, mul_neg, Real.sin_neg]; exact neg_le_abs _
  have : 2 / π * (π * |θ|) = 2 * |θ| := by field_simp
  linarith

/-- Plancherel's identity in the squared `lintegral` form. -/
theorem lintegral_enorm_sq_fourier {f : V → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have h := Plancherel.eLpNorm_fourier_eq (hf.integrable_of_hasCompactSupport hfc)
    (hf.memLp_of_hasCompactSupport hfc)
  have key : ∀ g : V → ℂ, AEStronglyMeasurable g volume →
      ∫⁻ y, ‖g y‖ₑ ^ 2 = eLpNorm g 2 volume ^ 2 := by
    intro g hg
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure V)) (f := g)
      (p := (2 : NNReal)) two_ne_zero
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at this
    simpa [ENNReal.rpow_two] using (this hg).symm
  have hF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ (hf.integrable_of_hasCompactSupport hfc)
  rw [key _ hF.aestronglyMeasurable, key _ hf.aestronglyMeasurable, h]

theorem continuous_fourier_of {f : V → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (hf.integrable_of_hasCompactSupport hfc)

/-- Plancherel's identity for an iterated difference, written on the Fourier side. -/
theorem lintegral_fourier_fwdDiff_iter {u : V → ℂ} (hu : Continuous u)
    (huc : HasCompactSupport u) (h : V) (j : ℕ) :
    ∫⁻ ξ, ‖(𝐞 ⟪h, ξ⟫ : ℂ) - 1‖ₑ ^ (2 * j) * ‖𝓕 u ξ‖ₑ ^ 2 =
      ∫⁻ y, ‖(fwdDiff h)^[j] u y‖ₑ ^ 2 := by
  rw [← lintegral_enorm_sq_fourier (continuous_fwdDiff_iter hu h j)
    (hasCompactSupport_fwdDiff_iter huc h j)]
  congr 1
  ext ξ
  rw [fourier_fwdDiff_iter hu huc, eNorm_mul, eNorm_pow, mul_pow, ← pow_mul, mul_comm j 2]

/-- A directional moment bound: difference bounds along the unit vector `e` control
`∫ |⟨e, ξ⟩|^{2j} |û(ξ)|²`. -/
theorem lintegral_inner_pow_mul_fourier_le {u : V → ℂ} (hu : Continuous u)
    (huc : HasCompactSupport u) {j : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {C : ℝ≥0∞}
    (hD : ∀ h : V, ‖h‖ ≤ ρ → ∫⁻ y, ‖(fwdDiff h)^[j] u y‖ₑ ^ 2 ≤ C * ‖h‖ₑ ^ (2 * j))
    {e : V} (he : ‖e‖ = 1) :
    ∫⁻ ξ, ‖⟪e, ξ⟫‖ₑ ^ (2 * j) * ‖𝓕 u ξ‖ₑ ^ 2 ≤ C / 4 ^ (2 * j) := by
  set M : V → ℝ≥0∞ := fun ξ => ‖⟪e, ξ⟫‖ₑ ^ (2 * j) * ‖𝓕 u ξ‖ₑ ^ 2 with hM
  have hF := continuous_fourier_of hu huc
  have hin : Continuous fun ξ : V => ⟪e, ξ⟫ := continuous_const.inner continuous_id
  have hMm : Measurable M :=
    (hin.measurable.eNorm.pow_const _).mul (hF.measurable.eNorm.pow_const _)
  set S : ℕ → Set V := fun N => {ξ | |⟪e, ξ⟫| ≤ N} with hS
  have hSm : ∀ N, MeasurableSet (S N) := fun N =>
    (isClosed_le (continuous_abs.comp hin) continuous_const).measurableSet
  have hN : ∀ N : ℕ, ∫⁻ ξ, (S N).indicator M ξ ≤ C / 4 ^ (2 * j) := by
    intro N
    set t : ℝ := min ρ (1 / (2 * (N + 1))) with ht_def
    have ht : 0 < t := lt_min hρ (by positivity)
    have htρ : t ≤ ρ := min_le_left _ _
    have htN : t * N ≤ 1 / 2 := by
      have h1 : t ≤ 1 / (2 * (N + 1)) := min_le_right _ _
      have h2 : t * (2 * (N + 1)) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at h1; exact h1
      nlinarith
    have hh : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]
    have hb := hD (t • e) (by rw [hh]; exact htρ)
    rw [← lintegral_fourier_fwdDiff_iter hu huc, ← ofReal_norm, hh] at hb
    have hpt : ∀ ξ, ENNReal.ofReal (4 * t) ^ (2 * j) * (S N).indicator M ξ ≤
        ‖(𝐞 ⟪t • e, ξ⟫ : ℂ) - 1‖ₑ ^ (2 * j) * ‖𝓕 u ξ‖ₑ ^ 2 := by
      intro ξ
      by_cases hξ : ξ ∈ S N
      · rw [Set.indicator_of_mem hξ, hM, ← mul_assoc, ← mul_pow]
        gcongr
        have hξ' : |⟪e, ξ⟫| ≤ N := hξ
        have hθ : |⟪t • e, ξ⟫| ≤ 1 / 2 := by
          rw [real_inner_smul_left, abs_mul, abs_of_pos ht]
          nlinarith
        have h4 := four_mul_abs_le_norm_fourierChar_sub_one hθ
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity),
          ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have hθ' : |⟪t • e, ξ⟫| = t * |⟪e, ξ⟫| := by
          rw [real_inner_smul_left, abs_mul, abs_of_pos ht]
        rw [hθ'] at h4
        linarith
      · rw [Set.indicator_of_notMem hξ, mul_zero]
        exact bot_le
    have hint := (lintegral_mono hpt).trans hb
    rw [lintegral_const_mul _ (hMm.indicator (hSm N))] at hint
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp))]
    have hT0 : ENNReal.ofReal t ^ (2 * j) ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 ht).ne'
    have hTt : ENNReal.ofReal t ^ (2 * j) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    rw [← ENNReal.mul_le_mul_iff_left hT0 hTt]
    calc (∫⁻ ξ, (S N).indicator M ξ) * 4 ^ (2 * j) * ENNReal.ofReal t ^ (2 * j)
        = ENNReal.ofReal (4 * t) ^ (2 * j) * ∫⁻ ξ, (S N).indicator M ξ := by
          rw [ENNReal.ofReal_mul (by norm_num), mul_pow, ENNReal.ofReal_ofNat]; ring
      _ ≤ _ := hint
  calc ∫⁻ ξ, M ξ = ∫⁻ ξ, ⨆ N : ℕ, (S N).indicator M ξ := by
        congr 1
        funext ξ
        apply le_antisymm
        · obtain ⟨N, hN⟩ := exists_nat_ge |⟪e, ξ⟫|
          exact le_iSup_of_le N (by rw [Set.indicator_of_mem (show ξ ∈ S N from hN)])
        · exact iSup_le fun N => Set.indicator_le_self _ _ ξ
    _ = ⨆ N : ℕ, ∫⁻ ξ, (S N).indicator M ξ := by
        refine lintegral_iSup (fun N => hMm.indicator (hSm N)) ?_
        intro N N' hNN' ξ
        refine Set.indicator_le_indicator_of_subset ?_ (fun _ => bot_le) ξ
        intro x hx
        exact le_trans (show |⟪e, x⟫| ≤ N from hx) (by exact_mod_cast hNN')
    _ ≤ C / 4 ^ (2 * j) := iSup_le hN

/-- Comparison of `‖ξ‖` with the coordinates in an orthonormal basis:
`‖ξ‖^{2(n+1)} ≤ d^n ∑ᵢ |⟨bᵢ, ξ⟩|^{2(n+1)}`. -/
theorem enorm_pow_le_sum_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (n : ℕ)
    (ξ : V) :
    ‖ξ‖ₑ ^ (2 * (n + 1)) ≤
      (Fintype.card ι : ℝ≥0∞) ^ n * ∑ i, ‖⟪b i, ξ⟫‖ₑ ^ (2 * (n + 1)) := by
  have hr : ‖ξ‖ ^ (2 * (n + 1)) ≤
      (Fintype.card ι : ℝ) ^ n * ∑ i, ‖⟪b i, ξ⟫‖ ^ (2 * (n + 1)) := by
    rw [pow_mul, ← b.sum_sq_norm_inner_right ξ]
    have := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
      (f := fun i => ‖⟪b i, ξ⟫‖ ^ 2) (fun i _ => by positivity) n
    simpa [pow_mul, sq_abs] using this
  rw [← ofReal_norm]
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hr


/-- Difference bounds of all orders give finite moments `∫ ‖ξ‖^{2(n+1)} |û|²`. -/
theorem lintegral_norm_pow_mul_fourier_lt_top {u : V → ℂ} (hu : Continuous u)
    (huc : HasCompactSupport u)
    (hD : ∀ j : ℕ, ∃ ρ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : V, ‖h‖ ≤ ρ →
      ∫⁻ y, ‖(fwdDiff h)^[j] u y‖ₑ ^ 2 ≤ C * ‖h‖ₑ ^ (2 * j)) (n : ℕ) :
    ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * (n + 1)) * ‖𝓕 u ξ‖ₑ ^ 2 < ⊤ := by
  obtain ⟨ρ, hρ, C, hC, hb⟩ := hD (n + 1)
  let b := stdOrthonormalBasis ℝ V
  have hF := continuous_fourier_of hu huc
  have hm : ∀ i, Measurable fun ξ : V => ‖⟪b i, ξ⟫‖ₑ ^ (2 * (n + 1)) * ‖𝓕 u ξ‖ₑ ^ 2 := fun i =>
    ((continuous_const.inner continuous_id).measurable.eNorm.pow_const _).mul
      (hF.measurable.eNorm.pow_const _)
  calc ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * (n + 1)) * ‖𝓕 u ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ, (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ≥0∞) ^ n *
          ∑ i, ‖⟪b i, ξ⟫‖ₑ ^ (2 * (n + 1)) * ‖𝓕 u ξ‖ₑ ^ 2 := by
        apply lintegral_mono
        intro ξ
        dsimp only
        rw [← Finset.sum_mul, ← mul_assoc]
        gcongr
        exact enorm_pow_le_sum_inner b n ξ
    _ = (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ≥0∞) ^ n *
          ∑ i, ∫⁻ ξ, ‖⟪b i, ξ⟫‖ₑ ^ (2 * (n + 1)) * ‖𝓕 u ξ‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum _ (fun i _ => hm i)]
    _ ≤ (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ≥0∞) ^ n *
          ∑ _i : Fin (Module.finrank ℝ V), C / 4 ^ (2 * (n + 1)) := by
        gcongr with i
        exact lintegral_inner_pow_mul_fourier_le hu huc hρ hb (b.orthonormal.1 i)
    _ < ⊤ := by
        apply ENNReal.mul_lt_top (by simp)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_lt_top (by simp) (ENNReal.div_lt_top hC (by simp))

/-- `(1 + a)^{2k} ≤ 4^k (1 + a^{2k})` for `a ≥ 0`. -/
theorem one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (1 + a) ^ (2 * k) ≤ 4 ^ k * (1 + a ^ (2 * k)) := by
  have h4 : (4 : ℝ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [h4]
  rcases le_total a 1 with h | h
  · calc (1 + a) ^ (2 * k) ≤ 2 ^ (2 * k) := by gcongr; linarith
      _ ≤ 2 ^ (2 * k) * (1 + a ^ (2 * k)) := by
        have : 0 ≤ a ^ (2 * k) := by positivity
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * k)]
  · calc (1 + a) ^ (2 * k) ≤ (2 * a) ^ (2 * k) := by gcongr; linarith
      _ = 2 ^ (2 * k) * a ^ (2 * k) := mul_pow _ _ _
      _ ≤ 2 ^ (2 * k) * (1 + a ^ (2 * k)) := by gcongr; linarith

/-- Pointwise domination used for the integrability of `‖ξ‖^n |û|`. -/
theorem moment_pointwise {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) (n N : ℕ) :
    a ^ n * w ≤ 4 ^ (n + N) * (w ^ 2 + a ^ (2 * (n + N)) * w ^ 2) +
      (1 + a) ^ (-(2 * N : ℝ)) := by
  set p := 1 + a with hp_def
  have hp0 : 0 < p := by linarith
  have h1 : a ^ n * w ≤ p ^ n * w := by gcongr; linarith
  have h2 : p ^ n * w = (p ^ (n + N) * w) * (p ^ N)⁻¹ := by
    rw [pow_add]; field_simp
  have h3 : ∀ x y : ℝ, x * y ≤ x ^ 2 + y ^ 2 := fun x y => by nlinarith [sq_nonneg (x - y)]
  have h4 : (p ^ N)⁻¹ ^ 2 = p ^ (-(2 * N : ℝ)) := by
    rw [Real.rpow_neg hp0.le, show (2 * N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, inv_pow, ← pow_mul, mul_comm]
  have h5 : (p ^ (n + N) * w) ^ 2 ≤ 4 ^ (n + N) * (w ^ 2 + a ^ (2 * (n + N)) * w ^ 2) := by
    rw [mul_pow, ← pow_mul, mul_comm (n + N) 2]
    have := one_add_pow_le ha (n + N)
    have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
    calc p ^ (2 * (n + N)) * w ^ 2 ≤ 4 ^ (n + N) * (1 + a ^ (2 * (n + N))) * w ^ 2 := by
          gcongr
      _ = _ := by ring
  calc a ^ n * w ≤ p ^ n * w := h1
    _ = (p ^ (n + N) * w) * (p ^ N)⁻¹ := h2
    _ ≤ (p ^ (n + N) * w) ^ 2 + (p ^ N)⁻¹ ^ 2 := h3 _ _
    _ ≤ _ := by rw [h4]; linarith [h5]

/-- Difference bounds of all orders make every moment `‖ξ‖^n |û(ξ)|` integrable. -/
theorem integrable_norm_pow_mul_fourier {u : V → ℂ} (hu : Continuous u)
    (huc : HasCompactSupport u)
    (hD : ∀ j : ℕ, ∃ ρ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : V, ‖h‖ ≤ ρ →
      ∫⁻ y, ‖(fwdDiff h)^[j] u y‖ₑ ^ 2 ≤ C * ‖h‖ₑ ^ (2 * j)) (n : ℕ) :
    Integrable (fun ξ : V => ‖ξ‖ ^ n * ‖𝓕 u ξ‖) := by
  have hF := continuous_fourier_of hu huc
  set N : ℕ := Module.finrank ℝ V + 1 with hN
  have hI1 : Integrable (fun ξ : V => ‖𝓕 u ξ‖ ^ 2) :=
    (Plancherel.memLp_fourier (hu.integrable_of_hasCompactSupport huc)
      (hu.memLp_of_hasCompactSupport huc)).integrable_norm_pow (by norm_num)
  have hI2 : Integrable (fun ξ : V => ‖ξ‖ ^ (2 * (n + N)) * ‖𝓕 u ξ‖ ^ 2) := by
    refine ⟨((continuous_norm.pow _).mul (hF.norm.pow _)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [eNorm_mul, eNorm_pow, eNorm_norm]
    have := lintegral_norm_pow_mul_fourier_lt_top hu huc hD (n + Module.finrank ℝ V)
    rwa [show n + Module.finrank ℝ V + 1 = n + N by omega] at this
  have hI3 : Integrable (fun ξ : V => (1 + ‖ξ‖) ^ (-(2 * N : ℝ))) :=
    integrable_one_add_norm (by rw [hN]; push_cast; linarith)
  refine (((hI1.add hI2).const_mul (4 ^ (n + N))).add hI3).mono'
    ((continuous_norm.pow _).mul hF.norm).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (by positivity)]
  exact moment_pointwise (norm_nonneg _) (norm_nonneg _) n N

/-- A continuous compactly supported function whose iterated differences of every order `j`
satisfy `∫ ‖δ_h^j u‖² ≤ C ‖h‖^{2j}` for small `h` is `C^∞`. -/
theorem contDiff_of_fwdDiff_bound {u : V → ℂ} (hu : Continuous u) (huc : HasCompactSupport u)
    (hD : ∀ j : ℕ, ∃ ρ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : V, ‖h‖ ≤ ρ →
      ∫⁻ y, ‖(fwdDiff h)^[j] u y‖ₑ ^ 2 ≤ C * ‖h‖ₑ ^ (2 * j)) :
    ContDiff ℝ ∞ u := by
  have hI := integrable_norm_pow_mul_fourier hu huc hD
  have hF1 : Integrable (𝓕 u) := by
    have := hI 0
    simp only [pow_zero, one_mul] at this
    exact (integrable_norm_iff (continuous_fourier_of hu huc).aestronglyMeasurable).1 this
  have hinv := hu.fourierInv_fourier_eq (hu.integrable_of_hasCompactSupport huc) hF1
  rw [← hinv, fourierInv_eq_fourier_comp_neg]
  apply contDiff_fourier
  intro k _
  have := (hI k).comp_neg
  simpa using this

end ProjectiveFaces.LocalSmooth
