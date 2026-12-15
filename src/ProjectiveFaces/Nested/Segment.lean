module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import ProjectiveFaces.LocalSmooth.Leibniz

/-!
# Square integrals of differences on balls

* `eLpNorm_two_sq`: `‖f‖₂² = ∫ ‖f‖²` as an identity of extended reals.
* `setLIntegral_ball_translate_le`: translating the integrand of an integral over `B(x₀, t)` by `c`
  is bounded by the integral over `B(x₀, t + ‖c‖)`.
* `eLpNorm_fwdDiff_iter_succ_le`: the segment inequality
  `‖δ_h^(n+1) u‖_{L²(B_t)} ≤ ‖h‖ ‖δ_h^n Du‖_{L²(B_{t+‖h‖})}` for a `C¹` map `u`, from
  `δ_h f (y) = ∫₀¹ Df (y + s h) h ds`, the Cauchy–Schwarz inequality on `[0, 1]` and Tonelli's theorem.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ProjectiveFaces.Nested

theorem eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf
  simpa [ENNReal.rpow_two] using this

/-- From an inequality between square integrals to one between `L²` norms. -/
theorem eLpNorm_two_le_of_lintegral {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : α → E} {g : β → F} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    {c : ℝ≥0∞} (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ c ^ 2 * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν) :
    eLpNorm f 2 μ ≤ c * eLpNorm g 2 ν := by
  rw [← eLpNorm_two_sq hf, ← eLpNorm_two_sq hg, ← mul_pow] at h
  exact (ENNReal.pow_le_pow_left_iff (by norm_num)).1 h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Translating the integrand of an integral over a ball. -/
theorem setLIntegral_ball_translate_le (g : V → ℝ≥0∞) (x₀ c : V) (t : ℝ) :
    ∫⁻ y in ball x₀ t, g (y + c) ≤ ∫⁻ z in ball x₀ (t + ‖c‖), g z := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  calc ∫⁻ y, (ball x₀ t).indicator (fun y => g (y + c)) y
      ≤ ∫⁻ y, (ball x₀ (t + ‖c‖)).indicator g (y + c) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ ball x₀ t
        · have hyc : y + c ∈ ball x₀ (t + ‖c‖) := by
            rw [mem_ball] at hy ⊢
            calc dist (y + c) x₀ ≤ dist (y + c) y + dist y x₀ := dist_triangle _ _ _
              _ = ‖c‖ + dist y x₀ := by rw [dist_eq_norm]; simp
              _ < t + ‖c‖ := by linarith
          rw [indicator_of_mem hy, indicator_of_mem hyc]
        · rw [indicator_of_notMem hy]; exact bot_le
    _ = ∫⁻ z, (ball x₀ (t + ‖c‖)).indicator g z :=
        lintegral_add_right_eq_self (fun z => (ball x₀ (t + ‖c‖)).indicator g z) c

/-- The `L²` norm on a ball of a translate. -/
theorem eLpNorm_ball_translate_le {E : Type*} [NormedAddCommGroup E] {f : V → E}
    (hf : Continuous f) (x₀ c : V) (t : ℝ) :
    eLpNorm (fun y => f (y + c)) 2 (volume.restrict (ball x₀ t)) ≤
      eLpNorm f 2 (volume.restrict (ball x₀ (t + ‖c‖))) := by
  have := eLpNorm_two_le_of_lintegral (c := 1)
    (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable hf.aestronglyMeasurable
    (by rw [one_pow, one_mul]; exact setLIntegral_ball_translate_le (fun z => ‖f z‖ₑ ^ 2) x₀ c t)
  rwa [one_mul] at this

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_fwdDiff_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} (hf : Continuous f) (h : V) (n : ℕ) : Continuous ((fwdDiff h)^[n] f) := by
  have e : (fwdDiff h)^[n] f = fun y => ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • f (y + k • h) := by
    funext y; exact fwdDiff_iter_eq_sum_shift h f n y
  rw [e]
  exact continuous_finsetSum _ fun k _ =>
    by
      have hk : Continuous fun y => f (y + k • h) := hf.comp (continuous_id.add continuous_const)
      exact hk.const_smul ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Pointwise form of the segment inequality. -/
theorem enorm_sub_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : V → E}
    (hf : Differentiable ℝ f) (hc : Continuous (fderiv ℝ f)) (y h : V) :
    ‖f (y + h) - f y‖ₑ ^ 2 ≤
      ‖h‖ₑ ^ 2 * ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + s • h)‖ₑ ^ 2 := by
  have hline : Continuous fun s : ℝ => fderiv ℝ f (y + s • h) :=
    hc.comp (continuous_const.add (continuous_id.smul continuous_const))
  -- fundamental theorem of calculus along the segment
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (y + s • h)) (fderiv ℝ f (y + s • h) h) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => y + s • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add y
    exact (hf (y + s • h)).hasFDerivAt.comp_hasDerivAt s h1
  have hftc : ∫ s in (0 : ℝ)..1, fderiv ℝ f (y + s • h) h = f (y + h) - f y := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      ((hline.clm_apply continuous_const).intervalIntegrable 0 1)]
    simp
  have hb1 : ‖f (y + h) - f y‖ₑ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + s • h)‖ₑ * ‖h‖ₑ := by
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
    exact (fderiv ℝ f (y + s • h)).le_opENorm h
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hm : AEStronglyMeasurable (fun s : ℝ => fderiv ℝ f (y + s • h)) ν :=
    hline.aestronglyMeasurable
  have hν : ν univ = 1 := by
    simp [ν, Real.volume_Ioc]
  have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hm
  rw [hν, ENNReal.one_rpow, mul_one, eLpNorm_one_eq_lintegral_eNorm hm] at hcs
  have hcs2 := pow_le_pow_left₀ bot_le hcs 2
  rw [eLpNorm_two_sq hm] at hcs2
  rw [lintegral_mul_const' _ _ eNorm_ne_top] at hb1
  calc ‖f (y + h) - f y‖ₑ ^ 2
      ≤ ((∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + s • h)‖ₑ) * ‖h‖ₑ) ^ 2 :=
        pow_le_pow_left₀ bot_le hb1 2
    _ = ‖h‖ₑ ^ 2 * (∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + s • h)‖ₑ) ^ 2 := by ring
    _ ≤ ‖h‖ₑ ^ 2 * ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + s • h)‖ₑ ^ 2 := by gcongr

/-- **Segment inequality** for a first difference. -/
theorem setLIntegral_sub_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : V → E}
    (hf : Differentiable ℝ f) (hc : Continuous (fderiv ℝ f)) (x₀ h : V) (t : ℝ) :
    ∫⁻ y in ball x₀ t, ‖f (y + h) - f y‖ₑ ^ 2 ≤
      ‖h‖ₑ ^ 2 * ∫⁻ z in ball x₀ (t + ‖h‖), ‖fderiv ℝ f z‖ₑ ^ 2 := by
  have hF : Measurable (Function.uncurry fun (y : V) (s : ℝ) => ‖fderiv ℝ f (y + s • h)‖ₑ ^ 2) :=
    (hc.comp (continuous_fst.add (continuous_snd.smul continuous_const))).measurable.eNorm.pow_const 2
  calc ∫⁻ y in ball x₀ t, ‖f (y + h) - f y‖ₑ ^ 2
      ≤ ∫⁻ y in ball x₀ t, ‖h‖ₑ ^ 2 * ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + s • h)‖ₑ ^ 2 :=
        lintegral_mono fun y => enorm_sub_sq_le hf hc y h
    _ = ‖h‖ₑ ^ 2 * ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ y in ball x₀ t, ‖fderiv ℝ f (y + s • h)‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_lintegral_swap hF.aemeasurable]
    _ ≤ ‖h‖ₑ ^ 2 * ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ z in ball x₀ (t + ‖h‖), ‖fderiv ℝ f z‖ₑ ^ 2 := by
        gcongr ‖h‖ₑ ^ 2 * ?_
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        refine (setLIntegral_ball_translate_le (fun z => ‖fderiv ℝ f z‖ₑ ^ 2) x₀ (s • h) t).trans ?_
        refine lintegral_mono_set (ball_subset_ball ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
        nlinarith [hs.2, norm_nonneg h]
    _ = ‖h‖ₑ ^ 2 * ∫⁻ z in ball x₀ (t + ‖h‖), ‖fderiv ℝ f z‖ₑ ^ 2 := by
        rw [setLIntegral_const, Real.volume_Ioc]; simp

/-- **Segment inequality** for differences of order `n + 1`, in `L²` norms on balls. -/
theorem eLpNorm_fwdDiff_iter_succ_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {u : V → E} (hu : Differentiable ℝ u) (hc : Continuous (fderiv ℝ u)) (x₀ h : V) (n : ℕ)
    (t : ℝ) :
    eLpNorm ((fwdDiff h)^[n + 1] u) 2 (volume.restrict (ball x₀ t)) ≤
      ‖h‖ₑ * eLpNorm ((fwdDiff h)^[n] (fderiv ℝ u)) 2 (volume.restrict (ball x₀ (t + ‖h‖))) := by
  obtain ⟨hd, hD⟩ := LocalSmooth.fderiv_fwdDiff_iter hu h n
  have hcD : Continuous ((fwdDiff h)^[n] (fderiv ℝ u)) := continuous_fwdDiff_iter hc h n
  have hcu : Continuous ((fwdDiff h)^[n + 1] u) :=
    continuous_fwdDiff_iter hu.continuous h (n + 1)
  refine eLpNorm_two_le_of_lintegral hcu.aestronglyMeasurable hcD.aestronglyMeasurable ?_
  have := setLIntegral_sub_sq_le hd (hD ▸ hcD) x₀ h t
  rw [hD] at this
  simpa [Function.iterate_succ_apply', fwdDiff] using this

end ProjectiveFaces.Nested
