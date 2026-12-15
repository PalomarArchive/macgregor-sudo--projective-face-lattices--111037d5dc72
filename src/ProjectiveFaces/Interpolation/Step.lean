module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import ProjectiveFaces.Interpolation.Pointwise
public import ProjectiveFaces.Interpolation.Sequence

/-!
# Interpolation inequalities for iterated finite differences

Let `μ` be a translation-invariant measure on an additive group `V` (Lebesgue measure on `ℝ^m` in the
application), finite on compact sets, let `h ∈ V`, and write `δ g (x) = g (x + h) - g x` (Mathlib's
`fwdDiff h`). For a continuous compactly supported `g : V → W` with values in a finite-dimensional real
inner product space and an integer `j ≥ 1`, put `M₀ = ‖g‖_∞` and `Mᵢ = ‖δⁱ g‖_{2j/i}` for `1 ≤ i ≤ j`.
Summation by parts (translation invariance of the integral) and Hölder's inequality give
`Mᵢ² ≤ 4j Mᵢ₋₁ Mᵢ₊₁` for `1 ≤ i ≤ j - 1` (`stepInterpolation`). Consequences:
`‖δg‖₄² ≤ 8 ‖g‖_∞ ‖δ²g‖₂`, `‖δg‖₆ ‖δ²g‖₃ ≤ 144 ‖g‖_∞ ‖δ³g‖₂`, `‖δg‖₆³ ≤ 1728 ‖g‖_∞² ‖δ³g‖₂`, and
`Mᵢ ≤ (4j)^(j²) M₀^(1 - i/j) Mⱼ^(i/j)`.

These are discrete forms of the Gagliardo–Nirenberg interpolation inequalities
(L. Nirenberg, *On elliptic partial differential equations*, Ann. Sc. Norm. Sup. Pisa 13 (1959),
Lecture II). Norms are `MeasureTheory.eLpNorm`, valued in `ℝ≥0∞`; all of them are finite here
(`stepNorm_lt_top`), and every inequality holds when some of the norms vanish. The unnormalized difference
is used; the normalized difference `(g (· + h) - g) / |h|` multiplies `Mᵢ` by `|h|^(-i)`, and every
inequality here is homogeneous under that scaling.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProjectiveFaces.Interpolation

section Generic

variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E]

theorem hasCompactSupport_of_zero {F : Type*} [Zero F] {f : V → E} {f' : V → F}
    (hf : HasCompactSupport f) (h : ∀ x, f x = 0 → f' x = 0) : HasCompactSupport f' :=
  hf.mono fun x hx h0 => hx (h x h0)

theorem continuous_fwdDiff {f : V → E} (hf : Continuous f) (h : V) : Continuous (fwdDiff h f) :=
  (hf.comp (continuous_add_const h)).sub hf

theorem hasCompactSupport_fwdDiff {f : V → E} (hf : HasCompactSupport f) (h : V) :
    HasCompactSupport (fwdDiff h f) := by
  have e : fwdDiff h f = f ∘ (Homeomorph.addRight h) - f := by
    ext x; simp [fwdDiff]
  rw [e]; exact (hf.comp_homeomorph _).sub hf

theorem continuous_iterate_fwdDiff {f : V → E} (hf : Continuous f) (h : V) (n : ℕ) :
    Continuous ((fwdDiff h)^[n] f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact continuous_fwdDiff ih h

theorem hasCompactSupport_iterate_fwdDiff {f : V → E} (hf : HasCompactSupport f) (h : V) (n : ℕ) :
    HasCompactSupport ((fwdDiff h)^[n] f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact hasCompactSupport_fwdDiff ih h

end Generic

variable {V W : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {μ : Measure V} [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]

omit [μ.IsAddRightInvariant] in
/-- For continuous compactly supported `f` and `p > 0`, `‖f‖_p ^ p = ∫ ‖f‖ ^ p`. -/
theorem eLpNorm_rpow_eq_ofReal_integral {f : V → W} (hf : Continuous f) (hfc : HasCompactSupport f)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  rw [eLpNorm_eq_eLpNorm' (by simpa using hp) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp,
    ofReal_integral_eq_lintegral_ofReal]
  · congr 1; ext x; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  · exact (hf.norm.rpow_const fun _ => Or.inr hp.le).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hfc fun x hx => by simp [hx, hp.ne'])
  · exact Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _

/-- Summation by parts and Hölder. For continuous compactly supported `w`, `z = δ w`, `p > 2` and
exponents with `1/r₁ + (p-2)/p + 1/r₂ = 1` (encoded as two Hölder triples),
`‖z‖_p ^ p ≤ 2p ‖w‖_{r₁} ‖z‖_p ^ (p-2) ‖δ z‖_{r₂}`. -/
theorem summation_by_parts_bound {w : V → W} (hw : Continuous w) (hwc : HasCompactSupport w) (h : V)
    {p : ℝ} (hp : 2 < p) {r₁ r₂ s : ℝ≥0∞}
    [ENNReal.HolderTriple r₁ (ENNReal.ofReal (p / (p - 2))) s] [ENNReal.HolderTriple s r₂ 1] :
    eLpNorm (fwdDiff h w) (ENNReal.ofReal p) μ ^ p ≤
      ENNReal.ofReal (2 * p) * eLpNorm w r₁ μ *
        eLpNorm (fwdDiff h w) (ENNReal.ofReal p) μ ^ (p - 2) *
        eLpNorm (fwdDiff h (fwdDiff h w)) r₂ μ := by
  set z := fwdDiff h w with hz_def
  set y := fwdDiff h z with hy_def
  set q := p - 2 with hq_def
  have hq : 0 < q := by linarith
  have hzc : Continuous z := continuous_fwdDiff hw h
  have hzs : HasCompactSupport z := hasCompactSupport_fwdDiff hwc h
  have hyc : Continuous y := continuous_fwdDiff hzc h
  let φ : V → W := fun x => ‖z x‖ ^ q • z x
  let ψ : V → W := fun x => φ (x - h)
  have hφc : Continuous φ := (hzc.norm.rpow_const fun _ => Or.inr hq.le).smul hzc
  have hφs : HasCompactSupport φ := hasCompactSupport_of_zero hzs fun x hx => by simp [φ, hx]
  have hψc : Continuous ψ := hφc.comp ((continuous_id.sub continuous_const))
  have i1 : Integrable (fun x => inner ℝ (w (x + h)) (φ x)) μ :=
    ((hw.comp (continuous_add_const h)).inner hφc).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hφs fun x hx => by simp [hx])
  have i2 : Integrable (fun x => inner ℝ (w x) (φ x)) μ :=
    (hw.inner hφc).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hwc fun x hx => by simp [hx])
  have i3 : Integrable (fun x => inner ℝ (w x) (ψ x)) μ :=
    (hw.inner hψc).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hwc fun x hx => by simp [hx])
  let A : V → ℝ := fun x => ‖z (x - h)‖ ^ q + ‖z x‖ ^ q
  have hAc : Continuous A :=
    ((hzc.comp ((continuous_id.sub continuous_const))).norm.rpow_const fun _ => Or.inr hq.le).add
      (hzc.norm.rpow_const fun _ => Or.inr hq.le)
  let G : V → ℝ := fun x => (‖w x‖ * A x) * ‖y (x - h)‖
  have hGc : Continuous G := (hw.norm.mul hAc).mul (hyc.comp ((continuous_id.sub continuous_const))).norm
  have iG : Integrable G μ := hGc.integrable_of_hasCompactSupport
    (hasCompactSupport_of_zero hwc fun x hx => by simp [G, hx])
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    have : 0 ≤ A x := by positivity
    positivity
  -- the real inequality, by summation by parts
  have hreal : ∫ x, ‖z x‖ ^ p ∂μ ≤ p * ∫ x, G x ∂μ := by
    have e1 : ∫ x, ‖z x‖ ^ p ∂μ =
        ∫ x, inner ℝ (w (x + h)) (φ x) ∂μ - ∫ x, inner ℝ (w x) (φ x) ∂μ := by
      rw [← integral_sub i1 i2]
      congr 1; ext x
      rw [← inner_sub_left]
      change ‖z x‖ ^ p = inner ℝ (z x) (‖z x‖ ^ q • z x)
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, show p = q + 2 by rw [hq_def]; ring,
        Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_two]
    have e2 : ∫ x, inner ℝ (w (x + h)) (φ x) ∂μ = ∫ x, inner ℝ (w x) (ψ x) ∂μ := by
      rw [← integral_add_right_eq_self (μ := μ) (fun x => inner ℝ (w x) (ψ x)) h]
      simp [ψ]
    rw [e1, e2, ← integral_sub i3 i2, ← integral_const_mul]
    refine integral_mono (i3.sub i2) (iG.const_mul p) fun x => ?_
    change inner ℝ (w x) (ψ x) - inner ℝ (w x) (φ x) ≤ p * G x
    rw [← inner_sub_right]
    have hy' : ‖z (x - h) - z x‖ = ‖y (x - h)‖ := by
      rw [norm_sub_rev]; simp [hy_def, fwdDiff]
    calc inner ℝ (w x) (ψ x - φ x) ≤ ‖w x‖ * ‖ψ x - φ x‖ := real_inner_le_norm _ _
      _ ≤ ‖w x‖ * ((2 + q) * (‖z (x - h)‖ ^ q + ‖z x‖ ^ q) * ‖z (x - h) - z x‖) :=
          mul_le_mul_of_nonneg_left (norm_rpow_smul_sub_le _ _ hq.le) (norm_nonneg _)
      _ = p * G x := by
          rw [hy', show 2 + q = p by rw [hq_def]; ring]; simp only [G, A]; ring
  -- the integral of G as an L¹ norm
  have hG1 : ENNReal.ofReal (∫ x, G x ∂μ) = eLpNorm G 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hGc.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal iG (Filter.Eventually.of_forall hG0)]
    congr 1; ext x; rw [Real.eNorm_eq_ofReal (hG0 x)]
  -- Hölder
  set M := eLpNorm z (ENNReal.ofReal p) μ with hM_def
  have hm1 : 1 ≤ ENNReal.ofReal (p / q) := by
    rw [ENNReal.one_le_ofReal, one_le_div hq]; linarith
  have hmq : ENNReal.ofReal (p / q) * ENNReal.ofReal q = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hq.ne']
  have hzq : eLpNorm (fun x => ‖z x‖ ^ q) (ENNReal.ofReal (p / q)) μ = M ^ q := by
    rw [eLpNorm_norm_rpow z hzc.aestronglyMeasurable hq, hmq]
  have hzq' : eLpNorm (fun x => ‖z (x - h)‖ ^ q) (ENNReal.ofReal (p / q)) μ = M ^ q := by
    rw [← hzq]
    exact eLpNorm_comp_measurePreserving (g := fun x => ‖z x‖ ^ q)
      (hzc.norm.rpow_const fun _ => Or.inr hq.le).aestronglyMeasurable
      (measurePreserving_sub_right μ h)
  have hA : eLpNorm A (ENNReal.ofReal (p / q)) μ ≤ 2 * M ^ q := by
    have := eLpNorm_add_le (μ := μ) (f := fun x => ‖z (x - h)‖ ^ q) (g := fun x => ‖z x‖ ^ q) hm1
    rw [hzq', hzq, ← two_mul] at this
    exact this
  have hyn : eLpNorm (fun x => ‖y (x - h)‖) r₂ μ = eLpNorm y r₂ μ := by
    have hc : Continuous fun x => y (x - h) := hyc.comp (continuous_id.sub continuous_const)
    rw [eLpNorm_norm (fun x => y (x - h)) hc.aestronglyMeasurable]
    exact eLpNorm_comp_measurePreserving (g := y) hyc.aestronglyMeasurable
      (measurePreserving_sub_right μ h)
  have H1 : eLpNorm G 1 μ ≤ ((1 : NNReal) : ℝ≥0∞) * eLpNorm (fun x => ‖w x‖ * A x) s μ *
      eLpNorm (fun x => ‖y (x - h)‖) r₂ μ :=
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a b : ℝ => a * b) 1 continuous_mul
      (hw.norm.mul hAc).aestronglyMeasurable
      (hyc.comp ((continuous_id.sub continuous_const))).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp [norm_mul])
  have H2 : eLpNorm (fun x => ‖w x‖ * A x) s μ ≤ ((1 : NNReal) : ℝ≥0∞) *
      eLpNorm (fun x => ‖w x‖) r₁ μ * eLpNorm A (ENNReal.ofReal (p / q)) μ :=
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a b : ℝ => a * b) 1 continuous_mul
      hw.norm.aestronglyMeasurable hAc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp [norm_mul])
  rw [eLpNorm_norm _ hw.aestronglyMeasurable] at H2
  rw [hyn] at H1
  simp only [ENNReal.coe_one, one_mul] at H1 H2
  have hGb : eLpNorm G 1 μ ≤ eLpNorm w r₁ μ * (2 * M ^ q) * eLpNorm y r₂ μ := by
    calc eLpNorm G 1 μ ≤ eLpNorm (fun x => ‖w x‖ * A x) s μ * eLpNorm y r₂ μ := H1
      _ ≤ eLpNorm w r₁ μ * eLpNorm A (ENNReal.ofReal (p / q)) μ * eLpNorm y r₂ μ := by
          gcongr
      _ ≤ eLpNorm w r₁ μ * (2 * M ^ q) * eLpNorm y r₂ μ := by gcongr
  calc M ^ p = ENNReal.ofReal (∫ x, ‖z x‖ ^ p ∂μ) :=
        eLpNorm_rpow_eq_ofReal_integral hzc hzs (by linarith)
    _ ≤ ENNReal.ofReal (p * ∫ x, G x ∂μ) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal p * eLpNorm G 1 μ := by rw [ENNReal.ofReal_mul (by linarith), hG1]
    _ ≤ ENNReal.ofReal p * (eLpNorm w r₁ μ * (2 * M ^ q) * eLpNorm y r₂ μ) := by gcongr
    _ = ENNReal.ofReal (2 * p) * eLpNorm w r₁ μ * M ^ q * eLpNorm y r₂ μ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]; ring

/-! ### The interpolation scale `Mᵢ = ‖δⁱ g‖_{2j/i}` -/

/-- The exponent `2j/i` in `ℝ≥0∞`; for `j ≥ 1` it equals `∞` at `i = 0`. -/
noncomputable def stepExponent (j i : ℕ) : ℝ≥0∞ := 2 * (j : ℝ≥0∞) / (i : ℝ≥0∞)

/-- `Mᵢ = ‖δⁱ g‖_{2j/i}` with `δ = fwdDiff h`; for `j ≥ 1`, `M₀ = ‖g‖_∞` (`stepNorm_zero`) and
`Mⱼ = ‖δʲ g‖₂` (`stepNorm_self`). -/
noncomputable def stepNorm (μ : Measure V) (h : V) (g : V → W) (j i : ℕ) : ℝ≥0∞ :=
  eLpNorm ((fwdDiff h)^[i] g) (stepExponent j i) μ

theorem stepExponent_eq_ofReal (j : ℕ) {i : ℕ} (hi : i ≠ 0) :
    stepExponent j i = ENNReal.ofReal (2 * j / i) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi
  rw [stepExponent, ENNReal.ofReal_div_of_pos hi', ENNReal.ofReal_mul (by norm_num)]
  simp

theorem inv_stepExponent {j : ℕ} (hj : j ≠ 0) (i : ℕ) :
    (stepExponent j i)⁻¹ = ENNReal.ofReal (i / (2 * j)) := by
  have hj' : (0 : ℝ) < 2 * j := by positivity
  rw [stepExponent, ENNReal.inv_div (Or.inl (by simp)) (Or.inr (by simp [hj])),
    ENNReal.ofReal_div_of_pos hj', ENNReal.ofReal_mul (by norm_num)]
  simp

omit [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
  [BorelSpace V] in
/-- `M₀ = ‖g‖_∞` when `j ≥ 1`. -/
theorem stepNorm_zero (h : V) (g : V → W) {j : ℕ} (hj : j ≠ 0) :
    stepNorm μ h g j 0 = eLpNorm g ∞ μ := by
  simp [stepNorm, stepExponent, ENNReal.div_zero, hj]

omit [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
  [BorelSpace V] in
/-- `Mⱼ = ‖δʲ g‖₂` when `j ≥ 1`. -/
theorem stepNorm_self (h : V) (g : V → W) {j : ℕ} (hj : j ≠ 0) :
    stepNorm μ h g j j = eLpNorm ((fwdDiff h)^[j] g) 2 μ := by
  rw [stepNorm, stepExponent, ENNReal.mul_div_cancel_right (by simp [hj]) (by simp)]

omit [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [μ.IsAddRightInvariant] in
/-- Every `Mᵢ` is finite. -/
theorem stepNorm_lt_top {g : V → W} (hg : Continuous g) (hgc : HasCompactSupport g) (h : V)
    (j i : ℕ) : stepNorm μ h g j i < ∞ :=
  ((continuous_iterate_fwdDiff hg h i).memLp_of_hasCompactSupport
    (hasCompactSupport_iterate_fwdDiff hgc h i)).eLpNorm_lt_top

/-- **Discrete interpolation step.** For a continuous compactly supported `g`, `h ∈ V` and
`1 ≤ i = k + 1 ≤ j - 1`, `Mᵢ² ≤ 4j Mᵢ₋₁ Mᵢ₊₁` where `M₀ = ‖g‖_∞` and `Mᵢ = ‖δⁱ g‖_{2j/i}`.
Proof: summation by parts and Hölder's inequality with exponents `2j/(i-1)`, `j/(j-i)`, `2j/(i+1)`.
The constant is `2p` with `p = 2j/i`, bounded by `4j`. -/
theorem stepInterpolation {g : V → W} (hg : Continuous g) (hgc : HasCompactSupport g) (h : V)
    {j k : ℕ} (hk : k + 2 ≤ j) :
    stepNorm μ h g j (k + 1) ^ 2 ≤
      4 * (j : ℝ≥0∞) * stepNorm μ h g j k * stepNorm μ h g j (k + 2) := by
  set w := (fwdDiff h)^[k] g with hw_def
  have hwc : Continuous w := continuous_iterate_fwdDiff hg h k
  have hws : HasCompactSupport w := hasCompactSupport_iterate_fwdDiff hgc h k
  have e1 : (fwdDiff h)^[k + 1] g = fwdDiff h w := Function.iterate_succ_apply' _ _ _
  have e2 : (fwdDiff h)^[k + 2] g = fwdDiff h (fwdDiff h w) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hj0 : j ≠ 0 := by omega
  have hjR : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
  have hkj : (k : ℝ) + 2 ≤ j := by exact_mod_cast hk
  set p : ℝ := 2 * j / ((k : ℝ) + 1) with hp_def
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hp : 2 < p := by rw [hp_def, lt_div_iff₀ hk1]; linarith
  have hpE : stepExponent j (k + 1) = ENNReal.ofReal p := by
    rw [stepExponent_eq_ofReal j (by omega)]; push_cast; rfl
  have hp2 : 0 < p - 2 := by linarith
  set s : ℝ≥0∞ := (ENNReal.ofReal ((2 * j - k - 2) / (2 * j)))⁻¹ with hs_def
  have hs0 : (0 : ℝ) ≤ (2 * j - k - 2) / (2 * j) := div_nonneg (by linarith) (by positivity)
  have T1 : ENNReal.HolderTriple (stepExponent j k) (ENNReal.ofReal (p / (p - 2))) s := by
    refine ⟨?_⟩
    rw [inv_stepExponent hj0, ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) hp2), hs_def,
      inv_inv, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [hp_def]
    field_simp
    ring
  have T2 : ENNReal.HolderTriple s (stepExponent j (k + 2)) 1 := by
    refine ⟨?_⟩
    rw [inv_stepExponent hj0, hs_def, inv_inv, inv_one, ← ENNReal.ofReal_add hs0 (by positivity),
      ← ENNReal.ofReal_one]
    congr 1
    field_simp
    push_cast
    ring
  have core := summation_by_parts_bound (μ := μ) hwc hws h hp (r₁ := stepExponent j k)
    (r₂ := stepExponent j (k + 2)) (s := s)
  simp only [stepNorm]
  rw [e1, e2, hpE]
  rw [← hw_def]
  set M := eLpNorm (fwdDiff h w) (ENNReal.ofReal p) μ with hM_def
  by_cases hM0 : M = 0
  · rw [hM0]; simp
  have hMtop : M ≠ ∞ := ((continuous_fwdDiff hwc h).memLp_of_hasCompactSupport
    (hasCompactSupport_fwdDiff hws h)).eLpNorm_lt_top.ne
  have hsplit : M ^ p = M ^ (p - 2) * M ^ 2 := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_add _ _ hM0 hMtop]; ring_nf
  have hne0 : M ^ (p - 2) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hM0) hMtop).ne'
  have hnetop : M ^ (p - 2) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp2.le hMtop
  rw [hsplit] at core
  have core' : M ^ (p - 2) * M ^ 2 ≤ M ^ (p - 2) * (ENNReal.ofReal (2 * p) *
      eLpNorm w (stepExponent j k) μ * eLpNorm (fwdDiff h (fwdDiff h w)) (stepExponent j (k + 2)) μ) := by
    calc _ ≤ _ := core
      _ = _ := by ring
  have hc := (ENNReal.mul_le_mul_iff_right hne0 hnetop).1 core'
  refine hc.trans ?_
  have h2p : ENNReal.ofReal (2 * p) ≤ 4 * (j : ℝ≥0∞) := by
    have : ENNReal.ofReal (4 * j) = 4 * (j : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [← this]
    apply ENNReal.ofReal_le_ofReal
    rw [hp_def, mul_div_assoc', div_le_iff₀ hk1]
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  gcongr

/-- **Order two.** `‖δg‖₄² ≤ 8 ‖g‖_∞ ‖δ²g‖₂`. -/
theorem orderTwo {g : V → W} (hg : Continuous g) (hgc : HasCompactSupport g) (h : V) :
    eLpNorm (fwdDiff h g) 4 μ ^ 2 ≤
      8 * eLpNorm g ∞ μ * eLpNorm (fwdDiff h (fwdDiff h g)) 2 μ := by
  have H := stepInterpolation (μ := μ) hg hgc h (j := 2) (k := 0) le_rfl
  rw [stepNorm_zero h g (by norm_num)] at H
  have e : stepNorm μ h g 2 2 = eLpNorm (fwdDiff h (fwdDiff h g)) 2 μ := stepNorm_self h g (by norm_num)
  have e1 : stepNorm μ h g 2 1 = eLpNorm (fwdDiff h g) 4 μ := by
    rw [stepNorm, stepExponent_eq_ofReal 2 (by norm_num)]; norm_num
  rw [e, e1] at H
  calc _ ≤ _ := H
    _ = _ := by norm_num

/-- The two steps at order three: `‖δg‖₆² ≤ 12 ‖g‖_∞ ‖δ²g‖₃` and `‖δ²g‖₃² ≤ 12 ‖δg‖₆ ‖δ³g‖₂`. -/
theorem orderThree_steps {g : V → W} (hg : Continuous g) (hgc : HasCompactSupport g) (h : V) :
    eLpNorm (fwdDiff h g) 6 μ ^ 2 ≤
        12 * eLpNorm g ∞ μ * eLpNorm (fwdDiff h (fwdDiff h g)) 3 μ ∧
      eLpNorm (fwdDiff h (fwdDiff h g)) 3 μ ^ 2 ≤
        12 * eLpNorm (fwdDiff h g) 6 μ * eLpNorm (fwdDiff h (fwdDiff h (fwdDiff h g))) 2 μ := by
  have H1 := stepInterpolation (μ := μ) hg hgc h (j := 3) (k := 0) (by norm_num)
  have H2 := stepInterpolation (μ := μ) hg hgc h (j := 3) (k := 1) le_rfl
  rw [stepNorm_zero h g (by norm_num)] at H1
  have e1 : stepNorm μ h g 3 1 = eLpNorm (fwdDiff h g) 6 μ := by
    rw [stepNorm, stepExponent_eq_ofReal 3 (by norm_num)]; norm_num
  have e2 : stepNorm μ h g 3 2 = eLpNorm (fwdDiff h (fwdDiff h g)) 3 μ := by
    rw [stepNorm, stepExponent_eq_ofReal 3 (by norm_num)]; norm_num
  have e3 : stepNorm μ h g 3 3 = eLpNorm (fwdDiff h (fwdDiff h (fwdDiff h g))) 2 μ :=
    stepNorm_self h g (by norm_num)
  rw [e1, e2] at H1
  rw [e1, e2, e3] at H2
  constructor
  · calc _ ≤ _ := H1
      _ = _ := by norm_num
  · calc _ ≤ _ := H2
      _ = _ := by norm_num

/-- **Order three, mixed product.** `‖δg‖₆ ‖δ²g‖₃ ≤ 144 ‖g‖_∞ ‖δ³g‖₂`. -/
theorem orderThree_mixed {g : V → W} (hg : Continuous g) (hgc : HasCompactSupport g) (h : V) :
    eLpNorm (fwdDiff h g) 6 μ * eLpNorm (fwdDiff h (fwdDiff h g)) 3 μ ≤
      144 * eLpNorm g ∞ μ * eLpNorm (fwdDiff h (fwdDiff h (fwdDiff h g))) 2 μ := by
  obtain ⟨H1, H2⟩ := orderThree_steps (μ := μ) hg hgc h
  set M0 := eLpNorm g ∞ μ
  set M1 := eLpNorm (fwdDiff h g) 6 μ
  set M2 := eLpNorm (fwdDiff h (fwdDiff h g)) 3 μ
  set M3 := eLpNorm (fwdDiff h (fwdDiff h (fwdDiff h g))) 2 μ
  have hfin : ∀ (f : V → W) (r : ℝ≥0∞), Continuous f → HasCompactSupport f → eLpNorm f r μ ≠ ∞ :=
    fun f r hf hfc => (hf.memLp_of_hasCompactSupport hfc).eLpNorm_lt_top.ne
  have h1 : M1 ≠ ∞ := hfin _ _ (continuous_fwdDiff hg h) (hasCompactSupport_fwdDiff hgc h)
  have h2 : M2 ≠ ∞ := hfin _ _ (continuous_fwdDiff (continuous_fwdDiff hg h) h)
    (hasCompactSupport_fwdDiff (hasCompactSupport_fwdDiff hgc h) h)
  by_cases h0 : M1 * M2 = 0
  · rw [h0]; simp
  have hprod : (M1 * M2) * (M1 * M2) ≤ (M1 * M2) * (144 * M0 * M3) := by
    calc (M1 * M2) * (M1 * M2) = M1 ^ 2 * M2 ^ 2 := by ring
      _ ≤ (12 * M0 * M2) * (12 * M1 * M3) := by gcongr
      _ = (M1 * M2) * (144 * M0 * M3) := by ring
  exact (ENNReal.mul_le_mul_iff_right h0 (ENNReal.mul_ne_top h1 h2)).1 hprod

/-- **Order three, cubic product.** `‖δg‖₆³ ≤ 1728 ‖g‖_∞² ‖δ³g‖₂`. -/
theorem orderThree_cubic {g : V → W} (hg : Continuous g) (hgc : HasCompactSupport g) (h : V) :
    eLpNorm (fwdDiff h g) 6 μ ^ 3 ≤
      1728 * eLpNorm g ∞ μ ^ 2 * eLpNorm (fwdDiff h (fwdDiff h (fwdDiff h g))) 2 μ := by
  obtain ⟨H1, -⟩ := orderThree_steps (μ := μ) hg hgc h
  have Hm := orderThree_mixed (μ := μ) hg hgc h
  calc eLpNorm (fwdDiff h g) 6 μ ^ 3 = eLpNorm (fwdDiff h g) 6 μ * eLpNorm (fwdDiff h g) 6 μ ^ 2 := by
        ring
    _ ≤ eLpNorm (fwdDiff h g) 6 μ *
        (12 * eLpNorm g ∞ μ * eLpNorm (fwdDiff h (fwdDiff h g)) 3 μ) := by gcongr
    _ = 12 * eLpNorm g ∞ μ *
        (eLpNorm (fwdDiff h g) 6 μ * eLpNorm (fwdDiff h (fwdDiff h g)) 3 μ) := by ring
    _ ≤ 12 * eLpNorm g ∞ μ *
        (144 * eLpNorm g ∞ μ * eLpNorm (fwdDiff h (fwdDiff h (fwdDiff h g))) 2 μ) := by gcongr
    _ = _ := by ring

/-- **Log-convexity of the scale.** For `j ≥ 1` and `0 ≤ i ≤ j`,
`Mᵢ ≤ (4j)^(j²) ‖g‖_∞^(1 - i/j) ‖δʲ g‖₂^(i/j)`, with real exponents and `0 ^ 0 = 1`. The sharper
constant `(4j)^(i(j-i)/2)` is what the proof gives. -/
theorem stepNorm_le_interpolate {g : V → W} (hg : Continuous g) (hgc : HasCompactSupport g) (h : V)
    {j i : ℕ} (hj : j ≠ 0) (hij : i ≤ j) :
    stepNorm μ h g j i ≤ (4 * (j : ℝ≥0∞)) ^ (j ^ 2) * eLpNorm g ∞ μ ^ (1 - (i : ℝ) / j) *
      eLpNorm ((fwdDiff h)^[j] g) 2 μ ^ ((i : ℝ) / j) := by
  let m : ℕ → ℝ := fun k => (stepNorm μ h g j k).toReal
  have hfin : ∀ k, stepNorm μ h g j k ≠ ∞ := fun k => (stepNorm_lt_top hg hgc h j k).ne
  have hm0 : ∀ k, 0 ≤ m k := fun k => ENNReal.toReal_nonneg
  have hC : (1 : ℝ) ≤ 4 * j := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
    linarith
  have hstep : ∀ k, k + 2 ≤ j → m (k + 1) ^ 2 ≤ (4 * j) * m k * m (k + 2) := by
    intro k hk
    have H := stepInterpolation (μ := μ) hg hgc h hk
    have H' := ENNReal.toReal_mono (by finiteness [hfin k, hfin (k + 2)]) H
    simpa [m, ENNReal.toReal_mul, ENNReal.toReal_pow] using H'
  have L := logConvex_of_step hC hm0 hstep hij
  have hjR : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have ha : 0 ≤ 1 - (i : ℝ) / j := by rw [sub_nonneg, div_le_one hjR]; exact hij'
  have hb : 0 ≤ (i : ℝ) / j := by positivity
  have hexp : (i : ℝ) * ((j : ℝ) - i) / 2 ≤ ((j ^ 2 : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ i := by positivity
    nlinarith
  have L2 : m i ≤ (4 * j : ℝ) ^ (j ^ 2) * m 0 ^ (1 - (i : ℝ) / j) * m j ^ ((i : ℝ) / j) := by
    refine L.trans ?_
    gcongr
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hC hexp
  rw [← stepNorm_zero (μ := μ) h g hj, ← stepNorm_self (μ := μ) h g hj]
  rw [← ENNReal.ofReal_toReal (hfin i), ← ENNReal.ofReal_toReal (hfin 0),
    ← ENNReal.ofReal_toReal (hfin j)]
  refine (ENNReal.ofReal_le_ofReal L2).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (hm0 0) ha, ENNReal.ofReal_rpow_of_nonneg (hm0 j) hb,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num)]
  simp [m]

/-- A vanishing neighbour forces a vanishing middle term: if `k + 2 ≤ j` and `Mₖ = 0` or `Mₖ₊₂ = 0`,
then `Mₖ₊₁ = 0`. -/
theorem stepNorm_eq_zero_of_neighbour {g : V → W} (hg : Continuous g) (hgc : HasCompactSupport g)
    (h : V) {j k : ℕ} (hk : k + 2 ≤ j)
    (hz : stepNorm μ h g j k = 0 ∨ stepNorm μ h g j (k + 2) = 0) :
    stepNorm μ h g j (k + 1) = 0 := by
  have H := stepInterpolation (μ := μ) hg hgc h hk
  rcases hz with hz | hz <;> rw [hz] at H <;> simpa using H

end ProjectiveFaces.Interpolation
