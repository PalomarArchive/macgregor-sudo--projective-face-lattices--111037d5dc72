module

public import ProjectiveFaces.Nested.Basic
public import ProjectiveFaces.Nested.Segment

/-!
# Elementary tools for the one-step inequality

* Measurability of forward differences, the crude bound `‖δ_h^k f‖ ≤ 2^k sup ‖f‖`, and the passage from a
  bound on `∫ ‖f‖²` to an `L²` bound.
* `fwdDiff_iter_congr`: a forward difference at `y` only sees the values at `y + m h`, `m ≤ n`.
* `exists_eLpNorm_lowOrder`: the local bounds `DiffBoundAt g Ω i` for `1 ≤ i < j` at a point `x₀`, in
  `L²`-norm form on every ball of radius at most a common `r` around `x₀` and for every step `‖h‖ ≤ r`.
-/

@[expose] public section

open MeasureTheory Metric Finset
open scoped ENNReal

namespace ProjectiveFaces.Nested

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `∫ ‖f‖² = ‖f‖_{L²}²` as real numbers (both sides are `0` when `f` is not square integrable). -/
theorem integral_norm_sq_eq_toReal {E : Type*} [NormedAddCommGroup E] {f : V → E}
    {μ : Measure V} (hf : AEStronglyMeasurable f μ) :
    ∫ y, ‖f y‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity)
    (show AEStronglyMeasurable (fun y => ‖f y‖ ^ 2) μ from (continuous_pow 2).comp_aestronglyMeasurable hf.norm),
    ← ENNReal.toReal_pow, eLpNorm_two_sq hf]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem stronglyMeasurable_fwdDiff_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} (hf : StronglyMeasurable f) (h : V) (k : ℕ) :
    StronglyMeasurable ((fwdDiff h)^[k] f) := by
  have e : (fwdDiff h)^[k] f = ∑ m ∈ range (k + 1), fun y =>
      ((-1 : ℤ) ^ (k - m) * (k.choose m : ℤ)) • f (y + m • h) := by
    funext y; rw [Finset.sum_apply]; exact fwdDiff_iter_eq_sum_shift h f k y
  rw [e]
  refine Finset.stronglyMeasurable_sum _ fun m _ => ?_
  have : StronglyMeasurable fun y => f (y + m • h) := hf.comp_measurable (measurable_add_const _)
  exact this.const_smul ((-1 : ℤ) ^ (k - m) * (k.choose m : ℤ))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Crude bound `‖δ_h^k f x‖ ≤ 2^k M` from `‖f‖ ≤ M` at the points `x + m h`, `m ≤ k`. -/
theorem norm_fwdDiff_iter_le_pow_two {E : Type*} [NormedAddCommGroup E] (f : V → E) (h : V)
    {M : ℝ} : ∀ (k : ℕ) (x : V), (∀ m ≤ k, ‖f (x + m • h)‖ ≤ M) →
      ‖(fwdDiff h)^[k] f x‖ ≤ 2 ^ k * M
  | 0, x, hx => by simpa using hx 0 le_rfl
  | k + 1, x, hx => by
    rw [Function.iterate_succ_apply']
    show ‖(fwdDiff h)^[k] f (x + h) - (fwdDiff h)^[k] f x‖ ≤ _
    have h1 := norm_fwdDiff_iter_le_pow_two f h k (x + h) fun m hm => by
      have e : x + (m + 1) • h = x + h + m • h := by rw [succ_nsmul]; abel
      have := hx (m + 1) (by omega)
      rwa [e] at this
    have h2 := norm_fwdDiff_iter_le_pow_two f h k x fun m hm => hx m (by omega)
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 ^ k * M + 2 ^ k * M := add_le_add h1 h2
      _ = _ := by ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- An `L²` bound from a bound on `∫ ‖f‖²`, for an essentially bounded `f` on a finite measure. -/
theorem eLpNorm_le_of_integral_le {E : Type*} [NormedAddCommGroup E]
    {f : V → E} {μ : Measure V} [IsFiniteMeasure μ] (hf : AEStronglyMeasurable f μ) {M : ℝ}
    (hM : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) {c : ℝ} (hc : 0 ≤ c) (hI : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ c ^ 2) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal c := by
  have hmem : MemLp f ((2 : ℕ) : ℝ≥0∞) μ := MemLp.of_bound hf M hM
  have hint := hmem.integrable_norm_pow two_ne_zero
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq hf, ← ENNReal.ofReal_pow hc]
  calc ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ => by positivity)]
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hI

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A forward difference at `y` depends only on the values at `y + m h`, `m ≤ n`. -/
theorem fwdDiff_iter_congr {E : Type*} [NormedAddCommGroup E] {f g : V → E} (h y : V) (n : ℕ)
    (hfg : ∀ m ≤ n, f (y + m • h) = g (y + m • h)) :
    (fwdDiff h)^[n] f y = (fwdDiff h)^[n] g y := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hfg k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

/-- The local bound of order `i ≥ 1` at `x₀`, in `L²`-norm form on all balls of radius `≤ r`. -/
theorem exists_eLpNorm_of_diffBoundAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V → E} {Ω : Set V} (hgm : StronglyMeasurable g) (hgc : ContinuousOn g Ω) {i : ℕ}
    (hD : DiffBoundAt g Ω i) {x₀ : V} (hx₀ : x₀ ∈ Ω) :
    ∃ r > 0, ∃ c : ℝ, 0 ≤ c ∧ ∀ h : V, ‖h‖ ≤ r → ∀ t ≤ r,
      eLpNorm ((fwdDiff h)^[i] g) 2 (volume.restrict (ball x₀ t)) ≤ ENNReal.ofReal (c * ‖h‖ ^ i) := by
  obtain ⟨r₁, hr₁, C₁, hball₁, hC₁⟩ := hD x₀ hx₀
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (2 * r₁)).exists_bound_of_continuousOn
    (hgc.mono hball₁)
  have hi1 : (0 : ℝ) < i + 1 := by positivity
  set r := r₁ / (i + 1) with hr
  have hr0 : 0 < r := by positivity
  have hrr₁ : r ≤ r₁ := div_le_self hr₁.le (by linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i])
  have hir : (i : ℝ) * r ≤ r₁ := by
    rw [hr, mul_div_assoc', div_le_iff₀ hi1]; nlinarith
  refine ⟨r, hr0, Real.sqrt (max C₁ 0), Real.sqrt_nonneg _, fun h hh t ht => ?_⟩
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball (ht.trans hrr₁))
    le_rfl)).trans ?_
  have : IsFiniteMeasure (volume.restrict (ball x₀ r₁)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine eLpNorm_le_of_integral_le
    (stronglyMeasurable_fwdDiff_iter hgm h _).aestronglyMeasurable (M := 2 ^ i * M) ?_
    (by positivity) ?_
  · refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
    refine norm_fwdDiff_iter_le_pow_two _ h _ x fun m hm => hM _ ?_
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hx
    have hmh : ‖m • h‖ ≤ i * r := by
      refine norm_nsmul_le.trans ?_
      have : (m : ℝ) ≤ i := by exact_mod_cast hm
      exact mul_le_mul this hh (norm_nonneg _) (Nat.cast_nonneg _)
    calc ‖x + m • h - x₀‖ = ‖(x - x₀) + m • h‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖m • h‖ := norm_add_le _ _
      _ ≤ 2 * r₁ := by linarith
  · refine (hC₁ h (hh.trans hrr₁)).trans ?_
    rw [mul_pow, Real.sq_sqrt (le_max_right _ _), ← pow_mul, mul_comm i 2]
    gcongr
    exact le_max_left _ _

/-- The local bounds of all orders `1 ≤ i < j` at `x₀`, with a common radius and constant. -/
theorem exists_eLpNorm_lowOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V → E} {Ω : Set V} (hgm : StronglyMeasurable g) (hgc : ContinuousOn g Ω) {j : ℕ}
    (hlow : ∀ i, 1 ≤ i → i < j → DiffBoundAt g Ω i) {x₀ : V} (hx₀ : x₀ ∈ Ω) :
    ∃ r > 0, ∃ c : ℝ, 0 ≤ c ∧ ∀ i, 1 ≤ i → i < j → ∀ h : V, ‖h‖ ≤ r → ∀ t ≤ r,
      eLpNorm ((fwdDiff h)^[i] g) 2 (volume.restrict (ball x₀ t)) ≤ ENNReal.ofReal (c * ‖h‖ ^ i) := by
  suffices H : ∀ n : ℕ, ∃ r > 0, ∃ c : ℝ, 0 ≤ c ∧ ∀ i, 1 ≤ i → i < j → i ≤ n → ∀ h : V,
      ‖h‖ ≤ r → ∀ t ≤ r,
        eLpNorm ((fwdDiff h)^[i] g) 2 (volume.restrict (ball x₀ t)) ≤ ENNReal.ofReal (c * ‖h‖ ^ i) by
    obtain ⟨r, hr, c, hc, H⟩ := H j
    exact ⟨r, hr, c, hc, fun i hi hij => H i hi hij hij.le⟩
  intro n
  induction n with
  | zero => exact ⟨1, one_pos, 0, le_rfl, fun i hi _ hin => absurd hi (by omega)⟩
  | succ n ih =>
    obtain ⟨r, hr, c, hc, H⟩ := ih
    by_cases hn : n + 1 < j
    · obtain ⟨r', hr', c', hc', H'⟩ :=
        exists_eLpNorm_of_diffBoundAt hgm hgc (hlow (n + 1) (by omega) hn) hx₀
      refine ⟨min r r', lt_min hr hr', max c c', le_max_of_le_left hc,
        fun i hi hij hin h hh t ht => ?_⟩
      have hpow : 0 ≤ ‖h‖ ^ i := by positivity
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · refine (H i hi hij (by omega) h (hh.trans (min_le_left _ _)) t
          (ht.trans (min_le_left _ _))).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
      · have : i = n + 1 := by omega
        subst this
        refine (H' h (hh.trans (min_le_right _ _)) t (ht.trans (min_le_right _ _))).trans
          (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpow
    · exact ⟨r, hr, c, hc, fun i hi hij hin => H i hi hij (by omega)⟩

end ProjectiveFaces.Nested
