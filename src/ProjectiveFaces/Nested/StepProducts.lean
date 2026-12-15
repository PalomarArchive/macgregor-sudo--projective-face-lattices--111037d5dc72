module

public import ProjectiveFaces.Nested.StepPointwise
public import ProjectiveFaces.Nested.Products

/-!
# The products of differences in `L²`

On a measurable set `K`, suppose the weights `expWeight U h x j i` of a continuous map `U` are bounded
by `β` for `i = 0` and by `λ ∑_{s ≤ j} ‖δ_h^i g (x + s h)‖` for `1 ≤ i ≤ j`, where `g` is continuous
with compact support. Hölder's inequality (`eLpNorm_tupleWeight_le`), translation invariance and the
discrete interpolation inequality (`Interpolation.stepNorm_le_interpolate`) bound the `L²(K)` norm of
`prodWeight U h · j` by a constant times `Λ · c ‖δ_h^j g‖₂`, where `Λ = β + c ‖g‖_∞` and
`c = λ (j + 1) (4j)^(j²)`, provided `Λ ≤ 1` (`eLpNorm_prodWeight_le`). This is the
Gagliardo–Nirenberg step of L. Nirenberg's difference-quotient method (*On elliptic partial
differential equations*, Ann. Sc. Norm. Pisa 13 (1959), Lecture II).
-/

@[expose] public section

open MeasureTheory Finset Metric
open scoped ENNReal

namespace ProjectiveFaces.Nested

open ProjectiveFaces.Interpolation

theorem stepExponent_self {j : ℕ} (hj : j ≠ 0) : stepExponent j j = 2 := by
  rw [stepExponent]
  exact ENNReal.mul_div_cancel_right (by simp [hj]) (by simp)

theorem stepExponent_zero {j : ℕ} (hj : j ≠ 0) : stepExponent j 0 = ⊤ := by
  rw [stepExponent, Nat.cast_zero, ENNReal.div_zero (by simp [hj])]

/-- The constant `λ (j + 1) (4j)^(j²)`. -/
noncomputable def prodGain (lam : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal lam * ((j : ℝ≥0∞) + 1) * (4 * (j : ℝ≥0∞)) ^ (j ^ 2)

theorem one_le_prodGain {lam : ℝ} (hlam : 1 ≤ lam) {j : ℕ} (hj : 1 ≤ j) : 1 ≤ prodGain lam j := by
  unfold prodGain
  have h1 : 1 ≤ ENNReal.ofReal lam := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hlam
  have h2 : (1 : ℝ≥0∞) ≤ (j : ℝ≥0∞) + 1 := le_add_self
  have h3 : (1 : ℝ≥0∞) ≤ (4 * (j : ℝ≥0∞)) ^ (j ^ 2) := by
    apply one_le_pow₀
    have : (1 : ℝ≥0∞) ≤ j := by exact_mod_cast hj
    calc (1 : ℝ≥0∞) ≤ j := this
      _ ≤ 4 * j := by
        calc (j : ℝ≥0∞) = 1 * j := (one_mul _).symm
          _ ≤ 4 * j := by gcongr; norm_num
  calc (1 : ℝ≥0∞) = 1 * 1 * 1 := by simp
    _ ≤ _ := by gcongr

theorem prodGain_ne_top (lam : ℝ) (j : ℕ) : prodGain lam j ≠ ⊤ := by
  unfold prodGain
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (by simp)))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Minkowski's inequality and translation invariance for a sum of translates. -/
theorem eLpNorm_shift_sum_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F}
    (hf : Continuous f) (h : V) (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure V}
    (hμ : μ ≤ volume) :
    eLpNorm (fun x => ∑ s ∈ range (n + 1), ‖f (x + s • h)‖) p μ ≤
      ((n : ℝ≥0∞) + 1) * eLpNorm f p volume := by
  have hfun : (fun x => ∑ s ∈ range (n + 1), ‖f (x + s • h)‖) =
      ∑ s ∈ range (n + 1), fun x => ‖f (x + s • h)‖ := by funext x; simp
  rw [hfun]
  refine (eLpNorm_sum_le hp).trans ?_
  have hterm : ∀ s ∈ range (n + 1), eLpNorm (fun x => ‖f (x + s • h)‖) p μ ≤ eLpNorm f p volume := by
    intro s _
    have hcs : Continuous fun x => f (x + s • h) := hf.comp (continuous_id.add continuous_const)
    refine (eLpNorm_mono_measure _ hμ).trans (le_of_eq ?_)
    rw [eLpNorm_norm _ hcs.aestronglyMeasurable]
    exact eLpNorm_comp_measurePreserving (g := f) hf.aestronglyMeasurable
      (measurePreserving_add_right volume (s • h))
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- **The products of differences in `L²`.** -/
theorem eLpNorm_prodWeight_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {U : V → E} (hU : Continuous U) {g : V → EuclideanSpace ℝ ι} (hg : Continuous g)
    (hgc : HasCompactSupport g) {j : ℕ} (hj : 2 ≤ j) (h : V) {K : Set V} (hK : MeasurableSet K)
    {β lam : ℝ} (hβ : 0 ≤ β) (hlam : 1 ≤ lam)
    (hq0 : ∀ x ∈ K, expWeight U h x j 0 ≤ β)
    (hqi : ∀ x ∈ K, ∀ i, 1 ≤ i → i ≤ j →
      expWeight U h x j i ≤ lam * ∑ s ∈ range (j + 1), ‖(fwdDiff h)^[i] g (x + s • h)‖)
    (hsmall : ENNReal.ofReal β + prodGain lam j * eLpNorm g ⊤ volume ≤ 1) :
    eLpNorm (fun x => prodWeight U h x j) 2 (volume.restrict K) ≤
      (∑ k ∈ range (j - 1), ((j : ℝ≥0∞) + 1) ^ (k + 2) + ((j : ℝ≥0∞) + 1) ^ j) *
        (ENNReal.ofReal β + prodGain lam j * eLpNorm g ⊤ volume) *
        (prodGain lam j * eLpNorm ((fwdDiff h)^[j] g) 2 volume) := by
  have hj0 : j ≠ 0 := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  set μ := volume.restrict K with hμ
  set c := prodGain lam j with hc
  set N0 := eLpNorm g ⊤ volume
  set Nj := eLpNorm ((fwdDiff h)^[j] g) 2 volume
  set Λ := ENNReal.ofReal β + c * N0 with hΛ
  set Y := c * Nj with hY
  have hc1 : 1 ≤ c := one_le_prodGain hlam (by omega)
  have hc0 : c ≠ 0 := (lt_of_lt_of_le zero_lt_one hc1).ne'
  have hct : c ≠ ⊤ := prodGain_ne_top lam j
  set q : ℕ → V → ℝ := fun i x => expWeight U h x j i with hq
  have hqc : ∀ i, Continuous (q i) := fun i => continuous_expWeight hU h j i
  have hqm : ∀ i, AEStronglyMeasurable (q i) μ := fun i => (hqc i).aestronglyMeasurable
  have hq0' : ∀ i x, 0 ≤ q i x := fun i x => Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- the hypotheses of the Hölder lemma
  have hi : ∀ i ≤ j, eLpNorm (q i) (stepExponent j i) μ ≤
      Λ ^ (1 - (i : ℝ) / j) * Y ^ ((i : ℝ) / j) := by
    intro i hij
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · simp only [Nat.cast_zero, zero_div, sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one]
      rw [stepExponent_zero hj0, eLpNorm_exponent_top (hqm 0)]
      refine (eLpNormEssSup_le_of_ae_bound (ae_restrict_of_forall_mem hK fun x hx => ?_)).trans
        le_self_add
      rw [Real.norm_eq_abs, abs_of_nonneg (hq0' 0 x)]
      exact hq0 x hx
    · set p := stepExponent j i
      have hp1 : 1 ≤ p := one_le_stepExponent hj0 hij
      have hcg : Continuous ((fwdDiff h)^[i] g) := continuous_fwdDiff_iter hg h i
      have s1 : eLpNorm (q i) p μ ≤
          eLpNorm (lam • fun x => ∑ s ∈ range (j + 1), ‖(fwdDiff h)^[i] g (x + s • h)‖) p μ := by
        refine eLpNorm_mono_ae_real (hqm i) (ae_restrict_of_forall_mem hK fun x hx => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hq0' i x), Pi.smul_apply, smul_eq_mul]
        exact hqi x hx i hi1 hij
      have s2 := eLpNorm_const_smul_le (μ := μ) (p := p) (c := lam)
        (f := fun x => ∑ s ∈ range (j + 1), ‖(fwdDiff h)^[i] g (x + s • h)‖)
      have s3 := eLpNorm_shift_sum_le hcg h j hp1 (μ := μ) Measure.restrict_le_self
      have s4 := stepNorm_le_interpolate (μ := volume) hg hgc h hj0 hij
      rw [stepNorm] at s4
      have hlamE : ‖lam‖ₑ = ENNReal.ofReal lam := Real.eNorm_of_nonneg (by linarith)
      rw [hlamE] at s2
      set a : ℝ := 1 - (i : ℝ) / j
      set b : ℝ := (i : ℝ) / j
      have ha : 0 ≤ a := by
        simp only [a]; rw [sub_nonneg, div_le_one hjr]; exact_mod_cast hij
      have hb : 0 ≤ b := by positivity
      have hab : a + b = 1 := by simp only [a, b]; ring
      have key : ENNReal.ofReal lam * (((j : ℝ≥0∞) + 1) *
          ((4 * (j : ℝ≥0∞)) ^ (j ^ 2) * N0 ^ a * Nj ^ b)) = (c * N0) ^ a * (c * Nj) ^ b := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb]
        have : c ^ a * c ^ b = c := by rw [← ENNReal.rpow_add _ _ hc0 hct, hab, ENNReal.rpow_one]
        calc ENNReal.ofReal lam * (((j : ℝ≥0∞) + 1) *
              ((4 * (j : ℝ≥0∞)) ^ (j ^ 2) * N0 ^ a * Nj ^ b))
            = c * (N0 ^ a * Nj ^ b) := by rw [hc, prodGain]; ring
          _ = c ^ a * c ^ b * (N0 ^ a * Nj ^ b) := by rw [this]
          _ = _ := by ring
      calc eLpNorm (q i) p μ ≤ ENNReal.ofReal lam *
            eLpNorm (fun x => ∑ s ∈ range (j + 1), ‖(fwdDiff h)^[i] g (x + s • h)‖) p μ :=
            s1.trans s2
        _ ≤ ENNReal.ofReal lam * (((j : ℝ≥0∞) + 1) *
              ((4 * (j : ℝ≥0∞)) ^ (j ^ 2) * N0 ^ a * Nj ^ b)) := by
            gcongr
            exact s3.trans (by gcongr)
        _ = (c * N0) ^ a * (c * Nj) ^ b := key
        _ ≤ Λ ^ a * Y ^ b := by
            gcongr
            exact le_add_self
  have hT := eLpNorm_tupleWeight_le (μ := μ) (by omega) q hqm hi
  have hjj : (j : ℝ) / j = 1 := div_self hjr.ne'
  have hΛ1 : Λ ≤ 1 := hsmall
  have hS2 : stepExponent j j = 2 := stepExponent_self hj0
  -- each term of degree `k + 2`
  have hterm : ∀ k ∈ range (j - 1),
      eLpNorm (fun x => tupleWeight (fun i => q i x) (k + 2) j) 2 μ ≤
        ((j : ℝ≥0∞) + 1) ^ (k + 2) * Λ * Y := by
    intro k _
    have := hT (k + 2) j (by omega) le_rfl
    rw [hS2, hjj, ENNReal.rpow_one] at this
    refine this.trans ?_
    gcongr
    calc Λ ^ (((k + 2 : ℕ) : ℝ) - 1) ≤ Λ ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_ge hΛ1 (by push_cast; linarith)
      _ = Λ := ENNReal.rpow_one _
  -- the remainder term
  have htw : AEStronglyMeasurable (fun x => tupleWeight (fun i => q i x) j j) μ :=
    aestronglyMeasurable_tupleWeight q hqm j j
  have hlast : eLpNorm (fun x => q 0 x * tupleWeight (fun i => q i x) j j) 2 μ ≤
      ((j : ℝ≥0∞) + 1) ^ j * Λ * Y := by
    have s1 : eLpNorm (fun x => q 0 x * tupleWeight (fun i => q i x) j j) 2 μ ≤
        eLpNorm (β • fun x => tupleWeight (fun i => q i x) j j) 2 μ := by
      refine eLpNorm_mono_ae_real ((hqm 0).mul htw) (ae_restrict_of_forall_mem hK fun x hx => ?_)
      have htn : 0 ≤ tupleWeight (fun i => q i x) j j :=
        tupleWeight_nonneg (L := j) (fun i _ => hq0' i x) j le_rfl
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq0' 0 x) htn), Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hq0 x hx) htn
    have s2 := eLpNorm_const_smul_le (μ := μ) (p := 2) (c := β)
      (f := fun x => tupleWeight (fun i => q i x) j j)
    rw [Real.eNorm_of_nonneg hβ] at s2
    have s3 := hT j j (by omega) le_rfl
    rw [hS2, hjj, ENNReal.rpow_one] at s3
    have hβΛ : ENNReal.ofReal β ≤ Λ := le_self_add
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hpow : Λ ^ ((j : ℝ) - 1) ≤ 1 := ENNReal.rpow_le_one hΛ1 (by linarith)
    calc eLpNorm (fun x => q 0 x * tupleWeight (fun i => q i x) j j) 2 μ
        ≤ ENNReal.ofReal β * (((j : ℝ≥0∞) + 1) ^ j * Λ ^ ((j : ℝ) - 1) * Y) :=
          s1.trans (s2.trans (by gcongr))
      _ ≤ Λ * (((j : ℝ≥0∞) + 1) ^ j * 1 * Y) := by gcongr
      _ = ((j : ℝ≥0∞) + 1) ^ j * Λ * Y := by ring
  -- assemble
  have hfun : (fun x => prodWeight U h x j) =
      (∑ k ∈ range (j - 1), fun x => tupleWeight (fun i => q i x) (k + 2) j) +
        fun x => q 0 x * tupleWeight (fun i => q i x) j j := by
    funext x; simp [prodWeight, q]
  rw [hfun]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  have hsum := (eLpNorm_sum_le (μ := μ) (p := 2) (s := range (j - 1))
    (f := fun k x => tupleWeight (fun i => q i x) (k + 2) j) (by norm_num)).trans
    (Finset.sum_le_sum hterm)
  calc _ ≤ ∑ k ∈ range (j - 1), ((j : ℝ≥0∞) + 1) ^ (k + 2) * Λ * Y +
        ((j : ℝ≥0∞) + 1) ^ j * Λ * Y := add_le_add hsum hlast
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

end ProjectiveFaces.Nested
