module

public import ProjectiveFaces.Nested.Basic
public import ProjectiveFaces.Nested.StepBounds
public import ProjectiveFaces.Nested.StepTools
public import ProjectiveFaces.Nested.StepSmall

/-!
# The one-step inequality on nested balls

`diffRatio g x₀ j h t = ‖h‖^(-2j) ∫_{B(x₀,t)} ‖δ_h^j g‖²`. Under the hypotheses of the regularity
lemma and the bounds of orders `< j`, near each point the ratio for the Hessian satisfies
`X(r) ≤ θ X(R) + A (R - r)^(-2j)` on nested radii with `θ 4^j < 1`, uniformly in the step `h`
(`stepCore`). The proof: the frozen estimate
on `η δ_h^j ṽ`, the leading-term expansion `norm_fderiv_fwdDiff_le`, Hölder and interpolation
(`eLpNorm_tupleWeight_le`, `Interpolation.stepNorm_le_interpolate`) for the products of differences,
and cutoffs with derivative bounds `C (R - r)^(-a)`.
-/

@[expose] public section

open MeasureTheory Metric Finset
open scoped ENNReal
open scoped ContDiff

namespace ProjectiveFaces.Nested

variable {V W G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- `‖h‖^(-2j) ∫_{B(x₀,t)} ‖δ_h^j g‖²`. -/
noncomputable def diffRatio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : V → E)
    (x₀ : V) (j : ℕ) (h : V) (t : ℝ) : ℝ :=
  (∫ y in Metric.ball x₀ t, ‖((fwdDiff h)^[j] g) y‖ ^ 2) / ‖h‖ ^ (2 * j)

/-- `‖δ_h^(k+1) g‖_{L²(B_t)} ≤ 2 ‖δ_h^k g‖_{L²(B_{t+‖h‖})}`. -/
theorem eLpNorm_fwdDiff_succ_le_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V → E} (hg : StronglyMeasurable g) (x₀ h : V) (k : ℕ) (t : ℝ) {c : ℝ≥0∞}
    (hE : eLpNorm ((fwdDiff h)^[k] g) 2 (volume.restrict (ball x₀ (t + ‖h‖))) ≤ c) :
    eLpNorm ((fwdDiff h)^[k + 1] g) 2 (volume.restrict (ball x₀ t)) ≤ 2 * c := by
  have hk := stronglyMeasurable_fwdDiff_iter hg h k
  have hsh : StronglyMeasurable fun y => (fwdDiff h)^[k] g (y + h) :=
    hk.comp_measurable (measurable_add_const _)
  have e : (fwdDiff h)^[k + 1] g = fun y => (fwdDiff h)^[k] g (y + h) - (fwdDiff h)^[k] g y := by
    funext y; rw [Function.iterate_succ_apply']; rfl
  have htr : eLpNorm (fun y => (fwdDiff h)^[k] g (y + h)) 2 (volume.restrict (ball x₀ t)) ≤ c := by
    refine le_trans ?_ hE
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq hsh.aestronglyMeasurable,
      eLpNorm_two_sq hk.aestronglyMeasurable]
    exact setLIntegral_ball_translate_le (fun z => ‖(fwdDiff h)^[k] g z‖ₑ ^ 2) x₀ h t
  have hmo : eLpNorm ((fwdDiff h)^[k] g) 2 (volume.restrict (ball x₀ t)) ≤ c :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono
      (ball_subset_ball (le_add_of_nonneg_right (norm_nonneg h))) le_rfl)).trans hE
  rw [e, two_mul]
  exact (eLpNorm_sub_le (f := fun y => (fwdDiff h)^[k] g (y + h)) (g := (fwdDiff h)^[k] g)
    (p := 2) (by norm_num)).trans (add_le_add htr hmo)

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1000000 in
/-- **The one-step inequality in `L²` form.** With `S t = ‖δ_h^j D²v‖_{L²(B(x₀,t))}`,
`S r ≤ a S R + b ‖h‖^j (R - r)^(-j)` on nested radii, with `2 a² 4^j < 1`. Large steps
`8 j ‖h‖ > R - r` are handled by the bound of order `j - 1`. -/
theorem stepEstimate {F : V × (V →L[ℝ] V →L[ℝ] W) → G} {v : V → W} {Ω : Set V}
    (hyp : InjectiveEllipticHyp F v Ω) {j : ℕ} (hj : 2 ≤ j)
    (hlow : ∀ i, 1 ≤ i → i < j → DiffBoundAt (fderiv ℝ (fderiv ℝ v)) Ω i) (x₀ : V)
    (hx₀ : x₀ ∈ Ω) :
    ∃ ρ > 0, closedBall x₀ (2 * ρ) ⊆ Ω ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      2 * a ^ 2 * 2 ^ (2 * j) < 1 ∧ ∀ h : V, 0 < ‖h‖ → ‖h‖ ≤ ρ →
        eLpNorm ((fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ v))) 2
          (volume.restrict (ball x₀ (2 * ρ))) ≠ ⊤ ∧
        ∀ r R, ρ ≤ r → r < R → R ≤ 2 * ρ →
          eLpNorm ((fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ v))) 2 (volume.restrict (ball x₀ r)) ≤
            ENNReal.ofReal a *
              eLpNorm ((fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ v))) 2 (volume.restrict (ball x₀ R)) +
            ENNReal.ofReal (b * ‖h‖ ^ j / (R - r) ^ j) := by
  have hHm : StronglyMeasurable (fderiv ℝ (fderiv ℝ v)) := by
    borelize (V →L[ℝ] V →L[ℝ] W)
    borelize (V →L[ℝ] W)
    exact (measurable_fderiv ℝ (fderiv ℝ v)).stronglyMeasurable
  obtain ⟨r₁, hr₁, C₁, hball₁, hC₁⟩ := hlow (j - 1) (by omega) (by omega) x₀ hx₀
  have hHcont : ContinuousOn (fderiv ℝ (fderiv ℝ v)) Ω :=
    (hyp.contDiffOn.fderiv_of_isOpen hyp.isOpen (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      hyp.isOpen (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (2 * r₁)).exists_bound_of_continuousOn
    (hHcont.mono hball₁)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  set ρ₁ := min (r₁ / (2 * j)) (min (r₁ / 3) (1 / 2)) with hρ₁def
  have hρ₁ : 0 < ρ₁ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  obtain ⟨ρ, hρ, hρρ₁, hsub, a, b, ha, hb, hab, hsmall⟩ :=
    stepEstimate_small hyp hj hlow x₀ hx₀ ρ₁ hρ₁
  have hρa : ρ ≤ r₁ / (2 * j) := hρρ₁.trans (min_le_left _ _)
  have hρb : ρ ≤ r₁ / 3 := hρρ₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρc : ρ ≤ 1 / 2 := hρρ₁.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hjρ : (j : ℝ) * ρ ≤ r₁ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hρa; nlinarith
  set c₁ := Real.sqrt (max C₁ 0)
  have hc₁ : 0 ≤ c₁ := Real.sqrt_nonneg _
  have hE : ∀ h : V, ‖h‖ ≤ ρ → ∀ t ≤ r₁,
      eLpNorm ((fwdDiff h)^[j - 1] (fderiv ℝ (fderiv ℝ v))) 2 (volume.restrict (ball x₀ t)) ≤
        ENNReal.ofReal (c₁ * ‖h‖ ^ (j - 1)) := by
    intro h hh t ht
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball ht) le_rfl)).trans ?_
    have : IsFiniteMeasure (volume.restrict (ball x₀ r₁)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine eLpNorm_le_of_integral_le
      (stronglyMeasurable_fwdDiff_iter hHm h _).aestronglyMeasurable (M := 2 ^ (j - 1) * M) ?_
      (by positivity) ?_
    · refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
      refine norm_fwdDiff_iter_le_pow_two _ h _ x fun m hm => hM _ ?_
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hx
      have hmh : ‖m • h‖ ≤ j * ρ := by
        refine norm_nsmul_le.trans ?_
        have : (m : ℝ) ≤ j := by exact_mod_cast hm.trans (Nat.sub_le j 1)
        exact mul_le_mul this hh (norm_nonneg _) hj0.le
      calc ‖x + m • h - x₀‖ = ‖(x - x₀) + m • h‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖m • h‖ := norm_add_le _ _
        _ ≤ 2 * r₁ := by linarith
    · refine (hC₁ h (hh.trans (hρb.trans (by linarith)))).trans ?_
      rw [mul_pow, Real.sq_sqrt (le_max_right _ _), ← pow_mul, mul_comm (j - 1) 2]
      gcongr
      exact le_max_left _ _
  have hjj : j - 1 + 1 = j := by omega
  refine ⟨ρ, hρ, hsub, a, max b (16 * j * c₁), ha, le_max_of_le_left hb, hab,
    fun h h0 hh => ⟨?_, fun r R hr hrR hR => ?_⟩⟩
  · have := eLpNorm_fwdDiff_succ_le_two hHm x₀ h (j - 1) (2 * ρ)
      (hE h hh (2 * ρ + ‖h‖) (by linarith))
    rw [hjj] at this
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) this
  · have hd : 0 < R - r := by linarith
    have hd1 : R - r ≤ 1 := by linarith
    have hmono : b * ‖h‖ ^ j / (R - r) ^ j ≤ max b (16 * j * c₁) * ‖h‖ ^ j / (R - r) ^ j := by
      gcongr; exact le_max_left _ _
    by_cases hl : 8 * j * ‖h‖ ≤ R - r
    · exact (hsmall h h0 hh r R hr hrR hR hl).trans (by gcongr)
    · replace hl := not_le.1 hl
      refine le_trans ?_ le_add_self
      have h1 := eLpNorm_fwdDiff_succ_le_two hHm x₀ h (j - 1) r
        (hE h hh (r + ‖h‖) (by linarith))
      rw [hjj] at h1
      refine h1.trans ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpj : (R - r) ^ j ≤ R - r := pow_le_of_le_one hd.le hd1 (by omega)
      have hpos : 0 < (R - r) ^ j := by positivity
      have hhj : ‖h‖ ^ j = ‖h‖ ^ (j - 1) * ‖h‖ := by rw [← pow_succ, hjj]
      rw [le_div_iff₀ hpos]
      have hq : 0 ≤ c₁ * ‖h‖ ^ (j - 1) := by positivity
      calc 2 * (c₁ * ‖h‖ ^ (j - 1)) * (R - r) ^ j ≤ 2 * (c₁ * ‖h‖ ^ (j - 1)) * (R - r) := by
            gcongr
        _ ≤ 2 * (c₁ * ‖h‖ ^ (j - 1)) * (8 * j * ‖h‖) := by gcongr
        _ = 16 * j * c₁ * ‖h‖ ^ j := by rw [hhj]; ring
        _ ≤ max b (16 * j * c₁) * ‖h‖ ^ j := by gcongr; exact le_max_right _ _

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1000000 in
/-- **One step on nested balls** (part of the paper's Lemma 7.3). Under the hypotheses of the
regularity lemma and the local bounds of orders `1 ≤ i < j` (`j ≥ 2`), every `x₀ ∈ Ω` has a radius
`ρ` with `closedBall x₀ (2ρ) ⊆ Ω` and constants `θ`, `A` with `θ 4^j < 1` such that for every step
`0 < ‖h‖ ≤ ρ` the ratio `X = diffRatio (D²v) x₀ j h` is bounded on `[ρ, 2ρ]` and satisfies
`X r ≤ θ X R + A / (R - r)^(2j)` for `ρ ≤ r < R ≤ 2ρ`. -/
theorem stepCore {F : V × (V →L[ℝ] V →L[ℝ] W) → G} {v : V → W} {Ω : Set V}
    (hyp : InjectiveEllipticHyp F v Ω) {j : ℕ} (hj : 2 ≤ j)
    (hlow : ∀ i, 1 ≤ i → i < j → DiffBoundAt (fderiv ℝ (fderiv ℝ v)) Ω i) (x₀ : V)
    (hx₀ : x₀ ∈ Ω) :
    ∃ ρ > 0, Metric.closedBall x₀ (2 * ρ) ⊆ Ω ∧ ∃ θ A : ℝ, 0 ≤ θ ∧ θ * 2 ^ (2 * j) < 1 ∧
      ∀ h : V, 0 < ‖h‖ → ‖h‖ ≤ ρ →
        BddAbove (diffRatio (fderiv ℝ (fderiv ℝ v)) x₀ j h '' Set.Icc ρ (2 * ρ)) ∧
        ∀ r R, ρ ≤ r → r < R → R ≤ 2 * ρ →
          diffRatio (fderiv ℝ (fderiv ℝ v)) x₀ j h r ≤
            θ * diffRatio (fderiv ℝ (fderiv ℝ v)) x₀ j h R + A / (R - r) ^ (2 * j) := by
  obtain ⟨ρ, hρ, hsub, a, b, ha, hb, hab, hst⟩ := stepEstimate hyp hj hlow x₀ hx₀
  refine ⟨ρ, hρ, hsub, 2 * a ^ 2, 2 * b ^ 2, by positivity, by linarith, fun h h0 hh => ?_⟩
  obtain ⟨hfin, hineq⟩ := hst h h0 hh
  set H := fderiv ℝ (fderiv ℝ v)
  have hHm : StronglyMeasurable ((fwdDiff h)^[j] H) := by
    borelize (V →L[ℝ] V →L[ℝ] W)
    refine stronglyMeasurable_fwdDiff_iter ?_ h j
    borelize (V →L[ℝ] W)
    exact (measurable_fderiv ℝ (fderiv ℝ v)).stronglyMeasurable
  set S : ℝ → ℝ≥0∞ := fun t => eLpNorm ((fwdDiff h)^[j] H) 2 (volume.restrict (ball x₀ t))
  have hX : ∀ t, diffRatio H x₀ j h t = (S t).toReal ^ 2 / ‖h‖ ^ (2 * j) := fun t => by
    simp only [diffRatio, S]
    rw [integral_norm_sq_eq_toReal hHm.aestronglyMeasurable]
  have hmono : ∀ t t', t ≤ t' → S t ≤ S t' := fun t t' htt =>
    eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball htt) le_rfl)
  have hfin' : ∀ t ≤ 2 * ρ, S t ≠ ⊤ := fun t ht => ne_top_of_le_ne_top hfin (hmono _ _ ht)
  have hn : 0 < ‖h‖ ^ (2 * j) := by positivity
  refine ⟨⟨(S (2 * ρ)).toReal ^ 2 / ‖h‖ ^ (2 * j), ?_⟩, fun r R hr hrR hR => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [hX]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hfin (hmono _ _ ht.2)) 2) hn.le
  · have hd : 0 < R - r := by linarith
    set c := b * ‖h‖ ^ j / (R - r) ^ j
    have hc : 0 ≤ c := by positivity
    have h1 : (S r).toReal ≤ a * (S R).toReal + c := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hfin' R hR), ENNReal.ofReal_ne_top⟩) (hineq r R hr hrR hR)
      rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin' R hR))
        ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
        ENNReal.toReal_ofReal hc] at this
    have h0 : 0 ≤ (S r).toReal := ENNReal.toReal_nonneg
    have h0' : 0 ≤ (S R).toReal := ENNReal.toReal_nonneg
    have h2 : (S r).toReal ^ 2 ≤ 2 * a ^ 2 * (S R).toReal ^ 2 + 2 * c ^ 2 := by
      nlinarith [sq_nonneg (a * (S R).toReal - c)]
    have hc2 : c ^ 2 = b ^ 2 * ‖h‖ ^ (2 * j) / (R - r) ^ (2 * j) := by
      simp only [c]; rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2]
    rw [hX, hX, div_le_iff₀ hn, add_mul, mul_assoc, div_mul_cancel₀ _ hn.ne']
    calc (S r).toReal ^ 2 ≤ 2 * a ^ 2 * (S R).toReal ^ 2 + 2 * c ^ 2 := h2
      _ = _ := by rw [hc2]; field_simp

end ProjectiveFaces.Nested
