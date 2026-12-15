module

public import ProjectiveFaces.Nested.StepFrozen
public import ProjectiveFaces.Nested.Cutoffs
public import ProjectiveFaces.Nested.Calculus

/-!
# The two `L²` bounds with cutoffs

* `eLpNorm_hessian_cutoff_sub_le`: for `w = η δ_h^j u`, the commutator `D²w - η δ_h^j D²u` is bounded in
  `L²` by `(2 c₁ + c₂) L ‖h‖^j` when `‖Dη‖ ≤ c₁`, `‖D²η‖ ≤ c₂`, `η` is supported in a ball and the
  differences of orders `j - 1`, `j - 2` of `D²u` are `O(‖h‖^(j-1))`, `O(‖h‖^(j-2))` on a slightly
  larger ball (segment inequality twice).
* `eLpNorm_fwdDiff_cutoff_le`: the `j`-th difference of `χ (U - θ₀)`, with `U y = (y, D²u y)`, is
  bounded in `L²` by `(j + 1)` times the `L²` norm of `δ_h^j D²u` on a ball containing the support of `χ`
  plus a constant times `‖h‖^j` (discrete Leibniz rule).
-/

@[expose] public section

open MeasureTheory Metric Finset
open scoped ENNReal ContDiff

namespace ProjectiveFaces.Nested

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] in
theorem contDiff_fwdDiff_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℝ V] {n : WithTop ℕ∞} {f : V → E} (hf : ContDiff ℝ n f) (h : V) (k : ℕ) :
    ContDiff ℝ n ((fwdDiff h)^[k] f) := by
  have e : (fwdDiff h)^[k] f = fun y => ∑ m ∈ range (k + 1),
      ((-1 : ℤ) ^ (k - m) * (k.choose m : ℤ)) • f (y + m • h) := by
    funext y; exact fwdDiff_iter_eq_sum_shift h f k y
  rw [e]
  exact ContDiff.sum fun m _ => (hf.comp (contDiff_id.add contDiff_const)).const_smul _

set_option maxSynthPendingDepth 3 in
/-- **The commutator of a cutoff with the Hessian of a difference.** -/
theorem eLpNorm_hessian_cutoff_sub_le {u : V → W} (hu : ContDiff ℝ 2 u) {j : ℕ} (hj : 2 ≤ j)
    {η : V → ℝ} (hη : ContDiff ℝ 2 η) {x₀ : V} {t t' c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hsupp : tsupport η ⊆ ball x₀ t) (hd1 : ∀ y, ‖fderiv ℝ η y‖ ≤ c1)
    (hd2 : ∀ y, ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ c2) (h : V) (ht' : t + 2 * ‖h‖ ≤ t') {L : ℝ≥0∞}
    (hlow : ∀ n, j - 2 ≤ n → n < j →
      eLpNorm ((fwdDiff h)^[n] (fderiv ℝ (fderiv ℝ u))) 2 (volume.restrict (ball x₀ t')) ≤
        L * ‖h‖ₑ ^ n) :
    eLpNorm (fun x => fderiv ℝ (fderiv ℝ (fun y => η y • (fwdDiff h)^[j] u y)) x -
        η x • (fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ u)) x) 2 volume ≤
      (2 * ENNReal.ofReal c1 + ENNReal.ofReal c2) * L * ‖h‖ₑ ^ j := by
  set f := (fwdDiff h)^[j] u with hfdef
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hDu1 : Differentiable ℝ (fderiv ℝ u) := hDu.differentiable (by norm_num)
  have hDDu : Continuous (fderiv ℝ (fderiv ℝ u)) := hDu.continuous_fderiv (by norm_num)
  obtain ⟨_, hDf⟩ := LocalSmooth.fderiv_fwdDiff_iter hu1 h j
  obtain ⟨_, hDDf⟩ := LocalSmooth.fderiv_fwdDiff_iter hDu1 h j
  have hfC : ContDiff ℝ 2 f := contDiff_fwdDiff_iter hu h j
  have hHf : fderiv ℝ (fderiv ℝ f) = (fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ u)) := by
    rw [hfdef, hDf, hDDf]
  -- pointwise bound, localized to the ball
  have hpt : ∀ x, ‖fderiv ℝ (fderiv ℝ (fun y => η y • f y)) x -
      η x • (fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ u)) x‖ ≤
      (ball x₀ t).indicator (fun x => 2 * c1 * ‖(fwdDiff h)^[j] (fderiv ℝ u) x‖ +
        c2 * ‖f x‖) x := by
    intro x
    have hb := norm_hessian_smul_sub_le hη hfC x
    rw [hHf, hDf] at hb
    by_cases hx : x ∈ tsupport η
    · rw [Set.indicator_of_mem (hsupp hx)]
      refine hb.trans ?_
      gcongr
      · exact hd1 x
      · exact hd2 x
    · have h1 : fderiv ℝ η x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => hx (tsupport_fderiv_subset ℝ h')
      have h2 : fderiv ℝ (fderiv ℝ η) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' =>
          hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h'))
      rw [h1, h2] at hb
      calc _ ≤ _ := hb
        _ = 0 := by simp
        _ ≤ _ := Set.indicator_nonneg (fun y _ => by positivity) x
  have hcD : Continuous ((fwdDiff h)^[j] (fderiv ℝ u)) :=
    continuous_fwdDiff_iter hDu.continuous h j
  have hcf : Continuous f := continuous_fwdDiff_iter hu.continuous h j
  have hm : AEStronglyMeasurable (fun x => fderiv ℝ (fderiv ℝ (fun y => η y • f y)) x -
      η x • (fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ u)) x) volume :=
    ((Plancherel.continuous_hessian (hη.smul hfC)).sub
      (hη.continuous.smul (continuous_fwdDiff_iter (f := fderiv ℝ (fderiv ℝ u)) hDDu h j))).aestronglyMeasurable
  refine (eLpNorm_mono_real hm hpt).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  set μ := volume.restrict (ball x₀ t)
  -- the two segment estimates
  have hsub : ∀ s, t ≤ s → s ≤ t' →
      volume.restrict (ball x₀ s) ≤ volume.restrict (ball x₀ t') := fun s _ hs =>
    Measure.restrict_mono (ball_subset_ball hs) le_rfl
  have hj1 : j - 1 + 1 = j := by omega
  have hseg1 : eLpNorm ((fwdDiff h)^[j] (fderiv ℝ u)) 2 μ ≤ ‖h‖ₑ * (L * ‖h‖ₑ ^ (j - 1)) := by
    have := eLpNorm_fwdDiff_iter_succ_le hDu1 (hDu.continuous_fderiv one_ne_zero) x₀ h (j - 1) t
    rw [hj1] at this
    refine this.trans ?_
    gcongr
    exact (eLpNorm_mono_measure _ (hsub _ (by linarith [norm_nonneg h])
      (by linarith [norm_nonneg h]))).trans (hlow (j - 1) (by omega) (by omega))
  have hseg2 : eLpNorm f 2 μ ≤ ‖h‖ₑ * (‖h‖ₑ * (L * ‖h‖ₑ ^ (j - 2))) := by
    have h1 := eLpNorm_fwdDiff_iter_succ_le hu1 (hu.continuous_fderiv two_ne_zero) x₀ h (j - 1) t
    rw [hj1] at h1
    have h2 := eLpNorm_fwdDiff_iter_succ_le hDu1 (hDu.continuous_fderiv one_ne_zero) x₀ h (j - 2)
      (t + ‖h‖)
    rw [show j - 2 + 1 = j - 1 by omega] at h2
    refine h1.trans ?_
    gcongr
    refine h2.trans ?_
    gcongr
    exact (eLpNorm_mono_measure _ (hsub _ (by linarith [norm_nonneg h]) (by linarith))).trans
      (hlow (j - 2) le_rfl (by omega))
  have hsplit : eLpNorm (fun x => 2 * c1 * ‖(fwdDiff h)^[j] (fderiv ℝ u) x‖ + c2 * ‖f x‖) 2 μ ≤
      ENNReal.ofReal (2 * c1) * eLpNorm ((fwdDiff h)^[j] (fderiv ℝ u)) 2 μ +
        ENNReal.ofReal c2 * eLpNorm f 2 μ := by
    refine (eLpNorm_add_le (p := 2) (by norm_num)).trans ?_
    have s1 := eLpNorm_const_smul_le (μ := μ) (p := 2) (c := 2 * c1)
      (f := fun x => ‖(fwdDiff h)^[j] (fderiv ℝ u) x‖)
    have s2 := eLpNorm_const_smul_le (μ := μ) (p := 2) (c := c2) (f := fun x => ‖f x‖)
    rw [eLpNorm_norm _ hcD.aestronglyMeasurable, Real.eNorm_of_nonneg (by positivity)] at s1
    rw [eLpNorm_norm _ hcf.aestronglyMeasurable, Real.eNorm_of_nonneg hc2] at s2
    exact add_le_add s1 s2
  refine hsplit.trans ?_
  have hpow1 : ‖h‖ₑ * ‖h‖ₑ ^ (j - 1) = ‖h‖ₑ ^ j := by
    rw [← pow_succ', hj1]
  have hpow2 : ‖h‖ₑ * (‖h‖ₑ * ‖h‖ₑ ^ (j - 2)) = ‖h‖ₑ ^ j := by
    rw [← pow_succ', ← pow_succ', show j - 2 + 1 + 1 = j by omega]
  calc ENNReal.ofReal (2 * c1) * eLpNorm ((fwdDiff h)^[j] (fderiv ℝ u)) 2 μ +
        ENNReal.ofReal c2 * eLpNorm f 2 μ
      ≤ ENNReal.ofReal (2 * c1) * (‖h‖ₑ * (L * ‖h‖ₑ ^ (j - 1))) +
        ENNReal.ofReal c2 * (‖h‖ₑ * (‖h‖ₑ * (L * ‖h‖ₑ ^ (j - 2)))) := by gcongr
    _ = (ENNReal.ofReal (2 * c1) + ENNReal.ofReal c2) * L * ‖h‖ₑ ^ j := by
        have e1 : ‖h‖ₑ * (L * ‖h‖ₑ ^ (j - 1)) = L * ‖h‖ₑ ^ j := by rw [← hpow1]; ring
        have e2 : ‖h‖ₑ * (‖h‖ₑ * (L * ‖h‖ₑ ^ (j - 2))) = L * ‖h‖ₑ ^ j := by rw [← hpow2]; ring
        rw [e1, e2]; ring
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp

set_option maxSynthPendingDepth 3 in
/-- **The cut-off top difference.** By the discrete Leibniz rule,
`δ_h^j (χ (U - θ₀))` with `U y = (y, H y)` is bounded in `L²` by `(j + 1) ‖δ_h^j H‖_{L²(B_R)}` plus a
constant times `‖h‖^j`, when the lower differences of `U - θ₀` are `O(‖h‖^b)` on a larger ball. -/
theorem eLpNorm_fwdDiff_cutoff_le {H : V → V →L[ℝ] V →L[ℝ] W} (hH : Continuous H)
    (θ₀ : V × (V →L[ℝ] V →L[ℝ] W)) {j : ℕ} (hj : 2 ≤ j) {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ y, |χ y| ≤ 1) {x₀ : V} {s R t₃ t' : ℝ} (hsupp : tsupport χ ⊆ closedBall x₀ s)
    (hsR : s < R) (h : V) (hst : s + j * ‖h‖ < t₃) (ht' : t₃ + j * ‖h‖ ≤ t') {M : ℕ → ℝ}
    (hM : ∀ a ≤ j, ∀ y, ‖iteratedFDeriv ℝ a χ y‖ ≤ M a) {L : ℝ≥0∞}
    (hlow : ∀ b < j, eLpNorm ((fwdDiff h)^[b] (fun y => (y, H y) - θ₀)) 2
      (volume.restrict (ball x₀ t')) ≤ L * ‖h‖ₑ ^ b) :
    eLpNorm ((fwdDiff h)^[j] (fun y => χ y • ((y, H y) - θ₀))) 2 volume ≤
      ((j : ℝ≥0∞) + 1) * eLpNorm ((fwdDiff h)^[j] H) 2 (volume.restrict (ball x₀ R)) +
        (∑ ab ∈ antidiagonal j, (j.choose ab.1 : ℝ≥0∞) * ENNReal.ofReal (M ab.1)) * L *
          ‖h‖ₑ ^ j := by
  set V' : V → V × (V →L[ℝ] V →L[ℝ] W) := fun y => (y, H y) - θ₀ with hV'
  have hV'c : Continuous V' := (continuous_id.prodMk hH).sub continuous_const
  set S := eLpNorm ((fwdDiff h)^[j] H) 2 (volume.restrict (ball x₀ R))
  set F : ℕ × ℕ → V → V × (V →L[ℝ] V →L[ℝ] W) := fun ab z =>
    j.choose ab.1 • ((fwdDiff h)^[ab.1] χ z • (fwdDiff h)^[ab.2] V' (z + ab.1 • h)) with hF
  have hexp : (fwdDiff h)^[j] (fun y => χ y • V' y) = ∑ ab ∈ antidiagonal j, F ab := by
    funext z
    rw [Finset.sum_apply]
    exact fwdDiff_iter_bilin_shift (smulAddHom ℝ _) χ V' h j z
  have hFc : ∀ ab, Continuous (F ab) := fun ab => by
    have h1 : Continuous fun z => (fwdDiff h)^[ab.1] χ z • (fwdDiff h)^[ab.2] V' (z + ab.1 • h) :=
      (continuous_fwdDiff_iter hχ.continuous h ab.1).smul
        ((continuous_fwdDiff_iter hV'c h ab.2).comp (continuous_id.add continuous_const))
    exact h1.const_smul (j.choose ab.1)
  have hM0 : ∀ a ≤ j, 0 ≤ M a := fun a ha => (norm_nonneg _).trans (hM a ha 0)
  have hterm : ∀ ab ∈ antidiagonal j, eLpNorm (F ab) 2 volume ≤
      S + (j.choose ab.1 : ℝ≥0∞) * ENNReal.ofReal (M ab.1) * L * ‖h‖ₑ ^ j := by
    rintro ⟨a, b⟩ hab
    have hab' : a + b = j := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · -- the leading term
      simp only [zero_add] at hab'
      subst hab'
      refine le_trans ?_ le_self_add
      have hpt : ∀ z, ‖F (0, b) z‖ ≤ (ball x₀ R).indicator (fun z => ‖(fwdDiff h)^[b] H z‖) z := by
        intro z
        have hgr : (fwdDiff h)^[b] V' z = (0, (fwdDiff h)^[b] H z) := by
          rw [hV', fwdDiff_iter_sub_const _ θ₀ h (by omega), fwdDiff_iter_graph H h hj z]
        simp only [hF, Function.iterate_zero, id, zero_smul, add_zero, Nat.choose_zero_right,
          one_smul, hgr]
        by_cases hz : z ∈ tsupport χ
        · rw [Set.indicator_of_mem (closedBall_subset_ball hsR (hsupp hz)), norm_smul]
          have : ‖((0 : V), (fwdDiff h)^[b] H z)‖ = ‖(fwdDiff h)^[b] H z‖ := by
            simp [Prod.norm_def]
          rw [this, Real.norm_eq_abs]
          calc |χ z| * ‖(fwdDiff h)^[b] H z‖ ≤ 1 * ‖(fwdDiff h)^[b] H z‖ := by
                gcongr; exact hχ1 z
            _ = _ := one_mul _
        · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) z
      refine (eLpNorm_mono_real (hFc _).aestronglyMeasurable hpt).trans (le_of_eq ?_)
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
        eLpNorm_norm _ (continuous_fwdDiff_iter hH h b).aestronglyMeasurable]
    · -- the terms with a difference on the cutoff
      refine le_trans ?_ le_add_self
      have hbj : b < j := by omega
      have haj : a ≤ j := by omega
      set K : ℝ := j.choose a * (M a * ‖h‖ ^ a)
      have hK0 : 0 ≤ K := by have := hM0 a haj; positivity
      have hpt : ∀ z, ‖F (a, b) z‖ ≤
          K * (ball x₀ t₃).indicator (fun z => ‖(fwdDiff h)^[b] V' (z + a • h)‖) z := by
        intro z
        by_cases hz : z ∈ ball x₀ t₃
        · rw [Set.indicator_of_mem hz]
          refine norm_nsmul_le.trans ?_
          rw [norm_smul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (norm_fwdDiff_iter_le_of_iteratedFDeriv hχ a (hM a haj) h z)
            (by positivity)
        · have h0 : (fwdDiff h)^[a] χ z = 0 := by
            refine LocalSmooth.fwdDiff_iter_eq_zero_of_forall h χ a z fun m hm => ?_
            refine image_eq_zero_of_notMem_tsupport fun hm' => hz ?_
            have h1 := hsupp hm'
            rw [mem_closedBall, dist_eq_norm] at h1
            rw [mem_ball, dist_eq_norm]
            have h2 : ‖m • h‖ ≤ j * ‖h‖ := by
              refine norm_nsmul_le.trans ?_; gcongr; exact_mod_cast hm.trans haj
            calc ‖z - x₀‖ = ‖(z + m • h - x₀) - m • h‖ := by congr 1; abel
              _ ≤ ‖z + m • h - x₀‖ + ‖m • h‖ := norm_sub_le _ _
              _ < t₃ := by linarith
          simp only [hF, h0, zero_smul, smul_zero, norm_zero]
          rw [Set.indicator_of_notMem hz, mul_zero]
      have hsh : Continuous fun z => (fwdDiff h)^[b] V' (z + a • h) :=
        (continuous_fwdDiff_iter hV'c h b).comp (continuous_id.add continuous_const)
      have s1 := eLpNorm_mono_real (μ := volume) (p := 2) (hFc _).aestronglyMeasurable hpt
      have s2 := eLpNorm_const_smul_le (μ := volume) (p := 2) (c := K)
        (f := (ball x₀ t₃).indicator fun z => ‖(fwdDiff h)^[b] V' (z + a • h)‖)
      rw [Real.eNorm_of_nonneg hK0,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
        eLpNorm_norm _ hsh.aestronglyMeasurable] at s2
      have s3 := eLpNorm_ball_translate_le (continuous_fwdDiff_iter hV'c h b) x₀ (a • h) t₃
      have hah : t₃ + ‖a • h‖ ≤ t' := by
        have : ‖a • h‖ ≤ j * ‖h‖ := by refine norm_nsmul_le.trans ?_; gcongr
        linarith
      have s4 := (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball hah) le_rfl)).trans
        (hlow b hbj)
      have hKe : ENNReal.ofReal K =
          (j.choose a : ℝ≥0∞) * ENNReal.ofReal (M a) * ‖h‖ₑ ^ a := by
        simp only [K]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (hM0 a haj),
          ENNReal.ofReal_natCast, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        ring
      calc eLpNorm (F (a, b)) 2 volume
          ≤ ENNReal.ofReal K * (L * ‖h‖ₑ ^ b) :=
            (s1.trans ((show (fun z => K * (ball x₀ t₃).indicator
              (fun z => ‖(fwdDiff h)^[b] V' (z + a • h)‖) z) = K • (ball x₀ t₃).indicator
              (fun z => ‖(fwdDiff h)^[b] V' (z + a • h)‖) from rfl) ▸ s2)).trans
              (by gcongr; exact s3.trans s4)
        _ = (j.choose a : ℝ≥0∞) * ENNReal.ofReal (M a) * L * ‖h‖ₑ ^ j := by
            rw [hKe, ← hab', pow_add]; ring
  rw [hexp]
  refine (eLpNorm_sum_le (by norm_num)).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul,
    Finset.sum_mul, Finset.sum_mul]
  push_cast; ring

end ProjectiveFaces.Nested
