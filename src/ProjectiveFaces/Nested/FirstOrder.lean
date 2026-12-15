module

public import ProjectiveFaces.Nested.Basic
public import ProjectiveFaces.Nested.OrderOne

/-!
# First differences of the Hessian

Under the hypotheses of the regularity lemma, the Hessian `H = D²v` satisfies
`∫_{B(x,r)} ‖H (y + h) - H y‖² ≤ C ‖h‖²` near every point of `Ω`.

Proof: freeze the coefficient `A = ∂₂F (x, H x)` at the centre `x`. On a small ball the derivative of `F`
along the graph stays within `ε` of its value at `(x, H x)`, so subtracting the equation at `y` from the
equation at `y + h` (mean value inequality) gives `‖A δ_h H‖ ≤ ε ‖δ_h H‖ + κ ‖h‖`. Replace `v` by a
compactly supported `C²` map equal to `v` near `x`, and apply `firstOrder_core`.
-/

@[expose] public section

open MeasureTheory Metric
open scoped ContDiff

namespace ProjectiveFaces.Nested

variable {V W G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

set_option maxSynthPendingDepth 3

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [FiniteDimensional ℝ G] in
/-- Subtracting the equation at two points of a convex set on which `DF` stays within `ε` of `L`. -/
theorem symbol_diff_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V × E → G} {s : Set (V × E)} (hs : Convex ℝ s)
    (hd : ∀ q ∈ s, DifferentiableAt ℝ F q) {L : V × E →L[ℝ] G} {ε : ℝ}
    (hb : ∀ q ∈ s, ‖fderiv ℝ F q - L‖ ≤ ε) {y y' : V} {X X' : E}
    (h1 : (y, X) ∈ s) (h2 : (y', X') ∈ s) (hF1 : F (y, X) = 0) (hF2 : F (y', X') = 0) :
    ‖L (0, X' - X)‖ ≤ ε * ‖X' - X‖ + (ε + ‖L‖) * ‖y' - y‖ := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hb _ h1)
  have mv := hs.norm_image_sub_le_of_norm_fderiv_le' hd hb h1 h2
  rw [hF1, hF2, sub_zero, zero_sub, norm_neg] at mv
  have hsub : ((y', X') : V × E) - (y, X) = (y' - y, X' - X) := rfl
  rw [hsub] at mv
  have hnorm : ‖((y' - y, X' - X) : V × E)‖ ≤ ‖y' - y‖ + ‖X' - X‖ := by
    rw [Prod.norm_def]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsplit : L (0, X' - X) = L (y' - y, X' - X) - L (y' - y, 0) := by
    rw [← map_sub]; simp
  have h0 : ‖L (y' - y, (0 : E))‖ ≤ ‖L‖ * ‖y' - y‖ := by
    calc ‖L (y' - y, (0 : E))‖ ≤ ‖L‖ * ‖((y' - y, (0 : E)) : V × E)‖ := L.le_opNorm _
      _ = ‖L‖ * ‖y' - y‖ := by rw [Prod.norm_def]; simp
  rw [hsplit]
  calc ‖L (y' - y, X' - X) - L (y' - y, 0)‖ ≤ ‖L (y' - y, X' - X)‖ + ‖L (y' - y, 0)‖ :=
        norm_sub_le _ _
    _ ≤ ε * (‖y' - y‖ + ‖X' - X‖) + ‖L‖ * ‖y' - y‖ := by
        gcongr
        exact mv.trans (by gcongr)
    _ = ε * ‖X' - X‖ + (ε + ‖L‖) * ‖y' - y‖ := by ring

/-- **First differences** (order one of the paper's Lemma 7.3). Under the hypotheses of the
regularity lemma, the Hessian satisfies local `L²` bounds on first differences of order `‖h‖`. -/
theorem diffBoundAt_one {F : V × (V →L[ℝ] V →L[ℝ] W) → G} {v : V → W} {Ω : Set V}
    (hyp : InjectiveEllipticHyp F v Ω) :
    DiffBoundAt (fderiv ℝ (fderiv ℝ v)) Ω 1 := by
  have _ : FiniteDimensional ℝ W := inferInstance
  have _ : FiniteDimensional ℝ G := inferInstance
  intro x₀ hx₀
  set H := fderiv ℝ (fderiv ℝ v) with hH
  obtain ⟨U, hU, hgraph, hFU⟩ := hyp.smooth
  set θ₀ : V × (V →L[ℝ] V →L[ℝ] W) := (x₀, H x₀)
  set L := fderiv ℝ F θ₀
  set A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G := L.comp (ContinuousLinearMap.inr ℝ V _) with hAdef
  have hA : ∀ ξ : V →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Injective fun c : W => A (ξ.smulRight (ξ.smulRight c)) :=
    fun ξ hξ => hyp.symbol x₀ hx₀ ξ hξ
  obtain ⟨ε, hε, hcore⟩ := firstOrder_core A hA
  -- a ball around `θ₀` inside `U` on which `DF` is within `ε` of `L`
  have hθ₀U : θ₀ ∈ U := hgraph x₀ hx₀
  have hDFcont : ContinuousOn (fderiv ℝ F) U :=
    hFU.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast le_top)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1
    (hDFcont.continuousAt (hU.mem_nhds hθ₀U)) ε hε
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.isOpen_iff.1 hU θ₀ hθ₀U
  set δ₀ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  have hballU : ball θ₀ δ₀ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hδ₂'
  have hFdiff : ∀ q ∈ ball θ₀ δ₀, DifferentiableAt ℝ F q := fun q hq =>
    (hFU.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hballU hq))
  have hFb : ∀ q ∈ ball θ₀ δ₀, ‖fderiv ℝ F q - L‖ ≤ ε := fun q hq => by
    have := hδ₁' (lt_of_lt_of_le (mem_ball.1 hq) (min_le_left _ _))
    rw [dist_eq_norm] at this
    exact this.le
  -- a radius `r` adapted to the continuity of `H` and to `Ω`
  have hΩ := hyp.isOpen
  have hHcont : ContinuousOn H Ω :=
    (hyp.contDiffOn.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      hΩ le_rfl
  obtain ⟨δ₃, hδ₃, hδ₃'⟩ := Metric.continuousAt_iff.1
    (hHcont.continuousAt (hΩ.mem_nhds hx₀)) δ₀ hδ₀
  obtain ⟨δ₄, hδ₄, hδ₄'⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  set r := min (min δ₀ δ₃) δ₄ / 8 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr8 : 8 * r ≤ δ₄ := by rw [hr]; linarith [min_le_right (min δ₀ δ₃) δ₄]
  have hr8' : 8 * r ≤ δ₀ := by
    rw [hr]; linarith [min_le_left (min δ₀ δ₃) δ₄, min_le_left δ₀ δ₃]
  have hr8'' : 8 * r ≤ δ₃ := by
    rw [hr]; linarith [min_le_left (min δ₀ δ₃) δ₄, min_le_right δ₀ δ₃]
  have hballΩ : ∀ t, t < 8 * r → closedBall x₀ t ⊆ Ω := fun t ht =>
    (closedBall_subset_ball (by linarith)).trans hδ₄'
  have hgraphball : ∀ y ∈ ball x₀ (4 * r), (y, H y) ∈ ball θ₀ δ₀ := by
    intro y hy
    have hy' : dist y x₀ < 4 * r := mem_ball.1 hy
    have h1 : dist (H y) (H x₀) < δ₀ := hδ₃' (by linarith)
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (by linarith) h1
  -- the compactly supported replacement of `v`
  let ψ : ContDiffBump x₀ := ⟨6 * r, 7 * r, by positivity, by linarith⟩
  set u : V → W := fun y => ψ y • v y with hu
  have hψsupp : tsupport ψ ⊆ Ω := by
    rw [ψ.tsupport_eq]; exact hballΩ _ (by simp [ψ]; linarith)
  have huC : ContDiff ℝ 2 u := contDiff_smul_of_tsupport hΩ ψ.contDiff hψsupp hyp.contDiffOn
  have huc : HasCompactSupport u := ψ.hasCompactSupport.smul_right
  have hueq : ∀ y ∈ ball x₀ (6 * r), fderiv ℝ (fderiv ℝ u) y = H y := by
    have hloc : ∀ z ∈ ball x₀ (6 * r), u =ᶠ[nhds z] v := by
      intro z hz
      filter_upwards [isOpen_ball.mem_nhds hz] with t ht
      have : ψ t = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall ht)
      simp [hu, this]
    intro y hy
    have h1 : fderiv ℝ u =ᶠ[nhds y] fderiv ℝ v := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact (hloc z hz).fderiv_eq
    exact h1.fderiv_eq
  -- the inner cutoff
  let η : ContDiffBump x₀ := ⟨r, 2 * r, hr0, by linarith⟩
  obtain ⟨K, hK⟩ := hcore u huC huc η η.contDiff η.hasCompactSupport (ε + ‖L‖) (by positivity)
  refine ⟨r, hr0, K, hballΩ _ (by linarith), fun h hh => ?_⟩
  -- the local inequality on the support of `η`
  have hloc : ∀ y, η y ≠ 0 →
      ‖A (fderiv ℝ (fderiv ℝ u) (y + h) - fderiv ℝ (fderiv ℝ u) y)‖ ≤
        ε * ‖fderiv ℝ (fderiv ℝ u) (y + h) - fderiv ℝ (fderiv ℝ u) y‖ + (ε + ‖L‖) * ‖h‖ := by
    intro y hy
    have hy2 : y ∈ ball x₀ (2 * r) := by
      have := Function.mem_support.2 hy
      rwa [η.support_eq] at this
    have hyh : y + h ∈ ball x₀ (3 * r) := by
      rw [mem_ball] at hy2 ⊢
      calc dist (y + h) x₀ ≤ dist (y + h) y + dist y x₀ := dist_triangle _ _ _
        _ = ‖h‖ + dist y x₀ := by rw [dist_eq_norm]; simp
        _ < 3 * r := by linarith
    have hy3 : y ∈ ball x₀ (3 * r) := ball_subset_ball (by linarith) hy2
    rw [hueq y (ball_subset_ball (by linarith) hy3),
      hueq (y + h) (ball_subset_ball (by linarith) hyh)]
    have hyΩ : y ∈ Ω := hballΩ (3 * r) (by linarith) (ball_subset_closedBall hy3)
    have hyhΩ : y + h ∈ Ω := hballΩ (3 * r) (by linarith) (ball_subset_closedBall hyh)
    have := symbol_diff_bound (convex_ball θ₀ δ₀) hFdiff hFb
      (hgraphball y (ball_subset_ball (by linarith) hy3))
      (hgraphball (y + h) (ball_subset_ball (by linarith) hyh)) (hyp.eqn y hyΩ)
      (hyp.eqn (y + h) hyhΩ)
    simpa [hAdef] using this
  have hmain := hK h hloc
  -- compare with the integral over the small ball
  have heq : Set.EqOn (fun y => ‖((fwdDiff h)^[1] H) y‖ ^ 2)
      (fun y => ‖η y • (fderiv ℝ (fderiv ℝ u) (y + h) - fderiv ℝ (fderiv ℝ u) y)‖ ^ 2)
      (ball x₀ r) := by
    intro y hy
    have hη1 : η y = 1 := η.one_of_mem_closedBall (ball_subset_closedBall hy)
    have hyh : y + h ∈ ball x₀ (6 * r) := by
      rw [mem_ball] at hy ⊢
      calc dist (y + h) x₀ ≤ dist (y + h) y + dist y x₀ := dist_triangle _ _ _
        _ = ‖h‖ + dist y x₀ := by rw [dist_eq_norm]; simp
        _ < 6 * r := by linarith
    simp only [Function.iterate_one, fwdDiff, hη1, one_smul]
    rw [hueq y (ball_subset_ball (by linarith) hy), hueq (y + h) hyh]
  have hint : Integrable (fun y =>
      ‖η y • (fderiv ℝ (fderiv ℝ u) (y + h) - fderiv ℝ (fderiv ℝ u) y)‖ ^ 2) := by
    have hc : Continuous fun y => η y • (fderiv ℝ (fderiv ℝ u) (y + h) - fderiv ℝ (fderiv ℝ u) y) :=
      (η.contDiff (n := 0)).continuous.smul
        (((Plancherel.continuous_hessian huC).comp (continuous_id.add continuous_const)).sub
          (Plancherel.continuous_hessian huC))
    have hs : HasCompactSupport fun y =>
        η y • (fderiv ℝ (fderiv ℝ u) (y + h) - fderiv ℝ (fderiv ℝ u) y) :=
      η.hasCompactSupport.smul_right
    exact ((continuous_pow 2).comp hc.norm).integrable_of_hasCompactSupport
      (hs.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  calc ∫ y in ball x₀ r, ‖((fwdDiff h)^[1] H) y‖ ^ 2
      = ∫ y in ball x₀ r,
          ‖η y • (fderiv ℝ (fderiv ℝ u) (y + h) - fderiv ℝ (fderiv ℝ u) y)‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_ball heq
    _ ≤ ∫ y, ‖η y • (fderiv ℝ (fderiv ℝ u) (y + h) - fderiv ℝ (fderiv ℝ u) y)‖ ^ 2 :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun y => by positivity)
    _ ≤ K * ‖h‖ ^ 2 := hmain
    _ = K * ‖h‖ ^ (2 * 1) := by rw [mul_one]

end ProjectiveFaces.Nested
