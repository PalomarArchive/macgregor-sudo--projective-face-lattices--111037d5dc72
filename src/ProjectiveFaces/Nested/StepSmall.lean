module

public import ProjectiveFaces.Nested.StepSmallFixed
public import ProjectiveFaces.Nested.StepGlobal
public import ProjectiveFaces.Nested.OrderOne

/-!
# The one-step inequality for small steps

* `smallStep_core`: the frozen-coefficient step with the cutoffs of `exists_scaled_cutoff`, for all small
  steps and nested radii at once, with a remainder `C ‖h‖^j (R - r)^(-j)`.
* `stepEstimate_small`: the one-step inequality for small steps. Freeze the coefficient
  `L = DF(x₀, D²v x₀)`, replace `F` by a smooth map with bounded derivatives agreeing with it near the
  graph point (`exists_global_smooth`) and `v` by a compactly supported `C²` map agreeing with it near
  `x₀`, choose the oscillation bound `ε'` so that the coefficient of the step is small, and then the radius
  `ρ` by continuity.
-/

@[expose] public section

open MeasureTheory Metric Finset
open scoped ENNReal ContDiff

namespace ProjectiveFaces.Nested

variable {V W G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Two maps that agree on `B(x₀, s)` have the same `j`-th differences in `L²(B(x₀, t))` when
`t + n ‖h‖ ≤ s`. -/
theorem eLpNorm_fwdDiff_congr_ball {E : Type*} [NormedAddCommGroup E] {f g : V → E} {x₀ : V}
    {s t : ℝ} (hfg : ∀ y ∈ ball x₀ s, f y = g y) (h : V) (n : ℕ) (hts : t + n * ‖h‖ ≤ s)
    {μ : Measure V} :
    eLpNorm ((fwdDiff h)^[n] f) 2 (μ.restrict (ball x₀ t)) =
      eLpNorm ((fwdDiff h)^[n] g) 2 (μ.restrict (ball x₀ t)) := by
  refine eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
  refine fwdDiff_iter_congr h y n fun m hm => hfg _ ?_
  rw [mem_ball, dist_eq_norm] at hy ⊢
  have : ‖m • h‖ ≤ n * ‖h‖ := by
    refine norm_nsmul_le.trans ?_
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  calc ‖y + m • h - x₀‖ = ‖(y - x₀) + m • h‖ := by congr 1; abel
    _ ≤ ‖y - x₀‖ + ‖m • h‖ := norm_add_le _ _
    _ < s := by linarith

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 2000000 in
/-- **The frozen-coefficient step for all small steps.** -/
theorem smallStep_core {vt : V → W} (hvt : ContDiff ℝ 2 vt) {j : ℕ} (hj : 2 ≤ j)
    {Φ : V × (V →L[ℝ] V →L[ℝ] W) → G} (hΦ : ContDiff ℝ (j + 1) Φ) {B : ℝ}
    (hB : ∀ k ≤ j + 1, ∀ z, ‖iteratedFDeriv ℝ k Φ z‖ ≤ B)
    (L : V × (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G) {CA : NNReal}
    (hCA : ∀ w : V → W, ContDiff ℝ 2 w → HasCompactSupport w →
      eLpNorm (fun x => fderiv ℝ (fderiv ℝ w) x) 2 volume ≤
        CA * eLpNorm (fun x => (L.comp (ContinuousLinearMap.inr ℝ V (V →L[ℝ] V →L[ℝ] W)))
          (fderiv ℝ (fderiv ℝ w) x)) 2 volume)
    {ε : ℝ} (hε : 0 ≤ ε) (hCAε : (CA : ℝ) * ε ≤ 1 / 2)
    {x₀ : V} {θ₀ : V × (V →L[ℝ] V →L[ℝ] W)} {ρ T ε' : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hT : (2 * j + 4) * ρ ≤ T) (hε' : 0 ≤ ε')
    (hsm : oscGain (V × (V →L[ℝ] V →L[ℝ] W)) j * ENNReal.ofReal ε' ≤ 1)
    (hzero : ∀ y ∈ ball x₀ T, Φ (y, fderiv ℝ (fderiv ℝ vt) y) = 0)
    (hDΦ : ∀ y ∈ ball x₀ T, ‖fderiv ℝ Φ (y, fderiv ℝ (fderiv ℝ vt) y) - L‖ ≤ ε)
    (hosc : ∀ y ∈ ball x₀ T, ‖(y, fderiv ℝ (fderiv ℝ vt) y) - θ₀‖ ≤ ε')
    {Llow : ℝ≥0∞} (hLlow : Llow ≠ ⊤)
    (hlow : ∀ h : V, ‖h‖ ≤ ρ → ∀ i < j, eLpNorm ((fwdDiff h)^[i] (fderiv ℝ (fderiv ℝ vt))) 2
      (volume.restrict (ball x₀ T)) ≤ Llow * ‖h‖ₑ ^ i) :
    ∃ bE : ℝ≥0∞, bE ≠ ⊤ ∧ ∀ h : V, ‖h‖ ≤ ρ → ∀ r R, ρ ≤ r → r < R → R ≤ 2 * ρ →
      8 * j * ‖h‖ ≤ R - r →
      eLpNorm ((fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ vt))) 2 (volume.restrict (ball x₀ r)) ≤
        smallGain (V × (V →L[ℝ] V →L[ℝ] W)) CA B j * ENNReal.ofReal ε' *
          eLpNorm ((fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ vt))) 2 (volume.restrict (ball x₀ R)) +
        bE * ENNReal.ofReal (1 / (R - r) ^ j) * ‖h‖ₑ ^ j := by
  obtain ⟨C, hC0, hcut⟩ := exists_scaled_cutoff x₀ hρ j
  set A := L.comp (ContinuousLinearMap.inr ℝ V (V →L[ℝ] V →L[ℝ] W)) with hA
  set L' := volume (ball x₀ T) ^ ((2 : ℝ≥0∞).toReal⁻¹) * ENNReal.ofReal (max ε' 1) + Llow
    with hL'
  set Sc := ∑ ab ∈ antidiagonal j, (j.choose ab.1 : ℝ≥0∞) with hSc
  set Q := 2 * (CA : ℝ≥0∞) * ENNReal.ofReal (B * 2 ^ (j * j)) * prodCount j *
    prodGain (eucLam (V × (V →L[ℝ] V →L[ℝ] W))) j * ‖eucMap (V × (V →L[ℝ] V →L[ℝ] W))‖ₑ
    with hQ
  set α1 := 1 + 2 * (CA : ℝ≥0∞) * ENNReal.ofReal (ε + ‖A‖) with hα1
  have hvol : volume (ball x₀ T) ≠ ⊤ := measure_ball_lt_top.ne
  have hVT : volume (ball x₀ T) ^ ((2 : ℝ≥0∞).toReal⁻¹) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol
  have hpc := prodCount_ne_top j
  have hpg := prodGain_ne_top (eucLam (V × (V →L[ℝ] V →L[ℝ] W))) j
  refine ⟨α1 * ENNReal.ofReal (24 * C) * Llow +
    Q * Sc * ENNReal.ofReal (C * 8 ^ j) * L', by
      have : Sc ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => by simp
      finiteness, fun h hh r R hr hrR hR hstep => ?_⟩
  set d := R - r with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd1 : d ≤ 1 := by rw [hd]; linarith
  have hd8 : 0 < d / 8 := by positivity
  -- the two cutoffs
  obtain ⟨η, hηC, hηc, hη01, hη1, hηs, hηd⟩ :=
    hcut r (r + d / 4) hr (by linarith) (by rw [hd]; linarith) (by linarith)
  obtain ⟨χ, hχC, hχc, hχ01, hχ1, hχs, hχd⟩ :=
    hcut (r + 5 * d / 8) (r + 3 * d / 4) (by linarith) (by linarith) (by rw [hd]; linarith)
      (by linarith)
  have eη : r + d / 4 - r = d / 4 := by ring
  have eχ : r + 3 * d / 4 - (r + 5 * d / 8) = d / 8 := by ring
  rw [eη] at hηd
  rw [eχ] at hχd
  have hdη1 : ∀ y, ‖fderiv ℝ η y‖ ≤ C / (d / 4) := fun y => by
    have := hηd 1 (by omega) y
    rwa [norm_iteratedFDeriv_one, pow_one] at this
  have hdη2 : ∀ y, ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ C / (d / 4) ^ 2 := fun y => by
    have := hηd 2 hj y
    rwa [← norm_iteratedFDeriv_one (fderiv ℝ η), norm_iteratedFDeriv_fderiv]
  have hMχ : ∀ a ≤ j, ∀ y, ‖iteratedFDeriv ℝ a χ y‖ ≤ C / (d / 8) ^ j := fun a ha y => by
    refine (hχd a ha y).trans (div_le_div_of_nonneg_left hC0 (by positivity) ?_)
    exact pow_le_pow_of_le_one hd8.le (by linarith) ha
  have hfix := smallStep_fixed hvt hj hΦ hB L hCA hε hCAε hρ hT hε' hsm hzero hDΦ hosc h hh
    (hlow h hh) hr hrR hR hstep hηC hηc hη01 hη1 hηs (by positivity) (by positivity) hdη1 hdη2
    hχC hχc hχ01 hχ1 hχs hMχ
  refine hfix.trans (add_le_add le_rfl ?_)
  -- the remainder constant
  set D := ENNReal.ofReal (1 / d ^ j) with hD
  have hdj2 : d ^ j ≤ d ^ 2 := pow_le_pow_of_le_one hd0.le hd1 hj
  have hd21 : d ^ 2 ≤ d := by nlinarith
  have hdjpos : 0 < d ^ j := by positivity
  have hcη : 2 * ENNReal.ofReal (C / (d / 4)) + ENNReal.ofReal (C / (d / 4) ^ 2) ≤
      ENNReal.ofReal (24 * C) * D := by
    rw [hD, ← ENNReal.ofReal_mul (by positivity)]
    have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal (C / (d / 4)) = ENNReal.ofReal (2 * (C / (d / 4))) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e3 : 2 * (C / (d / 4)) + C / (d / 4) ^ 2 = 8 * C / d + 16 * C / d ^ 2 := by
      field_simp; ring
    rw [e3]
    have i1 : 8 * C / d ≤ 8 * C / d ^ j :=
      div_le_div_of_nonneg_left (by positivity) hdjpos (hdj2.trans hd21)
    have i2 : 16 * C / d ^ 2 ≤ 16 * C / d ^ j :=
      div_le_div_of_nonneg_left (by positivity) hdjpos hdj2
    calc 8 * C / d + 16 * C / d ^ 2 ≤ 8 * C / d ^ j + 16 * C / d ^ j := add_le_add i1 i2
      _ = 24 * C * (1 / d ^ j) := by ring
  have hSχ : ∑ ab ∈ antidiagonal j, (j.choose ab.1 : ℝ≥0∞) * ENNReal.ofReal (C / (d / 8) ^ j) =
      Sc * (ENNReal.ofReal (C * 8 ^ j) * D) := by
    rw [hSc, Finset.sum_mul, hD, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [div_pow]; field_simp
  rw [hSχ, ← hA, ← hα1, ← hL']
  calc (α1 * (2 * ENNReal.ofReal (C / (d / 4)) + ENNReal.ofReal (C / (d / 4) ^ 2)) * Llow +
        2 * CA * ENNReal.ofReal (B * 2 ^ (j * j)) * prodCount j *
          prodGain (eucLam (V × (V →L[ℝ] V →L[ℝ] W))) j * ‖eucMap (V × (V →L[ℝ] V →L[ℝ] W))‖ₑ *
          (Sc * (ENNReal.ofReal (C * 8 ^ j) * D)) * L') * ‖h‖ₑ ^ j
      ≤ (α1 * (ENNReal.ofReal (24 * C) * D) * Llow +
        Q * (Sc * (ENNReal.ofReal (C * 8 ^ j) * D)) * L') * ‖h‖ₑ ^ j := by
        rw [hQ]; gcongr
    _ = _ := by ring

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 2000000 in
/-- **The one-step inequality for small steps** `8 j ‖h‖ ≤ R - r`, in `L²` form, on balls of radius
at most a prescribed `ρ₁`. This is the frozen-coefficient argument: the frozen estimate
(`eLpNorm_frozen_absorb`) applied to `η δ_h^j ṽ` for a globalization `ṽ` of `v`, the commutator bound
`eLpNorm_hessian_cutoff_sub_le`, the leading-term bound `norm_leading_le`, the product bound
`eLpNorm_prodWeight_le` and the cut-off difference bound `eLpNorm_fwdDiff_cutoff_le`. -/
theorem stepEstimate_small {F : V × (V →L[ℝ] V →L[ℝ] W) → G} {v : V → W} {Ω : Set V}
    (hyp : InjectiveEllipticHyp F v Ω) {j : ℕ} (hj : 2 ≤ j)
    (hlow : ∀ i, 1 ≤ i → i < j → DiffBoundAt (fderiv ℝ (fderiv ℝ v)) Ω i) (x₀ : V)
    (hx₀ : x₀ ∈ Ω) (ρ₁ : ℝ) (hρ₁ : 0 < ρ₁) :
    ∃ ρ > 0, ρ ≤ ρ₁ ∧ closedBall x₀ (2 * ρ) ⊆ Ω ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      2 * a ^ 2 * 2 ^ (2 * j) < 1 ∧ ∀ h : V, 0 < ‖h‖ → ‖h‖ ≤ ρ →
        ∀ r R, ρ ≤ r → r < R → R ≤ 2 * ρ → 8 * j * ‖h‖ ≤ R - r →
          eLpNorm ((fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ v))) 2 (volume.restrict (ball x₀ r)) ≤
            ENNReal.ofReal a *
              eLpNorm ((fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ v))) 2 (volume.restrict (ball x₀ R)) +
            ENNReal.ofReal (b * ‖h‖ ^ j / (R - r) ^ j) := by
  set H := fderiv ℝ (fderiv ℝ v) with hHdef
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  obtain ⟨U, hU, hgraph, hFU⟩ := hyp.smooth
  set θ₀ : V × (V →L[ℝ] V →L[ℝ] W) := (x₀, H x₀) with hθ₀
  have hθ₀U : θ₀ ∈ U := hgraph x₀ hx₀
  set L := fderiv ℝ F θ₀ with hL
  set A := L.comp (ContinuousLinearMap.inr ℝ V (V →L[ℝ] V →L[ℝ] W)) with hA
  obtain ⟨CA, hCA⟩ := Plancherel.frozenL2 A (fun ξ hξ => hyp.symbol x₀ hx₀ ξ hξ)
  have hCA0 : (0 : ℝ) ≤ CA := CA.2
  set ε : ℝ := 1 / (2 * ((CA : ℝ) + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hCAε : (CA : ℝ) * ε ≤ 1 / 2 := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- the smooth replacement of `F`
  obtain ⟨Φ, hΦC, ⟨B, hB⟩, δΦ, hδΦ, hΦF⟩ := exists_global_smooth hU hFU hθ₀U (j + 1)
  have hΦj : ContDiff ℝ (j + 1) Φ := hΦC.of_le (by exact_mod_cast le_top)
  have hLΦ : fderiv ℝ Φ θ₀ = L :=
    (Filter.eventuallyEq_of_mem (ball_mem_nhds θ₀ hδΦ) fun z hz => hΦF z hz).fderiv_eq
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1
    ((hΦC.continuous_fderiv (by simp)).continuousAt (x := θ₀)) ε hεpos
  -- the oscillation bound `ε'`
  set KE := smallGain (V × (V →L[ℝ] V →L[ℝ] W)) CA B j with hKE
  set og := oscGain (V × (V →L[ℝ] V →L[ℝ] W)) j with hog
  have hKE0 : 0 ≤ KE.toReal := ENNReal.toReal_nonneg
  have hog0 : 0 ≤ og.toReal := ENNReal.toReal_nonneg
  set Dn : ℝ := (KE.toReal + og.toReal + 1) * 2 ^ (j + 1) with hDn
  have hDn0 : 0 < Dn := by positivity
  set ε' : ℝ := 1 / Dn with hε'
  have hε'0 : 0 < ε' := by positivity
  have hsm : og * ENNReal.ofReal ε' ≤ 1 := by
    have hogne : og ≠ ⊤ := oscGain_ne_top _ j
    rw [← ENNReal.ofReal_toReal hogne, ← ENNReal.ofReal_mul hog0, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hε', mul_one_div, div_le_one hDn0, hDn]
    have : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  -- the compactly supported replacement of `v`
  obtain ⟨δΩ, hδΩ, hballΩ⟩ := Metric.isOpen_iff.1 hyp.isOpen x₀ hx₀
  let ψ : ContDiffBump x₀ := ⟨δΩ / 2, 3 * δΩ / 4, by positivity, by linarith⟩
  set vt : V → W := fun y => ψ y • v y with hvtdef
  have hψsupp : tsupport ψ ⊆ Ω := by
    rw [ψ.tsupport_eq]; exact (closedBall_subset_ball (by simp [ψ]; linarith)).trans hballΩ
  have hvt : ContDiff ℝ 2 vt := contDiff_smul_of_tsupport hyp.isOpen ψ.contDiff hψsupp hyp.contDiffOn
  have hvtc : HasCompactSupport vt := ψ.hasCompactSupport.smul_right
  have hueq : ∀ y ∈ ball x₀ (δΩ / 2), fderiv ℝ (fderiv ℝ vt) y = H y := by
    have hloc : ∀ z ∈ ball x₀ (δΩ / 2), vt =ᶠ[nhds z] v := by
      intro z hz
      filter_upwards [isOpen_ball.mem_nhds hz] with t ht
      have : ψ t = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall ht)
      simp [hvtdef, this]
    intro y hy
    have h1 : fderiv ℝ vt =ᶠ[nhds y] fderiv ℝ v := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact (hloc z hz).fderiv_eq
    exact h1.fderiv_eq
  -- lower-order bounds and continuity of the Hessian
  have hHm : StronglyMeasurable H := by
    borelize (V →L[ℝ] V →L[ℝ] W)
    borelize (V →L[ℝ] W)
    exact (measurable_fderiv ℝ (fderiv ℝ v)).stronglyMeasurable
  have hHcont : ContinuousOn H Ω :=
    (hyp.contDiffOn.fderiv_of_isOpen hyp.isOpen (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      hyp.isOpen (by norm_num)
  obtain ⟨rl, hrl, cl, hcl, hLow⟩ := exists_eLpNorm_lowOrder hHm hHcont hlow hx₀
  obtain ⟨M, hM0, hM⟩ := hessian_norm_bound hvt hvtc
  set τ := min ε' (min δ₁ δΦ / 2) with hτ
  have hτ0 : 0 < τ := lt_min hε'0 (by positivity)
  obtain ⟨δ₃, hδ₃, hδ₃'⟩ := Metric.continuousAt_iff.1
    (hHcont.continuousAt (hyp.isOpen.mem_nhds hx₀)) τ hτ0
  -- the radius
  set σ := min (min ρ₁ 1) (min (δΩ / 2) (min rl (min δ₃ τ))) with hσ
  have hσ0 : 0 < σ := by
    refine lt_min (lt_min hρ₁ one_pos) (lt_min (by positivity) (lt_min hrl (lt_min hδ₃ hτ0)))
  have hσρ₁ : σ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hσ1 : σ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hσΩ : σ ≤ δΩ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσrl : σ ≤ rl := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσδ₃ : σ ≤ δ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hστ : σ ≤ τ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have h34 : (0 : ℝ) < 3 * j + 4 := by positivity
  set ρ := σ / (3 * j + 4) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρσ : (3 * j + 4) * ρ = σ := by rw [hρdef]; field_simp
  have hρle : ρ ≤ σ := by rw [hρdef]; exact div_le_self hσ0.le (by linarith)
  set T := (2 * (j : ℝ) + 4) * ρ with hT
  have hTσ : T + j * ρ ≤ σ := by rw [hT, ← hρσ]; ring_nf; linarith
  have hjρ0 : 0 ≤ (j : ℝ) * ρ := by positivity
  have hTσ' : T ≤ σ := by linarith
  -- the properties on `B(x₀, T)`
  have hyT : ∀ y ∈ ball x₀ T, y ∈ ball x₀ (δΩ / 2) ∧ y ∈ Ω ∧ ‖(y, H y) - θ₀‖ < τ := by
    intro y hy
    have hy' : dist y x₀ < T := mem_ball.1 hy
    have hyΩ2 : y ∈ ball x₀ (δΩ / 2) := mem_ball.2 (by linarith)
    refine ⟨hyΩ2, hballΩ (ball_subset_ball (by linarith) hyΩ2), ?_⟩
    have h1 : dist (H y) (H x₀) < τ := hδ₃' (by linarith)
    rw [hθ₀, Prod.mk_sub_mk, Prod.norm_def]
    rw [dist_eq_norm] at h1 hy'
    exact max_lt (by linarith) h1
  have hzero : ∀ y ∈ ball x₀ T, Φ (y, fderiv ℝ (fderiv ℝ vt) y) = 0 := by
    intro y hy
    obtain ⟨hy1, hy2, hy3⟩ := hyT y hy
    rw [hueq y hy1, hΦF _ (by
      rw [mem_ball, dist_eq_norm]
      linarith [min_le_right δ₁ δΦ, min_le_right ε' (min δ₁ δΦ / 2)])]
    exact hyp.eqn y hy2
  have hDΦ : ∀ y ∈ ball x₀ T, ‖fderiv ℝ Φ (y, fderiv ℝ (fderiv ℝ vt) y) - L‖ ≤ ε := by
    intro y hy
    obtain ⟨hy1, -, hy3⟩ := hyT y hy
    rw [hueq y hy1, ← hLΦ, ← dist_eq_norm]
    refine (hδ₁' ?_).le
    rw [dist_eq_norm]
    linarith [min_le_left δ₁ δΦ, min_le_right ε' (min δ₁ δΦ / 2)]
  have hosc : ∀ y ∈ ball x₀ T, ‖(y, fderiv ℝ (fderiv ℝ vt) y) - θ₀‖ ≤ ε' := by
    intro y hy
    obtain ⟨hy1, -, hy3⟩ := hyT y hy
    rw [hueq y hy1]
    exact hy3.le.trans (min_le_left _ _)
  set VT := volume (ball x₀ T) ^ ((2 : ℝ≥0∞).toReal⁻¹) with hVT
  have hVTne : VT ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  set Llow := ENNReal.ofReal cl + VT * ENNReal.ofReal M with hLlow
  have hLlowne : Llow ≠ ⊤ := by finiteness
  have hlowT : ∀ h : V, ‖h‖ ≤ ρ → ∀ i < j, eLpNorm ((fwdDiff h)^[i] (fderiv ℝ (fderiv ℝ vt))) 2
      (volume.restrict (ball x₀ T)) ≤ Llow * ‖h‖ₑ ^ i := by
    intro h hh i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · simp only [Function.iterate_zero, pow_zero, mul_one]
      have := eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict (ball x₀ T)) (C := M)
        (Plancherel.continuous_hessian hvt).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => hM y)
      rw [Measure.restrict_apply_univ] at this
      exact this.trans le_add_self
    · have hcongr := eLpNorm_fwdDiff_congr_ball (μ := volume) (s := δΩ / 2) (t := T) hueq h i (by
        have : (i : ℝ) * ‖h‖ ≤ j * ρ := mul_le_mul (by exact_mod_cast hi.le) hh (norm_nonneg _)
          (Nat.cast_nonneg _)
        linarith)
      rw [hcongr]
      refine (hLow i hi1 hi h (hh.trans (hρle.trans hσrl)) T (hTσ'.trans hσrl)).trans ?_
      rw [ENNReal.ofReal_mul hcl, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      gcongr
      exact le_self_add
  obtain ⟨bE, hbE, hcore⟩ := smallStep_core hvt hj hΦj hB L hCA hεpos.le hCAε hρ0
    (hρle.trans hσ1) le_rfl hε'0.le hsm hzero hDΦ hosc hLlowne hlowT
  -- the output
  have h2ρ : 2 * ρ < T := by rw [hT]; nlinarith
  have hsub : closedBall x₀ (2 * ρ) ⊆ Ω :=
    (closedBall_subset_ball (show 2 * ρ < δΩ / 2 by linarith)).trans
      ((ball_subset_ball (show δΩ / 2 ≤ δΩ by linarith)).trans hballΩ)
  refine ⟨ρ, hρ0, hρle.trans hσρ₁, hsub, KE.toReal * ε', bE.toReal, by positivity,
    ENNReal.toReal_nonneg, ?_, fun h h0 hh r R hr hrR hR hstep => ?_⟩
  · have hu : KE.toReal * ε' * 2 ^ (j + 1) ≤ 1 := by
      rw [hε', mul_one_div, div_mul_eq_mul_div, div_le_one hDn0, hDn]
      have : (0 : ℝ) < 2 ^ (j + 1) := by positivity
      nlinarith
    have hu0 : 0 ≤ KE.toReal * ε' * 2 ^ (j + 1) := by positivity
    have e : 2 * (KE.toReal * ε') ^ 2 * 2 ^ (2 * j) * 2 = (KE.toReal * ε' * 2 ^ (j + 1)) ^ 2 := by
      ring
    nlinarith
  · have hjh : (j : ℝ) * ‖h‖ ≤ j * ρ := mul_le_mul_of_nonneg_left hh hj0.le
    have hc1 := eLpNorm_fwdDiff_congr_ball (μ := volume) (s := δΩ / 2) (t := r) hueq h j (by
      linarith)
    have hc2 := eLpNorm_fwdDiff_congr_ball (μ := volume) (s := δΩ / 2) (t := R) hueq h j (by
      linarith)
    rw [← hc1, ← hc2]
    refine (hcore h hh r R hr hrR hR hstep).trans (le_of_eq ?_)
    have hd : 0 < R - r := by linarith
    rw [ENNReal.ofReal_mul hKE0, ENNReal.ofReal_toReal (smallGain_ne_top _ CA B j)]
    congr 1
    rw [show bE.toReal * ‖h‖ ^ j / (R - r) ^ j = bE.toReal * (1 / (R - r) ^ j) * ‖h‖ ^ j by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hbE, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end ProjectiveFaces.Nested
