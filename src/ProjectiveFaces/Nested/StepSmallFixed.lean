module

public import ProjectiveFaces.Nested.StepSmallParts

/-!
# The frozen-coefficient step for one small step and one pair of radii

`smallStep_fixed`: let `ṽ` be `C²` with Hessian `H̃`, and suppose that on the ball `B(x₀, T)` the
equation `Φ (y, H̃ y) = 0` holds, the derivative of `Φ` along the graph is within `ε` of a fixed `L`, and
the graph stays within `ε'` of a point `θ₀`. Let `A = L ∘ inr` satisfy the frozen estimate with constant
`C_A`, `C_A ε ≤ 1/2`, and let the lower differences of `H̃` of orders `< j` be `O(‖h‖^i)` in `L²(B(x₀, T))`.
For a step `h` with `8 j ‖h‖ ≤ R - r` and cutoffs `η` (between `r` and `r + (R - r)/4`) and `χ` (between
`r + 5(R - r)/8` and `r + 3(R - r)/4`), the `L²` norms `S t` of `δ_h^j H̃` on `B(x₀, t)` satisfy
`S r ≤ smallGain · ε' · S R + C ‖h‖^j`, with `C` explicit in the cutoff bounds.

The proof is the frozen-coefficient argument of L. Nirenberg (*On elliptic partial differential
equations*, Ann. Sc. Norm. Pisa 13 (1959), Lecture II): the frozen estimate applied to `η δ_h^j ṽ`
(`eLpNorm_frozen_absorb`), the commutator bound (`eLpNorm_hessian_cutoff_sub_le`), the pointwise
leading-term bound (`norm_frozen_pointwise`), Hölder and interpolation for the products of differences
(`eLpNorm_prodWeight_le`) and the discrete Leibniz rule for the cut-off graph
(`eLpNorm_fwdDiff_cutoff_le`).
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

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- **One small step on one pair of radii.** -/
theorem smallStep_fixed {vt : V → W} (hvt : ContDiff ℝ 2 vt) {j : ℕ} (hj : 2 ≤ j)
    {Φ : V × (V →L[ℝ] V →L[ℝ] W) → G} (hΦ : ContDiff ℝ (j + 1) Φ) {B : ℝ}
    (hB : ∀ k ≤ j + 1, ∀ z, ‖iteratedFDeriv ℝ k Φ z‖ ≤ B)
    (L : V × (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G) {CA : NNReal}
    (hCA : ∀ w : V → W, ContDiff ℝ 2 w → HasCompactSupport w →
      eLpNorm (fun x => fderiv ℝ (fderiv ℝ w) x) 2 volume ≤
        CA * eLpNorm (fun x => (L.comp (ContinuousLinearMap.inr ℝ V (V →L[ℝ] V →L[ℝ] W)))
          (fderiv ℝ (fderiv ℝ w) x)) 2 volume)
    {ε : ℝ} (hε : 0 ≤ ε) (hCAε : (CA : ℝ) * ε ≤ 1 / 2)
    {x₀ : V} {θ₀ : V × (V →L[ℝ] V →L[ℝ] W)} {ρ T ε' : ℝ} (hρ : 0 < ρ)
    (hT : (2 * j + 4) * ρ ≤ T) (hε' : 0 ≤ ε')
    (hsm : oscGain (V × (V →L[ℝ] V →L[ℝ] W)) j * ENNReal.ofReal ε' ≤ 1)
    (hzero : ∀ y ∈ ball x₀ T, Φ (y, fderiv ℝ (fderiv ℝ vt) y) = 0)
    (hDΦ : ∀ y ∈ ball x₀ T, ‖fderiv ℝ Φ (y, fderiv ℝ (fderiv ℝ vt) y) - L‖ ≤ ε)
    (hosc : ∀ y ∈ ball x₀ T, ‖(y, fderiv ℝ (fderiv ℝ vt) y) - θ₀‖ ≤ ε')
    {Llow : ℝ≥0∞} (h : V) (hh : ‖h‖ ≤ ρ)
    (hlow : ∀ i < j, eLpNorm ((fwdDiff h)^[i] (fderiv ℝ (fderiv ℝ vt))) 2
      (volume.restrict (ball x₀ T)) ≤ Llow * ‖h‖ₑ ^ i)
    {r R : ℝ} (_hr : ρ ≤ r) (hrR : r < R) (hR : R ≤ 2 * ρ) (hstep : 8 * j * ‖h‖ ≤ R - r)
    {η : V → ℝ} (hηC : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) (hη1 : ∀ y ∈ closedBall x₀ r, η y = 1)
    (hηs : tsupport η ⊆ closedBall x₀ (r + (R - r) / 4)) {c1 c2 : ℝ} (hc1 : 0 ≤ c1)
    (hc2 : 0 ≤ c2) (hd1 : ∀ y, ‖fderiv ℝ η y‖ ≤ c1)
    (hd2 : ∀ y, ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ c2)
    {χ : V → ℝ} (hχC : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (hχ1 : ∀ y ∈ closedBall x₀ (r + 5 * (R - r) / 8), χ y = 1)
    (hχs : tsupport χ ⊆ closedBall x₀ (r + 3 * (R - r) / 4)) {Mχ : ℝ}
    (hMχ : ∀ a ≤ j, ∀ y, ‖iteratedFDeriv ℝ a χ y‖ ≤ Mχ) :
    eLpNorm ((fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ vt))) 2 (volume.restrict (ball x₀ r)) ≤
      smallGain (V × (V →L[ℝ] V →L[ℝ] W)) CA B j * ENNReal.ofReal ε' *
        eLpNorm ((fwdDiff h)^[j] (fderiv ℝ (fderiv ℝ vt))) 2 (volume.restrict (ball x₀ R)) +
      ((1 + 2 * CA * ENNReal.ofReal
          (ε + ‖L.comp (ContinuousLinearMap.inr ℝ V (V →L[ℝ] V →L[ℝ] W))‖)) *
          (2 * ENNReal.ofReal c1 + ENNReal.ofReal c2) * Llow +
        2 * CA * ENNReal.ofReal (B * 2 ^ (j * j)) * prodCount j *
          prodGain (eucLam (V × (V →L[ℝ] V →L[ℝ] W))) j * ‖eucMap (V × (V →L[ℝ] V →L[ℝ] W))‖ₑ *
          (∑ ab ∈ antidiagonal j, (j.choose ab.1 : ℝ≥0∞) * ENNReal.ofReal Mχ) *
          (volume (ball x₀ T) ^ ((2 : ℝ≥0∞).toReal⁻¹) * ENNReal.ofReal (max ε' 1) + Llow)) *
        ‖h‖ₑ ^ j := by
  set Ht := fderiv ℝ (fderiv ℝ vt) with hHtdef
  have hHt : Continuous Ht := Plancherel.continuous_hessian hvt
  set U : V → V × (V →L[ℝ] V →L[ℝ] W) := fun y => (y, Ht y) with hUdef
  have hU : Continuous U := continuous_id.prodMk hHt
  set d := R - r with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hjh : (j : ℝ) * ‖h‖ ≤ j * ρ := mul_le_mul_of_nonneg_left hh hj0.le
  have hT4 : 2 * ρ + j * ρ + 2 * ρ ≤ T := by nlinarith
  have hjd : (j : ℝ) * ‖h‖ ≤ d / 8 := by nlinarith
  have hjρ : 0 ≤ (j : ℝ) * ρ := by positivity
  have hRT : R < T := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  set K := ball x₀ (r + 3 * d / 8) with hK
  -- stencils
  have hst : ∀ x ∈ K, ∀ k : ℕ, k ≤ 2 * j → x + k • h ∈ closedBall x₀ (r + 5 * d / 8) := by
    intro x hx k hk
    rw [mem_closedBall, dist_eq_norm]
    rw [hK, mem_ball, dist_eq_norm] at hx
    have hkh : ‖k • h‖ ≤ 2 * j * ‖h‖ := by
      refine norm_nsmul_le.trans ?_
      have : (k : ℝ) ≤ 2 * j := by exact_mod_cast hk
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    calc ‖x + k • h - x₀‖ = ‖(x - x₀) + k • h‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖k • h‖ := norm_add_le _ _
      _ ≤ r + 5 * d / 8 := by linarith
  have hsmallT : closedBall x₀ (r + 5 * d / 8) ⊆ ball x₀ T :=
    closedBall_subset_ball (by rw [hd]; linarith)
  have hstT : ∀ x ∈ K, ∀ k : ℕ, k ≤ 2 * j → x + k • h ∈ ball x₀ T :=
    fun x hx k hk => hsmallT (hst x hx k hk)
  have hKT : ∀ x ∈ K, x ∈ ball x₀ T := fun x hx => by
    simpa using hstT x hx 0 (Nat.zero_le _)
  have hηK : ∀ y, η y ≠ 0 → y ∈ K := fun y hy =>
    closedBall_subset_ball (by rw [hd]; linarith) (hηs (subset_tsupport _ hy))
  -- the pointwise frozen inequality
  set A := L.comp (ContinuousLinearMap.inr ℝ V (V →L[ℝ] V →L[ℝ] W)) with hA
  set pw : V → ℝ := fun x => prodWeight U h x j with hpw
  set Bc := B * 2 ^ (j * j) with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  set P : V → ℝ := fun x => Bc * K.indicator pw x with hP
  have hpt0 : ∀ x, ‖A (η x • (fwdDiff h)^[j] Ht x)‖ ≤
      ε * ‖η x • (fwdDiff h)^[j] Ht x‖ + P x := fun x =>
    norm_frozen_pointwise hj hΦ hB L Ht h x hη01 hηK
      (fun y hy m hm => hzero _ (hstT y hy m (by omega))) (fun y hy => hDΦ y (hKT y hy))
  -- the cut-off difference `w` and the commutator `E1`
  set w : V → W := fun y => η y • (fwdDiff h)^[j] vt y with hw
  have hη2 : ContDiff ℝ 2 η := hηC.of_le (by simp)
  have hwC : ContDiff ℝ 2 w := hη2.smul (contDiff_fwdDiff_iter hvt h j)
  have hwc : HasCompactSupport w := hηc.smul_right
  have hHj : Continuous ((fwdDiff h)^[j] Ht) := continuous_fwdDiff_iter hHt h j
  set E1 : V → (V →L[ℝ] V →L[ℝ] W) := fun x =>
    fderiv ℝ (fderiv ℝ w) x - η x • (fwdDiff h)^[j] Ht x with hE1def
  have hE1m : AEStronglyMeasurable E1 volume :=
    ((Plancherel.continuous_hessian hwC).sub (hη2.continuous.smul hHj)).aestronglyMeasurable
  have hqm : ∀ i, AEStronglyMeasurable (fun x => expWeight U h x j i) volume := fun i =>
    (continuous_expWeight hU h j i).aestronglyMeasurable
  have hpwm : AEStronglyMeasurable pw volume := by
    have e : pw = fun x => ∑ k ∈ range (j - 1),
        tupleWeight (fun i => expWeight U h x j i) (k + 2) j +
        expWeight U h x j 0 * tupleWeight (fun i => expWeight U h x j i) j j := rfl
    rw [e]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      aestronglyMeasurable_tupleWeight (fun i x => expWeight U h x j i) hqm _ _).add
      ((hqm 0).mul (aestronglyMeasurable_tupleWeight (fun i x => expWeight U h x j i) hqm _ _))
  have hPm : AEStronglyMeasurable P volume :=
    (hpwm.indicator measurableSet_ball).const_mul Bc
  have hfro := eLpNorm_frozen_absorb A hCA hε hCAε hwC hwc hE1m hPm (fun x => by
    have e : fderiv ℝ (fderiv ℝ w) x - E1 x = η x • (fwdDiff h)^[j] Ht x := sub_sub_cancel _ _
    rw [e]; exact hpt0 x)
  have hfun : (fun x => fderiv ℝ (fderiv ℝ w) x - E1 x) = fun x => η x • (fwdDiff h)^[j] Ht x :=
    funext fun x => sub_sub_cancel _ _
  rw [hfun] at hfro
  have hSr : eLpNorm ((fwdDiff h)^[j] Ht) 2 (volume.restrict (ball x₀ r)) ≤
      eLpNorm (fun x => η x • (fwdDiff h)^[j] Ht x) 2 volume := by
    calc _ = eLpNorm (fun x => η x • (fwdDiff h)^[j] Ht x) 2 (volume.restrict (ball x₀ r)) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          rw [hη1 x (ball_subset_closedBall hx), one_smul]
      _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
  have hE1 : eLpNorm E1 2 volume ≤ (2 * ENNReal.ofReal c1 + ENNReal.ofReal c2) * Llow * ‖h‖ₑ ^ j :=
    eLpNorm_hessian_cutoff_sub_le hvt hj hη2 hc1 hc2 (t := r + 3 * d / 8) (t' := T)
      (hηs.trans (closedBall_subset_ball (by rw [hd]; linarith))) hd1 hd2 h (by rw [hd]; linarith)
      (fun n _ hn => hlow n hn)
  have hPb : eLpNorm P 2 volume ≤ ENNReal.ofReal Bc * eLpNorm pw 2 (volume.restrict K) := by
    have e : P = Bc • K.indicator pw := rfl
    rw [e]
    refine eLpNorm_const_smul_le.trans (le_of_eq ?_)
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
      Real.eNorm_of_nonneg hBc0]
  -- the Euclidean cut-off graph `g`
  set e := eucMap (V × (V →L[ℝ] V →L[ℝ] W)) with he
  set g : V → EuclideanSpace ℝ (Fin (Module.finrank ℝ (V × (V →L[ℝ] V →L[ℝ] W)))) :=
    fun y => e (χ y • (U y - θ₀)) with hg
  have hUθ : Continuous fun y => χ y • (U y - θ₀) := hχC.continuous.smul (hU.sub continuous_const)
  have hgC : Continuous g := e.continuous.comp hUθ
  have hgc : HasCompactSupport g :=
    (hχc.smul_right (f' := fun y => U y - θ₀)).comp_left (map_zero e)
  set β : ℝ := 2 * ((j : ℝ) + 1) * ε' with hβ
  have hq0 : ∀ x ∈ K, expWeight U h x j 0 ≤ β := by
    intro x hx
    simp only [expWeight, Function.iterate_zero, id]
    have hb : ∀ s ∈ range (j + 1), ‖U (x + s • h) - U x‖ ≤ 2 * ε' := by
      intro s hs
      have hs' : s ≤ 2 * j := by have := Finset.mem_range.1 hs; omega
      calc ‖U (x + s • h) - U x‖ ≤ ‖U (x + s • h) - θ₀‖ + ‖θ₀ - U x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε' + ε' := by
            rw [norm_sub_rev θ₀]
            exact add_le_add (hosc _ (hstT x hx s hs')) (hosc _ (hKT x hx))
        _ = 2 * ε' := by ring
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul, hβ]; push_cast; ring
  set lam := eucLam (V × (V →L[ℝ] V →L[ℝ] W)) with hlam
  have hqi : ∀ x ∈ K, ∀ i, 1 ≤ i → i ≤ j →
      expWeight U h x j i ≤ lam * ∑ s ∈ range (j + 1), ‖(fwdDiff h)^[i] g (x + s • h)‖ := by
    intro x hx i hi hij
    unfold expWeight
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs' : s ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    have e1 : (fwdDiff h)^[i] (fun y => U y - U x) (x + s • h) = (fwdDiff h)^[i] U (x + s • h) := by
      rw [fwdDiff_iter_sub_const U (U x) h hi]
    have e2 : (fwdDiff h)^[i] g (x + s • h) = e ((fwdDiff h)^[i] U (x + s • h)) := by
      show (fwdDiff h)^[i] (fun y => e (χ y • (U y - θ₀))) (x + s • h) = _
      rw [LocalSmooth.fwdDiff_iter_comp_linear e h _ i, ← fwdDiff_iter_sub_const U θ₀ h hi]
      congr 1
      refine fwdDiff_iter_congr h _ i fun m hm => ?_
      have hpt : x + s • h + m • h ∈ closedBall x₀ (r + 5 * d / 8) := by
        rw [add_assoc, ← add_nsmul]; exact hst x hx (s + m) (by omega)
      simp only [hχ1 _ hpt, one_smul]
    rw [e1, e2]
    calc ‖(fwdDiff h)^[i] U (x + s • h)‖
        = ‖eucInv _ (e ((fwdDiff h)^[i] U (x + s • h)))‖ := by rw [he, eucInv_eucMap]
      _ ≤ ‖eucInv (V × (V →L[ℝ] V →L[ℝ] W))‖ * ‖e ((fwdDiff h)^[i] U (x + s • h))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ lam * ‖e ((fwdDiff h)^[i] U (x + s • h))‖ := by
          gcongr; exact le_max_right _ _
  have hginf : eLpNorm g ⊤ volume ≤ ‖e‖ₑ * ENNReal.ofReal ε' := by
    rw [eLpNorm_exponent_top hgC.aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_bound (C := ‖e‖ * ε')
      (Filter.Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
    · calc ‖g y‖ ≤ ‖e‖ * ‖χ y • (U y - θ₀)‖ := e.le_opNorm _
        _ ≤ ‖e‖ * ε' := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 y).1]
          by_cases hy : y ∈ tsupport χ
          · have hyT : y ∈ ball x₀ T := closedBall_subset_ball (by rw [hd]; linarith) (hχs hy)
            calc χ y * ‖U y - θ₀‖ ≤ 1 * ε' :=
                  mul_le_mul (hχ01 y).2 (hosc y hyT) (norm_nonneg _) zero_le_one
              _ = ε' := one_mul _
          · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]; exact hε'
    · rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  set c := prodGain lam j with hc
  set Λ := ENNReal.ofReal β + c * eLpNorm g ⊤ volume with hΛdef
  have hΛ : Λ ≤ oscGain (V × (V →L[ℝ] V →L[ℝ] W)) j * ENNReal.ofReal ε' := by
    rw [hΛdef, oscGain, add_mul]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [hβ, ENNReal.ofReal_mul (by positivity)]
    · calc c * eLpNorm g ⊤ volume ≤ c * (‖e‖ₑ * ENNReal.ofReal ε') := by gcongr
        _ = _ := by rw [hc, hlam, he]; ring
  have hΛ1 : Λ ≤ 1 := hΛ.trans hsm
  have hpwb := eLpNorm_prodWeight_le hU hgC hgc hj h measurableSet_ball
    (by rw [hβ]; positivity) (one_le_eucLam _) hq0 hqi hΛ1
  have hGj : eLpNorm ((fwdDiff h)^[j] g) 2 volume ≤
      ‖e‖ₑ * eLpNorm ((fwdDiff h)^[j] (fun y => χ y • ((y, Ht y) - θ₀))) 2 volume := by
    have e3 : (fwdDiff h)^[j] g =
        fun y => e ((fwdDiff h)^[j] (fun y => χ y • (U y - θ₀)) y) :=
      funext fun y => LocalSmooth.fwdDiff_iter_comp_linear e h _ j y
    rw [e3]
    exact eLpNorm_clm_comp_le e (continuous_fwdDiff_iter hUθ h j).aestronglyMeasurable
  have hlowU := eLpNorm_graph_lowOrder hHt θ₀ hosc (h := h) (j := j) (Llow := Llow) hlow
  have hY := eLpNorm_fwdDiff_cutoff_le hHt θ₀ hj hχC
    (fun y => by rw [abs_of_nonneg (hχ01 y).1]; exact (hχ01 y).2) hχs
    (show r + 3 * (R - r) / 4 < R by linarith) h (t₃ := R) (t' := T)
    (by linarith) (by linarith) (M := fun _ => Mχ) (fun a ha y => hMχ a ha y) hlowU
  -- assemble
  set SR := eLpNorm ((fwdDiff h)^[j] Ht) 2 (volume.restrict (ball x₀ R)) with hSR
  set Sχ := ∑ ab ∈ antidiagonal j, (j.choose ab.1 : ℝ≥0∞) * ENNReal.ofReal Mχ with hSχ
  set L' := volume (ball x₀ T) ^ ((2 : ℝ≥0∞).toReal⁻¹) * ENNReal.ofReal (max ε' 1) + Llow
    with hL'
  set Q := 2 * (CA : ℝ≥0∞) * ENNReal.ofReal Bc * prodCount j * c * ‖e‖ₑ with hQ
  have hPn : eLpNorm P 2 volume ≤
      ENNReal.ofReal Bc * (prodCount j * Λ * (c * (‖e‖ₑ * (((j : ℝ≥0∞) + 1) * SR +
        Sχ * L' * ‖h‖ₑ ^ j)))) := by
    refine hPb.trans ?_
    gcongr
    rw [← hlam, ← hc, ← hΛdef] at hpwb
    refine hpwb.trans (mul_le_mul' (mul_le_mul' (le_of_eq rfl) le_rfl) (mul_le_mul' le_rfl ?_))
    exact hGj.trans (by gcongr)
  calc eLpNorm ((fwdDiff h)^[j] Ht) 2 (volume.restrict (ball x₀ r))
      ≤ (1 + 2 * CA * ENNReal.ofReal (ε + ‖A‖)) * eLpNorm E1 2 volume +
          2 * CA * eLpNorm P 2 volume := hSr.trans hfro
    _ ≤ (1 + 2 * CA * ENNReal.ofReal (ε + ‖A‖)) *
          ((2 * ENNReal.ofReal c1 + ENNReal.ofReal c2) * Llow * ‖h‖ₑ ^ j) +
        2 * CA * (ENNReal.ofReal Bc * (prodCount j * Λ * (c * (‖e‖ₑ * (((j : ℝ≥0∞) + 1) * SR +
          Sχ * L' * ‖h‖ₑ ^ j))))) := by gcongr
    _ = (1 + 2 * CA * ENNReal.ofReal (ε + ‖A‖)) *
          (2 * ENNReal.ofReal c1 + ENNReal.ofReal c2) * Llow * ‖h‖ₑ ^ j +
        Q * Λ * ((j : ℝ≥0∞) + 1) * SR + Q * Λ * (Sχ * L') * ‖h‖ₑ ^ j := by
        rw [hQ]; ring
    _ ≤ (1 + 2 * CA * ENNReal.ofReal (ε + ‖A‖)) *
          (2 * ENNReal.ofReal c1 + ENNReal.ofReal c2) * Llow * ‖h‖ₑ ^ j +
        Q * (oscGain (V × (V →L[ℝ] V →L[ℝ] W)) j * ENNReal.ofReal ε') * ((j : ℝ≥0∞) + 1) * SR +
        Q * 1 * (Sχ * L') * ‖h‖ₑ ^ j := by gcongr
    _ = _ := by
        have hsg : smallGain (V × (V →L[ℝ] V →L[ℝ] W)) CA B j = 2 * CA * ENNReal.ofReal Bc *
            prodCount j * c * ‖e‖ₑ * ((j : ℝ≥0∞) + 1) * oscGain (V × (V →L[ℝ] V →L[ℝ] W)) j := rfl
        rw [hQ, hsg]; ring

end ProjectiveFaces.Nested
