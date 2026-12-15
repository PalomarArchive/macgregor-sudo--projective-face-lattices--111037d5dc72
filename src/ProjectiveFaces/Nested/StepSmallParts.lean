module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import ProjectiveFaces.Nested.StepBounds
public import ProjectiveFaces.Nested.StepTools

/-!
# Parts of the frozen-coefficient step for small steps

* The constants of the step: Euclidean coordinates `e` on the graph space, the gain
  `oscGain E j = 2 (j + 1) + c ‖e‖` multiplying the oscillation, and `smallGain`, the constant in front of
  `ε'` in the coefficient of the step inequality.
* `norm_frozen_pointwise`: the pointwise frozen inequality
  `‖A (η δ_h^j H)‖ ≤ ε ‖η δ_h^j H‖ + B 2^(j²) 1_K P` on the support of a cutoff `η`, from the
  equation along the stencil and the closeness of the coefficient (`norm_leading_le`).
* `eLpNorm_graph_lowOrder`: `L²` bounds on the lower differences of the graph map `y ↦ (y, H y) - θ₀`
  from those of `H` and the oscillation bound.
-/

@[expose] public section

open MeasureTheory Metric Finset
open scoped ENNReal

namespace ProjectiveFaces.Nested

section Constants

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Euclidean coordinates on a finite-dimensional space. -/
noncomputable def eucMap : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (toEuclidean : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).toContinuousLinearMap

/-- The inverse of the Euclidean coordinates. -/
noncomputable def eucInv : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E :=
  (toEuclidean : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).symm.toContinuousLinearMap

theorem eucInv_eucMap (z : E) : eucInv E (eucMap E z) = z :=
  ContinuousLinearEquiv.symm_apply_apply _ z

/-- `max 1 ‖e⁻¹‖`. -/
noncomputable def eucLam : ℝ := max 1 ‖eucInv E‖

theorem one_le_eucLam : 1 ≤ eucLam E := le_max_left _ _

/-- The factor `2 (j + 1) + c ‖e‖` multiplying the oscillation `ε'`. -/
noncomputable def oscGain (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (j + 1)) + prodGain (eucLam E) j * ‖eucMap E‖ₑ

theorem oscGain_ne_top (j : ℕ) : oscGain E j ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (prodGain_ne_top _ _) eNorm_ne_top⟩

/-- The number of product terms, `∑_{k < j - 1} (j + 1)^(k + 2) + (j + 1)^j`. -/
noncomputable def prodCount (j : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ range (j - 1), ((j : ℝ≥0∞) + 1) ^ (k + 2) + ((j : ℝ≥0∞) + 1) ^ j

theorem prodCount_ne_top (j : ℕ) : prodCount j ≠ ⊤ := by
  unfold prodCount
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ => ?_, ?_⟩ <;>
    exact ENNReal.pow_ne_top (by simp)

/-- The constant in front of `ε'` in the coefficient of the step inequality. -/
noncomputable def smallGain (CA : NNReal) (B : ℝ) (j : ℕ) : ℝ≥0∞ :=
  2 * CA * ENNReal.ofReal (B * 2 ^ (j * j)) * prodCount j * prodGain (eucLam E) j *
    ‖eucMap E‖ₑ * ((j : ℝ≥0∞) + 1) * oscGain E j

theorem smallGain_ne_top (CA : NNReal) (B : ℝ) (j : ℕ) : smallGain E CA B j ≠ ⊤ := by
  unfold smallGain
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp))
    ENNReal.ofReal_ne_top) (prodCount_ne_top j)) (prodGain_ne_top _ _)) eNorm_ne_top)
    (by simp)) (oscGain_ne_top E j)

end Constants

section Pointwise

variable {V W₂ G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The pointwise frozen inequality** on the support of a cutoff. -/
theorem norm_frozen_pointwise {Φ : V × W₂ → G} {j : ℕ} (hj : 2 ≤ j) (hΦ : ContDiff ℝ (j + 1) Φ)
    {B : ℝ} (hB : ∀ k ≤ j + 1, ∀ z, ‖iteratedFDeriv ℝ k Φ z‖ ≤ B) (L : V × W₂ →L[ℝ] G) {ε : ℝ}
    (H : V → W₂) (h x : V) {η : V → ℝ} (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    {K : Set V} (hK : ∀ y, η y ≠ 0 → y ∈ K)
    (hzero : ∀ y ∈ K, ∀ m ≤ j, Φ (y + m • h, H (y + m • h)) = 0)
    (hL : ∀ y ∈ K, ‖fderiv ℝ Φ (y, H y) - L‖ ≤ ε) :
    ‖(L.comp (ContinuousLinearMap.inr ℝ V W₂)) (η x • (fwdDiff h)^[j] H x)‖ ≤
      ε * ‖η x • (fwdDiff h)^[j] H x‖ +
        B * 2 ^ (j * j) * K.indicator (fun y => prodWeight (fun y => (y, H y)) h y j) x := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hind : 0 ≤ K.indicator (fun y => prodWeight (fun y => (y, H y)) h y j) x :=
    Set.indicator_nonneg (fun y _ => prodWeight_nonneg _ _ _ _) x
  by_cases hx : η x = 0
  · simp only [hx, zero_smul, map_zero, norm_zero, mul_zero, zero_add]
    positivity
  · have hxK := hK x hx
    rw [Set.indicator_of_mem hxK]
    have hlead := norm_leading_le hj hΦ hB L H h x (hzero x hxK) (hL x hxK)
    have hpw := prodWeight_nonneg (fun y => (y, H y)) h x j
    obtain ⟨h0, h1⟩ := hη01 x
    rw [map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply]
    calc η x * ‖L (0, (fwdDiff h)^[j] H x)‖
        ≤ η x * (ε * ‖(fwdDiff h)^[j] H x‖ +
            B * 2 ^ (j * j) * prodWeight (fun y => (y, H y)) h x j) := by gcongr
      _ = ε * (η x * ‖(fwdDiff h)^[j] H x‖) +
            η x * (B * 2 ^ (j * j) * prodWeight (fun y => (y, H y)) h x j) := by ring
      _ ≤ ε * (η x * ‖(fwdDiff h)^[j] H x‖) +
            1 * (B * 2 ^ (j * j) * prodWeight (fun y => (y, H y)) h x j) := by gcongr
      _ = _ := by ring

end Pointwise

section Graph

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `‖e ∘ f‖₂ ≤ ‖e‖ ‖f‖₂` for a continuous linear map `e`. -/
theorem eLpNorm_clm_comp_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E →L[ℝ] F) {f : V → E} {μ : Measure V}
    (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞} :
    eLpNorm (fun x => e (f x)) p μ ≤ ‖e‖ₑ * eLpNorm f p μ := by
  have hm : AEStronglyMeasurable (fun x => e (f x)) μ := e.continuous.comp_aestronglyMeasurable hf
  have s1 : eLpNorm (fun x => e (f x)) p μ ≤ eLpNorm (‖e‖ • fun x => ‖f x‖) p μ :=
    eLpNorm_mono_real hm fun x => by simpa using e.le_opNorm (f x)
  have s2 := eLpNorm_const_smul_le (μ := μ) (p := p) (c := ‖e‖) (f := fun x => ‖f x‖)
  rw [eLpNorm_norm _ hf, Real.eNorm_of_nonneg (norm_nonneg _), ofReal_norm] at s2
  exact s1.trans s2

/-- **Lower differences of the graph map.** -/
theorem eLpNorm_graph_lowOrder {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    {H : V → W₂} (hH : Continuous H) (θ₀ : V × W₂) {x₀ : V} {T ε' : ℝ}
    (hosc : ∀ y ∈ ball x₀ T, ‖(y, H y) - θ₀‖ ≤ ε') {h : V} {j : ℕ} {Llow : ℝ≥0∞}
    (hlow : ∀ i < j, eLpNorm ((fwdDiff h)^[i] H) 2 (volume.restrict (ball x₀ T)) ≤
      Llow * ‖h‖ₑ ^ i) :
    ∀ b < j, eLpNorm ((fwdDiff h)^[b] (fun y => (y, H y) - θ₀)) 2 (volume.restrict (ball x₀ T)) ≤
      (volume (ball x₀ T) ^ ((2 : ℝ≥0∞).toReal⁻¹) * ENNReal.ofReal (max ε' 1) + Llow) *
        ‖h‖ₑ ^ b := by
  intro b hb
  set VT := volume (ball x₀ T) ^ ((2 : ℝ≥0∞).toReal⁻¹)
  have hUc : Continuous fun y => (y, H y) - θ₀ := (continuous_id.prodMk hH).sub continuous_const
  have hmax : ENNReal.ofReal ε' ≤ ENNReal.ofReal (max ε' 1) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hmax1 : 1 ≤ ENNReal.ofReal (max ε' 1) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · simp only [Function.iterate_zero, pow_zero, mul_one]
    have := eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict (ball x₀ T)) (C := ε')
      hUc.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_ball fun y hy => hosc y hy)
    rw [Measure.restrict_apply_univ] at this
    refine this.trans ?_
    calc VT * ENNReal.ofReal ε' ≤ VT * ENNReal.ofReal (max ε' 1) := by gcongr
      _ ≤ _ := le_self_add
  · have hHb := continuous_fwdDiff_iter hH h b
    have hpt : ∀ y, ‖(fwdDiff h)^[b] (fun y => (y, H y) - θ₀) y‖ ≤
        ((fun _ : V => ‖h‖ ^ b) + fun y => ‖(fwdDiff h)^[b] H y‖) y := fun y =>
      norm_fwdDiff_iter_graph_sub_le H θ₀ h hb1 y
    refine (eLpNorm_mono_real (continuous_fwdDiff_iter hUc h b).aestronglyMeasurable hpt).trans ?_
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_norm _ hHb.aestronglyMeasurable]
    have hc := eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict (ball x₀ T)) (C := ‖h‖ ^ b)
      (f := fun _ : V => ‖h‖ ^ b) aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    rw [Measure.restrict_apply_univ, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hc
    calc eLpNorm (fun _ : V => ‖h‖ ^ b) 2 (volume.restrict (ball x₀ T)) +
          eLpNorm ((fwdDiff h)^[b] H) 2 (volume.restrict (ball x₀ T))
        ≤ VT * ‖h‖ₑ ^ b + Llow * ‖h‖ₑ ^ b := add_le_add hc (hlow b hb)
      _ ≤ VT * ENNReal.ofReal (max ε' 1) * ‖h‖ₑ ^ b + Llow * ‖h‖ₑ ^ b := by
          gcongr
          calc VT = VT * 1 := (mul_one _).symm
            _ ≤ _ := by gcongr
      _ = _ := by ring

end Graph

end ProjectiveFaces.Nested
