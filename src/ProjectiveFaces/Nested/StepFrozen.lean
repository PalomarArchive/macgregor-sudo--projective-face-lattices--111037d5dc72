module

public import ProjectiveFaces.Nested.StepProducts
public import ProjectiveFaces.Plancherel.Frozen

/-!
# Absorption with the frozen-coefficient estimate

If a constant coefficient `A` satisfies the frozen `L²` estimate `‖D²w‖₂ ≤ C_A ‖A D²w‖₂` for compactly
supported `C²` maps, `C_A ε ≤ 1/2`, and the Hessian of `w` differs from a main part `Q = D²w - E₁` on
which `‖A Q‖ ≤ ε ‖Q‖ + P` pointwise, then
`‖Q‖₂ ≤ (1 + 2 C_A (ε + ‖A‖)) ‖E₁‖₂ + 2 C_A ‖P‖₂` (`eLpNorm_frozen_absorb`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProjectiveFaces.Nested

/-- `X ≤ X/2 + Y` with `X` finite gives `X ≤ 2 Y`. -/
theorem ENNReal_absorb_half {X a Y : ℝ≥0∞} (hX : X ≠ ⊤) (ha : a ≤ 1 / 2)
    (h : X ≤ a * X + Y) : X ≤ 2 * Y := by
  have ha' : a * X ≤ X / 2 := by
    calc a * X ≤ 1 / 2 * X := by gcongr
      _ = X / 2 := by rw [one_div, mul_comm, div_eq_mul_inv]
  have h1 : X ≤ X / 2 + Y := h.trans (by gcongr)
  have h2 : X / 2 + X / 2 ≤ X / 2 + Y := by rwa [ENNReal.add_halves]
  have hX2 : X / 2 ≠ ⊤ := ENNReal.div_ne_top hX (by norm_num)
  have h3 : X / 2 ≤ Y := (ENNReal.add_le_add_iff_left hX2).1 h2
  calc X = 2 * (X / 2) := (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).symm
    _ ≤ 2 * Y := by gcongr

variable {V W G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1000000 in
/-- **Absorption with the frozen estimate.** -/
theorem eLpNorm_frozen_absorb (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G) {CA : NNReal}
    (hCA : ∀ w : V → W, ContDiff ℝ 2 w → HasCompactSupport w →
      eLpNorm (fun x => fderiv ℝ (fderiv ℝ w) x) 2 volume ≤
        CA * eLpNorm (fun x => A (fderiv ℝ (fderiv ℝ w) x)) 2 volume)
    {ε : ℝ} (hε : 0 ≤ ε) (hCAε : (CA : ℝ) * ε ≤ 1 / 2) {w : V → W} (hw : ContDiff ℝ 2 w)
    (hwc : HasCompactSupport w) {E1 : V → V →L[ℝ] V →L[ℝ] W}
    (hE1 : AEStronglyMeasurable E1 volume) {P : V → ℝ} (hP : AEStronglyMeasurable P volume)
    (hpt : ∀ x, ‖A (fderiv ℝ (fderiv ℝ w) x - E1 x)‖ ≤
      ε * ‖fderiv ℝ (fderiv ℝ w) x - E1 x‖ + P x) :
    eLpNorm (fun x => fderiv ℝ (fderiv ℝ w) x - E1 x) 2 volume ≤
      (1 + 2 * CA * ENNReal.ofReal (ε + ‖A‖)) * eLpNorm E1 2 volume +
        2 * CA * eLpNorm P 2 volume := by
  set X : V → V →L[ℝ] V →L[ℝ] W := fun x => fderiv ℝ (fderiv ℝ w) x with hXdef
  have hXc : Continuous X := Plancherel.continuous_hessian hw
  have hXm : AEStronglyMeasurable X volume := hXc.aestronglyMeasurable
  have hXfin : eLpNorm X 2 volume ≠ ⊤ :=
    (hXc.memLp_of_hasCompactSupport (Plancherel.hasCompactSupport_hessian hwc)).eLpNorm_ne_top
  -- pointwise bound on `A X`
  have hAX : ∀ x, ‖A (X x)‖ ≤ ε * ‖X x‖ + (ε + ‖A‖) * ‖E1 x‖ + P x := by
    intro x
    have e : A (X x) = A (X x - E1 x) + A (E1 x) := by rw [map_sub]; abel
    have h1 := hpt x
    have h2 : ‖X x - E1 x‖ ≤ ‖X x‖ + ‖E1 x‖ := norm_sub_le _ _
    have h3 : ‖A (E1 x)‖ ≤ ‖A‖ * ‖E1 x‖ := A.le_opNorm _
    rw [e]
    calc ‖A (X x - E1 x) + A (E1 x)‖ ≤ ‖A (X x - E1 x)‖ + ‖A (E1 x)‖ := norm_add_le _ _
      _ ≤ ε * (‖X x‖ + ‖E1 x‖) + P x + ‖A‖ * ‖E1 x‖ := by
          have := mul_le_mul_of_nonneg_left h2 hε
          linarith
      _ = _ := by ring
  have hL2 : eLpNorm (fun x => A (X x)) 2 volume ≤
      ENNReal.ofReal ε * eLpNorm X 2 volume + ENNReal.ofReal (ε + ‖A‖) * eLpNorm E1 2 volume +
        eLpNorm P 2 volume := by
    have hm1 : eLpNorm (fun x => A (X x)) 2 volume ≤
        eLpNorm ((ε • fun x => ‖X x‖) + ((ε + ‖A‖) • fun x => ‖E1 x‖) + P) 2 volume :=
      eLpNorm_mono_real (A.continuous.comp hXc).aestronglyMeasurable fun x => by
        simpa using hAX x
    refine hm1.trans ?_
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    refine (add_le_add (eLpNorm_add_le (p := 2) (by norm_num)) le_rfl).trans ?_
    have s1 := eLpNorm_const_smul_le (μ := volume) (p := 2) (c := ε) (f := fun x => ‖X x‖)
    have s2 := eLpNorm_const_smul_le (μ := volume) (p := 2) (c := ε + ‖A‖) (f := fun x => ‖E1 x‖)
    rw [eLpNorm_norm _ hXm, Real.eNorm_of_nonneg hε] at s1
    rw [eLpNorm_norm _ hE1, Real.eNorm_of_nonneg (by positivity)] at s2
    gcongr
  have hfro : eLpNorm X 2 volume ≤ CA * (ENNReal.ofReal ε * eLpNorm X 2 volume +
      ENNReal.ofReal (ε + ‖A‖) * eLpNorm E1 2 volume + eLpNorm P 2 volume) :=
    (hCA w hw hwc).trans (by gcongr)
  have ha : (CA : ℝ≥0∞) * ENNReal.ofReal ε ≤ 1 / 2 := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal ((CA : ℝ) * ε) ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hCAε
      _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hX : eLpNorm X 2 volume ≤
      2 * (CA * (ENNReal.ofReal (ε + ‖A‖) * eLpNorm E1 2 volume + eLpNorm P 2 volume)) := by
    refine ENNReal_absorb_half hXfin ha ?_
    calc eLpNorm X 2 volume ≤ CA * (ENNReal.ofReal ε * eLpNorm X 2 volume +
          ENNReal.ofReal (ε + ‖A‖) * eLpNorm E1 2 volume + eLpNorm P 2 volume) := hfro
      _ = _ := by ring
  calc eLpNorm (fun x => X x - E1 x) 2 volume ≤ eLpNorm X 2 volume + eLpNorm E1 2 volume :=
        eLpNorm_sub_le (f := X) (g := E1) (p := 2) (by norm_num)
    _ ≤ 2 * (CA * (ENNReal.ofReal (ε + ‖A‖) * eLpNorm E1 2 volume + eLpNorm P 2 volume)) +
          eLpNorm E1 2 volume := by gcongr
    _ = _ := by ring

end ProjectiveFaces.Nested
