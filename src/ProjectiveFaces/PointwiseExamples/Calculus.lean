module

public import ProjectiveFaces.PointwiseExamples.Tools
public import Mathlib.Tactic.Abel

/-!
# Second derivatives from Taylor expansions

* `hasFDerivAt_zero_of_isBigO`: `f(0) = 0` and `f(s) = O(|s|²)` give `Df(0) = 0`.
* `secondDeriv_of_isLittleO`: for `f` of class `C²` at `0` with `f(0) = 0`, `Df(0) = 0` and
  `f(s) = q(s, s) + o(|s|²)` for a symmetric bilinear `q`, `D²f(0) = 2q` (uniqueness of the
  second-order Taylor polynomial; the symmetry of second derivatives is Schwarz's theorem).
* `secondDeriv_clm`: the second derivative commutes with a continuous linear map.
-/

@[expose] public section

noncomputable section

open ProjectiveFacesTargets Asymptotics Filter
open scoped Topology

namespace ProjectiveFaces.PointwiseExamples

variable {m b c : ℕ}

theorem isLittleO_of_cube {F : U m → U c} {C : ℝ}
    (h : ∀ᶠ s in 𝓝 0, ‖F s‖ ≤ C * ‖s‖ ^ 3) : F =o[𝓝 0] fun s => ‖s‖ ^ 2 := by
  have h1 : F =O[𝓝 0] fun s : U m => ‖s‖ ^ 3 :=
    IsBigO.of_bound C (h.mono fun s hs => by simpa using hs)
  exact h1.trans_isLittleO (isLittleO_norm_pow_norm_pow (by norm_num))

theorem hasFDerivAt_zero_of_isBigO {f : U m → U c} (hf0 : f 0 = 0)
    (h : f =O[𝓝 0] fun s => ‖s‖ ^ 2) : HasFDerivAt f (0 : U m →L[ℝ] U c) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h2 : (fun s : U m => ‖s‖ ^ 2) =o[𝓝 0] fun s => ‖s‖ ^ 1 :=
    isLittleO_norm_pow_norm_pow (by norm_num)
  have h3 := h.trans_isLittleO h2
  simp only [pow_one] at h3
  simpa [hf0] using (isLittleO_norm_right.mp h3)

/-- A quadratic form `C(s, s)` that is `o(|s|²)` at `0` vanishes. -/
theorem quad_zero (C : U m →ₗ[ℝ] U m →ₗ[ℝ] U c)
    (h : (fun s => C s s) =o[𝓝 0] fun s => ‖s‖ ^ 2) (v : U m) : C v v = 0 := by
  by_contra hne
  have hpos : 0 < ‖C v v‖ := norm_pos_iff.mpr hne
  set ε := ‖C v v‖ / (2 * (‖v‖ ^ 2 + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v
  have h2 := (h.comp_tendsto ht).def hε
  have h3 : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖((fun s => C s s) ∘ fun t : ℝ => t • v) t‖ ≤
        ε * ‖((fun s : U m => ‖s‖ ^ 2) ∘ fun t : ℝ => t • v) t‖ ∧ t ≠ 0 :=
    (h2.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, h4, ht0⟩ := h3.exists
  simp only [Function.comp_apply, map_smul, LinearMap.smul_apply, norm_smul, norm_pow,
    Real.norm_eq_abs, abs_mul, abs_abs, abs_norm] at h4
  have ht2 : 0 < |t| ^ 2 := by positivity
  have h5 : ‖C v v‖ ≤ ε * ‖v‖ ^ 2 := by
    have : |t| ^ 2 * ‖C v v‖ ≤ |t| ^ 2 * (ε * ‖v‖ ^ 2) := by
      calc |t| ^ 2 * ‖C v v‖ = |t| * (|t| * ‖C v v‖) := by ring
        _ ≤ ε * (|t| * ‖v‖) ^ 2 := h4
        _ = |t| ^ 2 * (ε * ‖v‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left this ht2
  have h6 : ε * ‖v‖ ^ 2 < ‖C v v‖ := by
    rw [hεdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖v‖]
  linarith

/-- **Uniqueness of the second-order Taylor polynomial.** If `f` is `C²` at `0`, `f(0) = 0`,
`Df(0) = 0` and `f(s) = q(s, s) + o(|s|²)` for a symmetric bilinear map `q`, then
`D²f(0) = 2q`. -/
theorem secondDeriv_of_isLittleO {f : U m → U c} (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 = 0)
    (hDf : fderiv ℝ f 0 = 0) (q : U m →ₗ[ℝ] U m →ₗ[ℝ] U c) (hq : ∀ u v, q u v = q v u)
    (h : (fun s => f s - q s s) =o[𝓝 0] fun s => ‖s‖ ^ 2) (u v : U m) :
    secondDeriv f u v = (2 : ℝ) • q u v := by
  set D := secondDeriv f with hD
  have hT := ProjectiveFaces.Jet.taylorTwo hf hf0 hDf
  let C : U m →ₗ[ℝ] U m →ₗ[ℝ] U c :=
    (1 / 2 : ℝ) • ContinuousLinearMap.toLinearMap₁₂ D - q
  have hCapp : ∀ s t, C s t = (1 / 2 : ℝ) • D s t - q s t := fun s t => by
    simp [C, ContinuousLinearMap.toLinearMap₁₂_apply]
  have hC : (fun s => C s s) =o[𝓝 0] fun s => ‖s‖ ^ 2 := by
    have := h.sub hT
    refine this.congr_left fun s => ?_
    rw [hCapp, sub_sub_sub_cancel_left]
    rfl
  have hdiag : ∀ w, D w w = (2 : ℝ) • q w w := by
    intro w
    have := quad_zero C hC w
    rw [hCapp, sub_eq_zero] at this
    rw [← this, smul_smul]; norm_num
  have hsymm : D u v = D v u := by
    have := (hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq u v
    exact this
  have h1 := hdiag (u + v)
  simp only [map_add, add_apply, LinearMap.add_apply, hdiag u, hdiag v,
    hsymm, hq v u, smul_add] at h1
  funext i
  have := congrFun h1 i
  have hs := congrFun hsymm i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this hs ⊢
  linarith

/-- The second derivative commutes with a continuous linear map. -/
theorem secondDeriv_clm {f : U m → U b} (hf : ContDiffAt ℝ 2 f 0) (π : U b →L[ℝ] U c)
    (u v : U m) : secondDeriv (fun s => π (f s)) u v = π (secondDeriv f u v) := by
  have hev : ∀ᶠ y in 𝓝 (0 : U m), DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun s => π (f s)) =ᶠ[𝓝 0]
      fun y => ContinuousLinearMap.compL ℝ (U m) (U b) (U c) π (fderiv ℝ f y) :=
    hev.mono fun y hy => by
      exact π.fderiv_comp_left (f := f) hy
  have hd : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold secondDeriv
  rw [h1.fderiv_eq]
  have := (ContinuousLinearMap.compL ℝ (U m) (U b) (U c) π).fderiv_comp_left hd
  rw [show (fun y => ContinuousLinearMap.compL ℝ (U m) (U b) (U c) π (fderiv ℝ f y)) =
    ⇑(ContinuousLinearMap.compL ℝ (U m) (U b) (U c) π) ∘ fderiv ℝ f from rfl, this]
  simp

end ProjectiveFaces.PointwiseExamples
