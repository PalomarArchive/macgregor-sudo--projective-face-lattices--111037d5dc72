module

public import ProjectiveFaces.Graph.Chart
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Second-order Taylor expansion of a local graph

For a map `f` of class `C²` near `0` with `f 0 = 0` and `Df(0) = 0`,
`f s = ½ D²f(0)(s, s) + o(‖s‖²)` (`taylorTwo`, `graphTaylor`). The proof uses the symmetry of the
second derivative (H. A. Schwarz; Mathlib's `ContDiffAt.isSymmSndFDerivAt`) and the mean value
inequality for the remainder, whose derivative is `o(‖s‖)` (J. Dieudonné, *Foundations of modern
analysis*, (8.14.3)).
-/

@[expose] public section

namespace ProjectiveFaces.Jet

open ProjectiveFacesTargets ProjectiveFaces.Graph Filter Asymptotics
open scoped _root_.Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Second-order Taylor formula at a critical zero.** -/
theorem taylorTwo {f : E → F} (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 = 0)
    (hDf : fderiv ℝ f 0 = 0) :
    (fun s => f s - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 s s) =o[𝓝 0] fun s => ‖s‖ ^ 2 := by
  set B := fderiv ℝ (fderiv ℝ f) 0 with hBdef
  have hsym : ∀ v w, B v w = B w v :=
    (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq
  set g : E → F := fun s => f s - (1 / 2 : ℝ) • B s s with hg
  have hB : HasFDerivAt (fderiv ℝ f) B 0 := hasFDerivAt_fderiv_of_contDiffAt hf
  -- derivative of the quadratic part
  have hQ : ∀ t, HasFDerivAt (fun s => B s s) (2 • B t) t := by
    intro t
    have := (B.hasFDerivAt (x := t)).clm_apply (hasFDerivAt_id t)
    convert this using 1 <;> ext v <;> simp [two_smul, hsym t v]
  have hgd : ∀ᶠ t in 𝓝 (0 : E), HasFDerivAt g (fderiv ℝ f t - B t) t := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt hf] with t ht
    have := ht.hasFDerivAt.sub ((hQ t).const_smul (1 / 2 : ℝ))
    convert this using 1
    ext v
    simp only [sub_apply, smul_apply]
    rw [two_smul, smul_add, ← add_smul]
    norm_num
  -- the derivative of the remainder is `o(‖t‖)`
  have hsmall : (fun t => fderiv ℝ f t - B t) =o[𝓝 0] fun t => t := by
    have := hasFDerivAt_iff_isLittleO_nhds_zero.mp hB
    simpa [hDf] using this
  rw [isLittleO_iff]
  intro c hc
  have hev := hgd.and (hsmall.def hc)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
  have hsδ : ‖s‖ < δ := by simpa using hs
  have hsub : Metric.closedBall (0 : E) ‖s‖ ⊆ Metric.ball 0 δ :=
    Metric.closedBall_subset_ball hsδ
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g) (f' := fun t => fderiv ℝ f t - B t) (s := Metric.closedBall (0 : E) ‖s‖)
    (C := c * ‖s‖) (x := 0) (y := s)
    (fun t ht => ((hball t (hsub ht)).1).hasFDerivWithinAt)
    (fun t ht => by
      have h1 := (hball t (hsub ht)).2
      have h2 : ‖t‖ ≤ ‖s‖ := by simpa using ht
      calc ‖fderiv ℝ f t - B t‖ ≤ c * ‖t‖ := h1
        _ ≤ c * ‖s‖ := by gcongr)
    (convex_closedBall 0 ‖s‖) (Metric.mem_closedBall_self (norm_nonneg s))
    (by simp)
  have hg0 : g 0 = 0 := by simp [hg, hf0]
  rw [hg0, sub_zero, sub_zero] at hmv
  simp only [norm_pow, norm_norm]
  calc ‖g s‖ ≤ c * ‖s‖ * ‖s‖ := hmv
    _ = c * ‖s‖ ^ 2 := by ring

/-- **Taylor expansion of a local graph.** For a `C^j` (`j ≥ 2`) local graph `f` at a point,
`f s = ½ D²f(0)(s, s) + o(‖s‖²)`. -/
theorem graphTaylor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {j : WithTop ℕ∞}
    (hj : 2 ≤ j) {M : Set X} {p : X} {m b : ℕ} {f : U m → U b} (hf : GraphAt j M p m b f) :
    (fun s => f s - (1 / 2 : ℝ) • secondDeriv f s s) =o[𝓝 0] fun s => ‖s‖ ^ 2 := by
  obtain ⟨A, Ω, W, h : IsGraphAt j M p A Ω f W⟩ := hf
  exact taylorTwo ((IsGraphAt.contDiffAt h h.2.1).of_le hj) h.2.2.2.1 h.2.2.2.2.1

end ProjectiveFaces.Jet
