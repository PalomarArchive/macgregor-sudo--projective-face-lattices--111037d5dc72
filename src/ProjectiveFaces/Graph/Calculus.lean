module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Second derivatives of compositions at a critical point

Two elementary facts of the second-order chain rule, used to compare the second derivatives of two
local graphs of the same set:

* `secondDeriv_clm_comp`: for a continuous linear map `L`, `D²(L ∘ f)(x)(v, u) = L (D²f(x)(v, u))`;
* `secondDeriv_comp_of_crit`: if `Dg(ψ x) = 0`, then
  `D²(g ∘ ψ)(x)(v, u) = D²g(ψ x)(Dψ(x) v, Dψ(x) u)`.

Both are special cases of the classical formula for the second derivative of a composition
(J. Dieudonné, *Foundations of modern analysis*, (8.12.10)).
-/

@[expose] public section

namespace ProjectiveFaces.Graph

open Topology Filter

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A `C²` map has the second derivative as the derivative of its derivative. -/
theorem hasFDerivAt_fderiv_of_contDiffAt {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (m := 1) (by norm_num)
  exact (h1.differentiableAt one_ne_zero).hasFDerivAt

/-- A `C²` map is differentiable near the point. -/
theorem eventually_differentiableAt_of_contDiffAt {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [h.eventually (by simp)] with y hy
  exact hy.differentiableAt (by norm_num)

/-- Second derivative of a continuous linear map composed with a `C²` map. -/
theorem secondDeriv_clm_comp {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) (L : F →L[ℝ] G)
    (v u : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (f y))) x v u = L (fderiv ℝ (fderiv ℝ f) x v u) := by
  have hev : fderiv ℝ (fun y => L (f y)) =ᶠ[𝓝 x] fun y => L.comp (fderiv ℝ f y) := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt h] with y hy
    exact (L.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hB := hasFDerivAt_fderiv_of_contDiffAt h
  have hD : HasFDerivAt (fun y => L.comp (fderiv ℝ f y))
      ((ContinuousLinearMap.compL ℝ E F G L).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.compL ℝ E F G L).hasFDerivAt.comp x hB
  rw [hev.fderiv_eq, hD.fderiv]
  simp

/-- Second derivative of a composition `g ∘ ψ` at a point where `Dg(ψ x) = 0`. -/
theorem secondDeriv_comp_of_crit {g : F → G} {ψ : E → F} {x : E} (hg : ContDiffAt ℝ 2 g (ψ x))
    (hψ : ContDiffAt ℝ 2 ψ x) (hcrit : fderiv ℝ g (ψ x) = 0) (v u : E) :
    fderiv ℝ (fderiv ℝ (fun y => g (ψ y))) x v u =
      fderiv ℝ (fderiv ℝ g) (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x u) := by
  have hψc : ContinuousAt ψ x := hψ.continuousAt
  have hgev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (ψ y) :=
    hψc.eventually (eventually_differentiableAt_of_contDiffAt hg)
  have hev : fderiv ℝ (fun y => g (ψ y)) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ g (ψ y)).comp (fderiv ℝ ψ y) := by
    filter_upwards [hgev, eventually_differentiableAt_of_contDiffAt hψ] with y hy hy'
    exact (hy.hasFDerivAt.comp y hy'.hasFDerivAt).fderiv
  have hc : HasFDerivAt (fun y => fderiv ℝ g (ψ y))
      ((fderiv ℝ (fderiv ℝ g) (ψ x)).comp (fderiv ℝ ψ x)) x :=
    (hasFDerivAt_fderiv_of_contDiffAt hg).comp x
      ((hψ.differentiableAt (by norm_num)).hasFDerivAt)
  have hd : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x) x :=
    hasFDerivAt_fderiv_of_contDiffAt hψ
  have hD := hc.clm_comp hd
  rw [hev.fderiv_eq, hD.fderiv]
  simp [hcrit]

end ProjectiveFaces.Graph
