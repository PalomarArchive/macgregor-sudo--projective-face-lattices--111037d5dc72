module

public import ProjectiveFaces.Division.Syzygy
public import ProjectiveFaces.Jet.Taylor
public import ProjectiveFaces.FiniteTests.Tests
public import ProjectiveFaces.FiniteTests.Minor
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Projection along a tangent space and the shear

Setting of the proof of the paper's Lemma 6.5 (two centres of projection). A real vector space
`V = ℝ × S × N` carries linear coordinates `(w, s, H)`, where `S` is identified with `D²` by a
linear isomorphism `γ` and `N` with `Herm₂(D)` by `h`, for a real composition algebra `D`.
Near the centre `p = (1, 0, 0)` a set is the graph of `s ↦ (1, s, f s)` with `f` of class `C²`,
`f 0 = 0`, `Df(0) = 0` and `D²f(0)(s, t) = 2 J(s, t)` (transported by `γ` and `h`).

* `piQ f a` is the projection `π_a(w, s, H) = H - w f(a) - Df(a)(s - w a)` of `V` onto `N`;
  its kernel is the lifted tangent space at the graph point over `a` (`piQ_eq_zero_iff`), so it
  implements the quotient map by that space.
* `shear τ` is the linear change of coordinates `(w, s, H) ↦ (w, s - τ H, H)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Quadric

open CompositionAlgebra ProjectiveFaces.SpinBasic Filter Asymptotics Set
open scoped _root_.Topology

variable {S N : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The projection `π_a(w, s, H) = H - w f(a) - Df(a)(s - w a)` along the lifted tangent space at
the graph point `(1, a, f a)`. -/
def piQ (f : S → N) (a : S) (v : ℝ × S × N) : N :=
  v.2.2 - v.1 • f a - fderiv ℝ f a (v.2.1 - v.1 • a)

theorem piQ_apply (f : S → N) (a : S) (w : ℝ) (s : S) (H : N) :
    piQ f a (w, s, H) = H - w • f a - fderiv ℝ f a (s - w • a) := rfl

/-- At a critical zero the projection at the centre is the last coordinate. -/
theorem piQ_zero {f : S → N} (hf0 : f 0 = 0) (hDf : fderiv ℝ f 0 = 0) (v : ℝ × S × N) :
    piQ f 0 v = v.2.2 := by
  simp [piQ, hf0, hDf]

/-- The kernel of `π_a` is the lifted tangent space `ℝ (1, a, f a) ⊕ {(0, σ, Df(a) σ)}`. -/
theorem piQ_eq_zero_iff (f : S → N) (a : S) (v : ℝ × S × N) :
    piQ f a v = 0 ↔ ∃ (w : ℝ) (σ : S), v = w • ((1 : ℝ), a, f a) + (0, σ, fderiv ℝ f a σ) := by
  obtain ⟨w, s, H⟩ := v
  constructor
  · intro hv
    refine ⟨w, s - w • a, ?_⟩
    simp only [piQ_apply, sub_eq_iff_eq_add] at hv
    ext <;> simp [hv]
    abel
  · rintro ⟨w', σ, hv⟩
    simp only [Prod.ext_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, add_zero] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    simp [piQ_apply]

/-- `π_a` restricted to the vertical vectors `(0, 0, H)` is the identity. -/
theorem piQ_vertical (f : S → N) (a : S) (H : N) : piQ f a (0, 0, H) = H := by
  simp [piQ_apply]

/-- The shear `(w, s, H) ↦ (w, s - τ H, H)` as a continuous linear map. -/
def shearMap (τ : N →L[ℝ] S) : (ℝ × S × N) →L[ℝ] (ℝ × S × N) :=
  ContinuousLinearMap.id ℝ _ -
    (ContinuousLinearMap.inr ℝ ℝ (S × N)).comp
      ((ContinuousLinearMap.inl ℝ S N).comp
        (τ.comp ((ContinuousLinearMap.snd ℝ S N).comp (ContinuousLinearMap.snd ℝ ℝ (S × N)))))

/-- The linear change of coordinates `(w, s, H) ↦ (w, s - τ H, H)`, with inverse
`(w, s, H) ↦ (w, s + τ H, H)`. -/
def shear (τ : N →L[ℝ] S) : (ℝ × S × N) ≃L[ℝ] (ℝ × S × N) :=
  ContinuousLinearEquiv.equivOfInverse (shearMap τ) (shearMap (-τ))
    (fun v => by obtain ⟨w, s, H⟩ := v; simp [shearMap])
    (fun v => by obtain ⟨w, s, H⟩ := v; simp [shearMap])

@[simp] theorem shear_apply (τ : N →L[ℝ] S) (v : ℝ × S × N) :
    shear τ v = (v.1, v.2.1 - τ v.2.2, v.2.2) := by
  obtain ⟨w, s, H⟩ := v
  simp [shear, shearMap]

/-- The shear fixes the centre `(1, 0, 0)`. -/
theorem shear_centre (τ : N →L[ℝ] S) : shear τ ((1 : ℝ), (0 : S), (0 : N)) = (1, 0, 0) := by
  simp

/-- A symmetric bilinear form whose diagonal vanishes is zero (polarization). -/
theorem form_eq_zero_of_diag {Q : N →L[ℝ] N →L[ℝ] ℝ} (hs : ∀ x y, Q x y = Q y x)
    (h : ∀ x, Q x x = 0) : Q = 0 := by
  ext x y
  have h1 := h (x + y)
  simp only [map_add, add_apply, h x, h y, zero_add, add_zero] at h1
  have h2 := hs x y
  change Q x y = 0
  linarith

end ProjectiveFaces.Quadric
