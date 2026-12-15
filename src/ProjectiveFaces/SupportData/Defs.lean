module

public import ProjectiveFaces.SupportBase.Change
public import ProjectiveFaces.Graph.Ambient
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Supports at a point of a smooth extreme set: definitions and first facts

Let `M` be, near `q`, a local graph `s ↦ q + A⁻¹ (s, f s)`.

* `Crit M q e`: the affine function `e` vanishes at `q` and its linear part vanishes on the tangent
  space `A⁻¹(ℝ^m × 0)` of every `C¹` local graph of `M` at `q`. These are the affine functions in the
  annihilator `𝓕_q` of the lifted tangent space.
* `normalDual A e`: the linear part of `e` on the normal coordinates, `k ↦ e(A⁻¹(0, k))`; for `e`
  critical at `q`, `pencilMat f (normalDual A e)` is the Hessian of `e` restricted to `M` at `q`.
* `PosHessAt M q e`: that Hessian is positive definite in every `C²` local graph at `q`.

Proved here: `renormalize` (a nonzero affine function nonnegative on a full-dimensional `K` is
positive at interior points, and rescaling gives a normalized support with the same zeros),
`crit_of_min` and `crit_of_support` (every normalized support is critical along `M` at each of its
zeros on `M`: the restriction to `M` has a minimum there).
-/

@[expose] public section

namespace ProjectiveFaces.SupportData

open Set Filter ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.Graph
open scoped _root_.Topology

variable {N : ℕ}

/-- The linear part of `e` as a continuous linear functional. -/
noncomputable def linCLM (e : ℝ × U N) : U N →L[ℝ] ℝ := (linForm e).toContinuousLinearMap

@[simp] theorem linCLM_apply (e : ℝ × U N) (v : U N) : linCLM e v = linEval e v := rfl

theorem hasFDerivAt_affEval (e : ℝ × U N) (x : U N) :
    HasFDerivAt (fun y => affEval e y) (linCLM e) x := by
  have : (fun y => affEval e y) = fun y => e.1 + linCLM e y := funext fun y => rfl
  rw [this]; exact (linCLM e).hasFDerivAt.const_add e.1

/-- The linear part of `e` on the normal coordinates of the chart `A`. -/
noncomputable def normalDual {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (e : ℝ × U N) :
    Module.Dual ℝ (U b) :=
  (linForm e) ∘ₗ (((A.symm : U m × U b →L[ℝ] U N) : U m × U b →ₗ[ℝ] U N) ∘ₗ
    LinearMap.inr ℝ (U m) (U b))

@[simp] theorem normalDual_apply {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (e : ℝ × U N) (k : U b) :
    normalDual A e k = linEval e (A.symm (0, k)) := by
  simp [normalDual]

/-- `e` is critical along `M` at `q`: it vanishes at `q`, and its linear part vanishes on the tangent
space of every `C¹` local graph of `M` at `q` (the annihilator `𝓕_q` of the lifted tangent). -/
def Crit (M : Set (U N)) (q : U N) (e : ℝ × U N) : Prop :=
  affEval e q = 0 ∧ ∀ (m b : ℕ) (A : U N ≃L[ℝ] U m × U b) (Ω : Set (U m)) (f : U m → U b)
    (W : Set (U N)), IsGraphAt 1 M q A Ω f W → ∀ u, linEval e (A.symm (u, 0)) = 0

/-- The Hessian of `e` restricted to `M` at `p` is positive definite in every `C²` local graph. -/
def PosHessAt (M : Set (U N)) (p : U N) (e : ℝ × U N) : Prop :=
  ∀ (m b : ℕ) (A : U N ≃L[ℝ] U m × U b) (Ω : Set (U m)) (f : U m → U b) (W : Set (U N)),
    IsGraphAt 2 M p A Ω f W → (pencilMat f (normalDual A e)).PosDef

/-- The affine function `e` evaluated along a graph at a zero `p` of `e`. -/
theorem affEval_graphParam {m b : ℕ} {p : U N} (A : U N ≃L[ℝ] U m × U b) (f : U m → U b)
    {e : ℝ × U N} (hp : affEval e p = 0) (s : U m) :
    affEval e (graphParam p A f s) = linEval e (A.symm (s, 0)) + normalDual A e (f s) := by
  have : A.symm (s, f s) = A.symm (s, 0) + A.symm (0, f s) := by
    rw [← map_add]; simp
  simp only [graphParam, affEval_add_vec, hp, zero_add, this, linEval_add, normalDual_apply]

/-- If `e` vanishes at `p` and is nonnegative along a local graph near `p`, its linear part
vanishes on the tangent space. -/
theorem crit_of_min {j : WithTop ℕ∞} (hj : 1 ≤ j) {M : Set (U N)} {p : U N} {m b : ℕ}
    {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)}
    (hg : IsGraphAt j M p A Ω f W) {e : ℝ × U N} (hp : affEval e p = 0)
    (hmin : ∀ᶠ s in 𝓝 (0 : U m), 0 ≤ affEval e (graphParam p A f s)) (u : U m) :
    linEval e (A.symm (u, 0)) = 0 := by
  have hD := (hasFDerivAt_affEval e (graphParam p A f 0)).comp 0 (hasFDerivAt_graphParam hj hg)
  have h0 : affEval e (graphParam p A f 0) = 0 := by
    simp only [graphParam, hg.2.2.2.1]
    rw [show ((0 : U m), (0 : U b)) = 0 from rfl, map_zero, add_zero, hp]
  have hloc : IsLocalMin (fun s => affEval e (graphParam p A f s)) 0 := by
    filter_upwards [hmin] with s hs; rw [h0]; exact hs
  have := congrArg (fun L : U m →L[ℝ] ℝ => L u) (IsLocalMin.hasFDerivAt_eq_zero hloc hD)
  simpa using this

/-- **Every support is critical at its zeros.** A function nonnegative on `M` vanishing at `q ∈ M`
lies in `𝓕_q`. -/
theorem crit_of_support {M : Set (U N)} {q : U N} {e : ℝ × U N} (hnn : ∀ x ∈ M, 0 ≤ affEval e x)
    (hq : affEval e q = 0) : Crit M q e := by
  refine ⟨hq, fun m b A Ω f W hg u => crit_of_min le_rfl hg hq ?_ u⟩
  filter_upwards [hg.1.mem_nhds hg.2.1] with s hs
  exact hnn _ (IsGraphAt.param_mem hg hs).1

theorem crit_add {M : Set (U N)} {q : U N} {e e' : ℝ × U N} (h : Crit M q e) (h' : Crit M q e') :
    Crit M q (e + e') := by
  refine ⟨by rw [affEval_add_left, h.1, h'.1, add_zero], fun m b A Ω f W hg u => ?_⟩
  have h1 := h.2 m b A Ω f W hg u
  have h2 := h'.2 m b A Ω f W hg u
  simp only [linEval, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h1 h2 ⊢
  rw [h1, h2, add_zero]

theorem crit_smul {M : Set (U N)} {q : U N} {e : ℝ × U N} (h : Crit M q e) (t : ℝ) :
    Crit M q (t • e) := by
  refine ⟨by rw [affEval_smul_left, h.1, mul_zero], fun m b A Ω f W hg u => ?_⟩
  have h1 := h.2 m b A Ω f W hg u
  simp only [linEval, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    at h1 ⊢
  rw [h1, mul_zero]

/-- An affine function vanishing on a set with full affine hull is zero. -/
theorem eq_zero_of_full {K : Set (U N)} (hfull : affineSpan ℝ K = ⊤) {e : ℝ × U N}
    (h : ∀ x ∈ K, affEval e x = 0) : e = 0 := by
  let φ : U N →ᵃ[ℝ] ℝ := (linForm e).toAffineMap + AffineMap.const ℝ (U N) e.1
  have hφ : ∀ x, φ x = affEval e x := fun x => by
    simp [φ, affEval_eq, add_comm]
  have := AffineMap.ext_on (f := φ) (g := AffineMap.const ℝ (U N) (0 : ℝ)) hfull
    (fun x hx => by simp [hφ, h x hx])
  exact affEval_ext fun x => by
    have hx := congrArg (fun g : U N →ᵃ[ℝ] ℝ => g x) this
    simp only [hφ, AffineMap.const_apply] at hx
    rw [hx]; simp [affEval]

/-- **Change of normalization.** Let `K` have full affine hull, and let `e ≠ 0` be affine,
nonnegative on `K` and vanishing somewhere on `K`. Then `e` is positive at every interior point
`c`, and `e / e(c)` is a normalized support at `c` with the same zero set. -/
theorem renormalize {K : Set (U N)} (hfull : affineSpan ℝ K = ⊤) {e : ℝ × U N} (he : e ≠ 0)
    (hnn : ∀ x ∈ K, 0 ≤ affEval e x) (hz : ∃ x ∈ K, affEval e x = 0) {c : U N}
    (hc : c ∈ interior K) :
    0 < affEval e c ∧ IsSupport K c (renormAt c e) ∧
      ∀ x, affEval (renormAt c e) x = 0 ↔ affEval e x = 0 := by
  have hne : ∃ x ∈ K, affEval e x ≠ 0 := by
    by_contra hcon; simp only [not_exists, not_and, not_not] at hcon; exact he (eq_zero_of_full hfull hcon)
  have hpos := pos_of_interior hnn hc hne
  obtain ⟨x, hxK, hx⟩ := hz
  refine ⟨hpos, ⟨fun y hy => ?_, ?_, x, hxK, ?_⟩, fun y => ?_⟩
  · rw [affEval_renormAt]; exact mul_nonneg (inv_nonneg.2 hpos.le) (hnn y hy)
  · rw [affEval_renormAt]; exact inv_mul_cancel₀ hpos.ne'
  · rw [affEval_renormAt, hx, mul_zero]
  · rw [affEval_renormAt]; simp [hpos.ne']

end ProjectiveFaces.SupportData
