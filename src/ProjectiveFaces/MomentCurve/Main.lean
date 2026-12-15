module

public import ProjectiveFaces.MomentCurve.Band
public import ProjectiveFaces.DiscProduct.Main

/-!
# The trigonometric moment curve: the compactness hypothesis cannot be dropped

The body is the convex hull of `t ↦ (cos t, sin t, cos 2t, sin 2t)` in `ℝ⁴`, with centre `0`.
Its extreme points form an embedded smooth closed curve, every pair of distinct extreme points
shares a normalized support functional (so the nearby-pairs hypothesis holds with the whole
square). The normalized supports with two distinct extreme zeros form an embedded smooth surface.
It is noncompact. As `b → a` the support through `γ(a), γ(b)` tends to a functional whose only zero
on the curve is at `γ(a)`. The limit therefore lies outside the family. This is the trigonometric analogue of
the cyclic polytopes and neighbourly bodies of Carathéodory and Gale; the closed form of the
supporting polynomial is `(1 - cos(t - a))(1 - cos(t - b))/(1 + cos(a - b)/2)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.MomentCurve

open ProjectiveFacesTargets ProjectiveFaces.SupportBase Set Filter Topology
open scoped ContDiff

/-- **Example 8.6 (the trigonometric moment curve).** -/
theorem momentCurve :
    IsCompact curveHull ∧ Convex ℝ curveHull ∧ affineSpan ℝ curveHull = ⊤ ∧
    (0 : U 4) ∈ interior curveHull ∧ adim curveHull = 4 ∧
    curveHull.extremePoints ℝ = range gam ∧
    IsCompact (range gam) ∧ IsConnected (range gam) ∧ Embedded ∞ (range gam) 1 ∧
    supportFamily curveHull 0 = {e | ∃ a b : ℝ, gam a ≠ gam b ∧ e = Phi a b} ∧
    (∀ a b t : ℝ, affEval (Phi a b) (gam t) =
      (1 - Real.cos (t - a)) * (1 - Real.cos (t - b)) / (1 + Real.cos (a - b) / 2)) ∧
    (∀ a b a' b' : ℝ, gam a ≠ gam b → (Phi a b = Phi a' b' ↔
      (gam a = gam a' ∧ gam b = gam b') ∨ (gam a = gam b' ∧ gam b = gam a'))) ∧
    (∀ p ∈ curveHull.extremePoints ℝ, ∀ q ∈ curveHull.extremePoints ℝ, p ≠ q →
      SharedSupport curveHull 0 p q) ∧
    NearPairs curveHull 0 ∧
    Embedded ∞ (supportFamily curveHull 0) 2 ∧
    (∀ a t : ℝ, affEval (Phi a a) (gam t) = 2 / 3 * (1 - Real.cos (t - a)) ^ 2) ∧
    (∀ a : ℝ, Tendsto (fun h => Phi a (a + h)) (𝓝[>] 0) (𝓝 (Phi a a)) ∧
      Phi a a ∉ supportFamily curveHull 0) ∧
    ¬ IsClosed (supportFamily curveHull 0) ∧ ¬ IsCompact (supportFamily curveHull 0) :=
  ⟨curveHull_isCompact, curveHull_convex, curveHull_full, zero_mem_interior, adim_curveHull,
    extremePoints_curveHull, range_gam_isCompact, isConnected_range continuous_gam,
    curve_embedded, supportFamily_curve,
    fun a b t => by rw [affEval_gam, trig_Phi]; rfl,
    fun _ _ _ _ hab => Phi_eq_iff hab,
    fun _ hp _ hq hpq => all_pairs_share hp hq hpq, nearPairs_curve, curve_family_embedded,
    fun a t => by rw [affEval_gam, trig_Phi_diag],
    fun a => ⟨tendsto_Phi_diag a, Phi_diag_not_mem a⟩,
    curve_family_not_closed, curve_family_not_compact⟩

/-- Every hypothesis of the nearby-supports theorem holds for the moment curve, including
condition (a), except compactness of the support family. -/
theorem momentCurve_hypotheses :
    curveHull.Nonempty ∧ IsCompact curveHull ∧ Convex ℝ curveHull ∧
    affineSpan ℝ curveHull = ⊤ ∧ (0 : U 4) ∈ interior curveHull ∧
    IsCompact (curveHull.extremePoints ℝ) ∧ IsConnected (curveHull.extremePoints ℝ) ∧
    Embedded 2 (curveHull.extremePoints ℝ) 1 ∧ 0 < 1 ∧
    Embedded 1 (supportFamily curveHull 0) 2 ∧
    (∃ O : Set (U 4 × U 4), IsOpen O ∧ (∀ p ∈ curveHull.extremePoints ℝ, (p, p) ∈ O) ∧
        ∀ p ∈ curveHull.extremePoints ℝ, ∀ q ∈ curveHull.extremePoints ℝ, (p, q) ∈ O → p ≠ q →
          ∃ ε ∈ supportFamily curveHull 0, affEval ε p = 0 ∧ affEval ε q = 0) ∧
    ¬ IsCompact (supportFamily curveHull 0) := by
  refine ⟨⟨0, zero_mem_curveHull⟩, curveHull_isCompact, curveHull_convex, curveHull_full,
    zero_mem_interior, extremePoints_curveHull ▸ range_gam_isCompact,
    extremePoints_curveHull ▸ isConnected_range continuous_gam,
    extremePoints_curveHull ▸ DiscProduct.embedded_mono (by simp) curve_embedded, one_pos,
    DiscProduct.embedded_mono (by simp) curve_family_embedded,
    ⟨univ, isOpen_univ, fun _ _ => trivial, fun _ hp _ hq _ hpq => all_pairs_share hp hq hpq⟩,
    curve_family_not_compact⟩

end ProjectiveFaces.MomentCurve
