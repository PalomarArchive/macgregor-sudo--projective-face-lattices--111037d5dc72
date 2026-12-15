module

public import ProjectiveFaces.PointwiseExamples

/-!
# Example 8.4: the perturbed real Veronese surface and its convex hull

Symmetric real `3 × 3` matrices of trace one are written in the affine coordinates
`(X₀₀, X₁₁, X₀₁, X₀₂, X₁₂)` (the entry `X₂₂` is `1 − X₀₀ − X₁₁`), numbering from `0`. The paper's
perturbation `ε u₁⁴ (E₂₃ + E₃₂)` is, in this numbering, `ε u₀⁴` added to the entry `X₁₂`. So
`M_ε` is the image of the unit sphere `S² ⊂ ℝ³` under
`Y(u) = (u₀², u₁², u₀u₁, u₀u₂, u₁u₂ + ε u₀⁴)`, and `K_ε` is its convex hull in `ℝ⁵`.

This file: the polynomial diffeomorphism `x ↦ x + ε x₀² e₄` carrying the unperturbed surface (the
extreme points of `St₃(ℝ)` in these coordinates) onto `M_ε`; the exposing affine functions
`f_w`; compactness, connectedness and the affine span of `K_ε`; and the homogeneous extension
`Ŷ(u) = Y(u/|u|)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.PerturbedVeronese

open ProjectiveFacesTargets ProjectiveFaces.PointwiseExamples

/-- The point `Y(u) = (u₀², u₁², u₀u₁, u₀u₂, u₁u₂ + ε u₀⁴)` of `M_ε` over `u`. -/
def ymap (ε : ℝ) (u : U 3) : U 5 :=
  ![u 0 ^ 2, u 1 ^ 2, u 0 * u 1, u 0 * u 2, u 1 * u 2 + ε * u 0 ^ 4]

/-- The surface `M_ε`, the image of the unit sphere. -/
def surf (ε : ℝ) : Set (U 5) := ymap ε '' unitSphere 3

/-- The body `K_ε`, the convex hull of `M_ε`. -/
def body (ε : ℝ) : Set (U 5) := convexHull ℝ (surf ε)

/-- The polynomial map `x ↦ x + ε x₀² e₄` (in matrix terms `X ↦ X + ε X₀₀² (E₁₂ + E₂₁)`). -/
def shift (ε : ℝ) (x : U 5) : U 5 := ![x 0, x 1, x 2, x 3, x 4 + ε * x 0 ^ 2]

/-- `|u|² = u₀² + u₁² + u₂²`. -/
def rr (u : U 3) : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

/-- The dot product on `ℝ³`. -/
def dot3 (u w : U 3) : ℝ := u 0 * w 0 + u 1 * w 1 + u 2 * w 2

/-- The homogeneous extension `Ŷ(u) = Y(u/|u|)` (and `Ŷ(0) = 0`, the point over `e₂`). -/
def yhat (ε : ℝ) (u : U 3) : U 5 :=
  ![u 0 ^ 2 / rr u, u 1 ^ 2 / rr u, u 0 * u 1 / rr u, u 0 * u 2 / rr u,
    u 1 * u 2 / rr u + ε * u 0 ^ 4 / rr u ^ 2]

/-- The exposing affine function `f_w(Y) = 1 − wᵀYw + 2ε w₁w₂(2w₀²Y₀₀ − w₀⁴)`, as the pair
(constant term, linear part) in the coordinates above. -/
def expo (ε : ℝ) (w : U 3) : ℝ × U 5 :=
  (1 - w 2 ^ 2 - 2 * ε * w 1 * w 2 * w 0 ^ 4,
    ![-(w 0 ^ 2 - w 2 ^ 2) + 4 * ε * w 1 * w 2 * w 0 ^ 2, -(w 1 ^ 2 - w 2 ^ 2), -2 * w 0 * w 1,
      -2 * w 0 * w 2, -2 * w 1 * w 2])

theorem mem_unitSphere {u : U 3} : u ∈ unitSphere 3 ↔ rr u = 1 := by
  simp [unitSphere, rr, Fin.sum_univ_three]

theorem affEval_five (e : ℝ × U 5) (x : U 5) :
    affEval e x = e.1 + (e.2 0 * x 0 + e.2 1 * x 1 + e.2 2 * x 2 + e.2 3 * x 3 + e.2 4 * x 4) := by
  simp [affEval, Fin.sum_univ_five]

/-! ### The polynomial diffeomorphism -/

theorem shift_shift (ε : ℝ) (x : U 5) : shift (-ε) (shift ε x) = x := by
  funext i; fin_cases i <;> simp [shift]

theorem shift_ymap (ε : ℝ) (u : U 3) : shift ε (ymap 0 u) = ymap ε u := by
  funext i; fin_cases i <;> simp [shift, ymap]
  left; ring

theorem shift_surf (ε : ℝ) : shift ε '' surf 0 = surf ε := by
  rw [surf, surf, Set.image_image]; simp_rw [shift_ymap]

theorem continuous_shift (ε : ℝ) : Continuous (shift ε) := by
  unfold shift
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-! ### The Frobenius identity and the exposing functions -/

/-- `‖uuᵀ − wwᵀ‖²_F = |u|⁴ + |w|⁴ − 2 (u · w)²`, written out. -/
theorem frob (u w : U 3) :
    (u 0 ^ 2 - w 0 ^ 2) ^ 2 + (u 1 ^ 2 - w 1 ^ 2) ^ 2 + (u 2 ^ 2 - w 2 ^ 2) ^ 2 +
      2 * (u 0 * u 1 - w 0 * w 1) ^ 2 + 2 * (u 0 * u 2 - w 0 * w 2) ^ 2 +
      2 * (u 1 * u 2 - w 1 * w 2) ^ 2 = rr u ^ 2 + rr w ^ 2 - 2 * dot3 u w ^ 2 := by
  simp only [rr, dot3]; ring

theorem frob_unit {u w : U 3} (hu : rr u = 1) (hw : rr w = 1) :
    (u 0 ^ 2 - w 0 ^ 2) ^ 2 + (u 1 ^ 2 - w 1 ^ 2) ^ 2 + (u 2 ^ 2 - w 2 ^ 2) ^ 2 +
      2 * (u 0 * u 1 - w 0 * w 1) ^ 2 + 2 * (u 0 * u 2 - w 0 * w 2) ^ 2 +
      2 * (u 1 * u 2 - w 1 * w 2) ^ 2 = 2 * (1 - dot3 u w ^ 2) := by
  rw [frob, hu, hw]; ring

theorem dot_sq_le {u w : U 3} (hu : rr u = 1) (hw : rr w = 1) : dot3 u w ^ 2 ≤ 1 := by
  have := frob_unit hu hw
  nlinarith [sq_nonneg (u 0 ^ 2 - w 0 ^ 2), sq_nonneg (u 1 ^ 2 - w 1 ^ 2),
    sq_nonneg (u 2 ^ 2 - w 2 ^ 2), sq_nonneg (u 0 * u 1 - w 0 * w 1),
    sq_nonneg (u 0 * u 2 - w 0 * w 2), sq_nonneg (u 1 * u 2 - w 1 * w 2)]

/-- On `M_ε` the exposing function takes the values `1 − (u·w)² − 2ε w₁w₂ (u₀² − w₀²)²`. -/
theorem affEval_expo (ε : ℝ) (w : U 3) {u : U 3} (hu : rr u = 1) :
    affEval (expo ε w) (ymap ε u) =
      1 - dot3 u w ^ 2 - 2 * ε * w 1 * w 2 * (u 0 ^ 2 - w 0 ^ 2) ^ 2 := by
  rw [affEval_five]
  simp only [expo, ymap, dot3, rr] at hu ⊢
  simp
  linear_combination (w 2 ^ 2) * hu

/-- The lower bound `(1 − 2|ε|)(1 − (u·w)²)` for the values of the exposing function. -/
theorem expo_lower (ε : ℝ) {u w : U 3} (hu : rr u = 1) (hw : rr w = 1) :
    (1 - 2 * |ε|) * (1 - dot3 u w ^ 2) ≤ affEval (expo ε w) (ymap ε u) := by
  rw [affEval_expo ε w hu]
  have hF := frob_unit hu hw
  have hq : (u 0 ^ 2 - w 0 ^ 2) ^ 2 ≤ 2 * (1 - dot3 u w ^ 2) := by
    nlinarith [sq_nonneg (u 1 ^ 2 - w 1 ^ 2),
      sq_nonneg (u 2 ^ 2 - w 2 ^ 2), sq_nonneg (u 0 * u 1 - w 0 * w 1),
      sq_nonneg (u 0 * u 2 - w 0 * w 2), sq_nonneg (u 1 * u 2 - w 1 * w 2)]
  have h12 : |2 * w 1 * w 2| ≤ 1 := by
    rw [abs_le]; simp only [rr] at hw
    constructor <;> nlinarith [sq_nonneg (w 1 + w 2), sq_nonneg (w 1 - w 2), sq_nonneg (w 0)]
  have hs := sq_nonneg (u 0 ^ 2 - w 0 ^ 2)
  have key : |2 * ε * w 1 * w 2 * (u 0 ^ 2 - w 0 ^ 2) ^ 2| ≤ |ε| * (2 * (1 - dot3 u w ^ 2)) := by
    rw [show 2 * ε * w 1 * w 2 * (u 0 ^ 2 - w 0 ^ 2) ^ 2 =
        ε * (2 * w 1 * w 2) * (u 0 ^ 2 - w 0 ^ 2) ^ 2 by ring, abs_mul, abs_mul,
      abs_of_nonneg hs]
    have := mul_le_mul_of_nonneg_left h12 (abs_nonneg ε)
    calc |ε| * |2 * w 1 * w 2| * (u 0 ^ 2 - w 0 ^ 2) ^ 2 ≤ |ε| * 1 * (u 0 ^ 2 - w 0 ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right this hs
      _ ≤ |ε| * (2 * (1 - dot3 u w ^ 2)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg ε)
  have := le_abs_self (2 * ε * w 1 * w 2 * (u 0 ^ 2 - w 0 ^ 2) ^ 2)
  nlinarith

/-- Equal values `(u·w)² = 1` on the sphere give the same point of `M_ε`. -/
theorem ymap_eq_of_dot {u w : U 3} (hu : rr u = 1) (hw : rr w = 1) (h : dot3 u w ^ 2 = 1)
    (ε : ℝ) : ymap ε u = ymap ε w := by
  have hF := frob_unit hu hw
  rw [h, sub_self, mul_zero] at hF
  have h0 : u 0 ^ 2 = w 0 ^ 2 := by
    nlinarith [sq_nonneg (u 0 ^ 2 - w 0 ^ 2), sq_nonneg (u 1 ^ 2 - w 1 ^ 2),
      sq_nonneg (u 2 ^ 2 - w 2 ^ 2), sq_nonneg (u 0 * u 1 - w 0 * w 1),
      sq_nonneg (u 0 * u 2 - w 0 * w 2), sq_nonneg (u 1 * u 2 - w 1 * w 2)]
  have h1 : u 1 ^ 2 = w 1 ^ 2 := by
    nlinarith [sq_nonneg (u 0 ^ 2 - w 0 ^ 2), sq_nonneg (u 1 ^ 2 - w 1 ^ 2),
      sq_nonneg (u 2 ^ 2 - w 2 ^ 2), sq_nonneg (u 0 * u 1 - w 0 * w 1),
      sq_nonneg (u 0 * u 2 - w 0 * w 2), sq_nonneg (u 1 * u 2 - w 1 * w 2)]
  have h01 : u 0 * u 1 = w 0 * w 1 := by
    nlinarith [sq_nonneg (u 0 ^ 2 - w 0 ^ 2), sq_nonneg (u 1 ^ 2 - w 1 ^ 2),
      sq_nonneg (u 2 ^ 2 - w 2 ^ 2), sq_nonneg (u 0 * u 1 - w 0 * w 1),
      sq_nonneg (u 0 * u 2 - w 0 * w 2), sq_nonneg (u 1 * u 2 - w 1 * w 2)]
  have h02 : u 0 * u 2 = w 0 * w 2 := by
    nlinarith [sq_nonneg (u 0 ^ 2 - w 0 ^ 2), sq_nonneg (u 1 ^ 2 - w 1 ^ 2),
      sq_nonneg (u 2 ^ 2 - w 2 ^ 2), sq_nonneg (u 0 * u 1 - w 0 * w 1),
      sq_nonneg (u 0 * u 2 - w 0 * w 2), sq_nonneg (u 1 * u 2 - w 1 * w 2)]
  have h12 : u 1 * u 2 = w 1 * w 2 := by
    nlinarith [sq_nonneg (u 0 ^ 2 - w 0 ^ 2), sq_nonneg (u 1 ^ 2 - w 1 ^ 2),
      sq_nonneg (u 2 ^ 2 - w 2 ^ 2), sq_nonneg (u 0 * u 1 - w 0 * w 1),
      sq_nonneg (u 0 * u 2 - w 0 * w 2), sq_nonneg (u 1 * u 2 - w 1 * w 2)]
  have h4 : u 0 ^ 4 = w 0 ^ 4 := by
    rw [show u 0 ^ 4 = (u 0 ^ 2) ^ 2 by ring, h0]; ring
  funext i; fin_cases i <;> simp [ymap, h0, h1, h01, h02, h12, h4]

theorem continuous_ymap (ε : ℝ) : Continuous (ymap ε) := by
  unfold ymap
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem isCompact_surf (ε : ℝ) : IsCompact (surf ε) :=
  (isCompact_unitSphere 3).image (continuous_ymap ε)

/-- For `|ε| < 1/2`, each `f_w` is nonnegative on `M_ε` and vanishes only at `Y(w)`. -/
theorem expo_data {ε : ℝ} (hε : |ε| < 1 / 2) {w : U 3} (hw : rr w = 1) :
    (∀ y ∈ surf ε, 0 ≤ affEval (expo ε w) y) ∧
      (∀ y ∈ surf ε, affEval (expo ε w) y = 0 → y = ymap ε w) ∧
      affEval (expo ε w) (ymap ε w) = 0 := by
  have hpos : (0 : ℝ) < 1 - 2 * |ε| := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [mem_unitSphere] at hu
    have := expo_lower ε hu hw
    have := dot_sq_le hu hw
    nlinarith
  · rintro _ ⟨u, hu, rfl⟩ h0
    rw [mem_unitSphere] at hu
    have h1 := expo_lower ε hu hw
    have h2 := dot_sq_le hu hw
    rw [h0] at h1
    have : dot3 u w ^ 2 = 1 := by nlinarith
    exact ymap_eq_of_dot hu hw this ε
  · rw [affEval_expo ε w hw]
    have : dot3 w w = 1 := by rw [← hw]; simp [dot3, rr]; ring
    rw [this]; ring

theorem affEval_eq_dotL (e : ℝ × U 5) (x : U 5) : affEval e x = e.1 + dotL e.2 x := by
  simp [affEval, dotL_apply]

/-- **Exposure.** For `|ε| < 1/2`, `K_ε` is compact and convex, `M_ε` is its set of extreme points,
and `f_w` is nonnegative on `K_ε` with `Y(w)` its only zero there. -/
theorem body_facts {ε : ℝ} (hε : |ε| < 1 / 2) :
    IsCompact (body ε) ∧ Convex ℝ (body ε) ∧ Set.extremePoints ℝ (body ε) = surf ε ∧
      ∀ w ∈ unitSphere 3, (∀ x ∈ body ε, 0 ≤ affEval (expo ε w) x) ∧
        {x | x ∈ body ε ∧ affEval (expo ε w) x = 0} = {ymap ε w} := by
  have hexp : ∀ w ∈ unitSphere 3, (∀ y ∈ surf ε, 0 ≤ (expo ε w).1 + dotL (expo ε w).2 y) ∧
      (∀ y ∈ surf ε, (expo ε w).1 + dotL (expo ε w).2 y = 0 → y = ymap ε w) ∧
      (expo ε w).1 + dotL (expo ε w).2 (ymap ε w) = 0 := by
    intro w hw
    rw [mem_unitSphere] at hw
    simpa only [affEval_eq_dotL] using expo_data hε hw
  refine ⟨ProjectiveFaces.Hull.compactHull (isCompact_surf ε), convex_convexHull ℝ _, ?_, ?_⟩
  · refine extremePoints_hull (isCompact_surf ε) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨dotL (expo ε w).2, (expo ε w).1, hexp w hw⟩
  · intro w hw
    obtain ⟨h1, h2, h3⟩ := hexp w hw
    have := (exposed_level (isCompact_surf ε) ⟨w, hw, rfl⟩ _ _ h1 h2 h3).1
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [affEval_eq_dotL]; exact convexHull_nonneg _ _ h1 x hx
    · simp_rw [affEval_eq_dotL]; exact this

end ProjectiveFaces.PerturbedVeronese
