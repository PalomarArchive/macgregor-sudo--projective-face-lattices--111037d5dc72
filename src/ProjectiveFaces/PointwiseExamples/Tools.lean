module

public import ProjectiveFaces.Jet
public import ProjectiveFaces.Hull
public import ProjectiveFaces.Faces.Support

/-!
# Tools for the examples of Section 8

* `unitSphere n`: the unit sphere of `ℝⁿ` for the Euclidean norm (written with coordinates).
* Extreme points of the convex hull of a compact set each of whose points is exposed by an
  affine function (`extremePoints_hull`).
* Second derivative from a quadratic Taylor expansion (`secondDeriv_of_isLittleO`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.PointwiseExamples

open ProjectiveFacesTargets ProjectiveFaces.Graph ProjectiveFaces.Jet

open scoped ContDiff in
theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by simp

/-- The Euclidean unit sphere of `ℝⁿ`, written in coordinates. -/
def unitSphere (n : ℕ) : Set (U n) := {u | ∑ i, u i ^ 2 = 1}

/-- The larger root `α = (1 + √(1 − 4|t|²))/2` of `α² − α + |t|² = 0`. -/
def alpha {n : ℕ} (t : U n) : ℝ := (1 + Real.sqrt (1 - 4 * ∑ i, t i ^ 2)) / 2


/-! ### Extreme points of the hull of an exposed compact set -/

section Hull

variable {N : ℕ}

theorem convexHull_nonneg {M : Set (U N)} (ℓ : U N →ₗ[ℝ] ℝ) (c : ℝ) (hpos : ∀ y ∈ M, 0 ≤ c + ℓ y) :
    ∀ y ∈ convexHull ℝ M, 0 ≤ c + ℓ y := by
  have hconv : Convex ℝ {y : U N | 0 ≤ c + ℓ y} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    have : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]
  exact fun y hy => convexHull_min (fun z hz => hpos z hz) hconv hy

/-- A point `x` of a compact set `M` at which an affine function `c + ℓ`, nonnegative on `M`,
vanishes and which is the only zero of that function in `M`, is the only zero in the convex hull
of `M`, and is an extreme point of the hull. -/
theorem exposed_level {M : Set (U N)} (hM : IsCompact M) {x : U N} (hx : x ∈ M) (ℓ : U N →ₗ[ℝ] ℝ)
    (c : ℝ) (hpos : ∀ y ∈ M, 0 ≤ c + ℓ y) (hzero : ∀ y ∈ M, c + ℓ y = 0 → y = x)
    (hx0 : c + ℓ x = 0) :
    {y | y ∈ convexHull ℝ M ∧ c + ℓ y = 0} = {x} ∧ x ∈ Set.extremePoints ℝ (convexHull ℝ M) := by
  set K := convexHull ℝ M
  have hKc : IsCompact K := ProjectiveFaces.Hull.compactHull hM
  have hKpos := convexHull_nonneg ℓ c hpos
  have hext : IsExtreme ℝ K {y ∈ K | ℓ y = -c} :=
    ProjectiveFaces.Faces.isExtreme_level ℓ (fun y hy => by linarith [hKpos y hy])
  have hF : {y | y ∈ K ∧ c + ℓ y = 0} = {y ∈ K | ℓ y = -c} := by
    ext y; simp only [Set.mem_ofPred_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hFeq : {y | y ∈ K ∧ c + ℓ y = 0} = {x} := by
    rw [hF]
    have hcont : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
    have hFc : IsCompact {y ∈ K | ℓ y = -c} :=
      hKc.inter_right (isClosed_eq hcont continuous_const)
    have hFcv : Convex ℝ {y ∈ K | ℓ y = -c} := by
      exact (convex_convexHull ℝ M).inter (convex_hyperplane ℓ.isLinear (-c))
    have hxF : x ∈ {y ∈ K | ℓ y = -c} := ⟨subset_convexHull ℝ M hx, by linarith⟩
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hxF)
    rw [← ProjectiveFaces.Hull.exactExt hFc hFcv]
    have : Set.extremePoints ℝ {y ∈ K | ℓ y = -c} ⊆ {x} := by
      intro z hz
      have hzK : z ∈ Set.extremePoints ℝ K := hext.extremePoints_subset_extremePoints hz
      have hzM : z ∈ M := extremePoints_convexHull_subset hzK
      have hzF := (extremePoints_subset hz).2
      exact hzero z hzM (by linarith)
    simpa using convexHull_mono (𝕜 := ℝ) this
  refine ⟨hFeq, ?_⟩
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ M hx, fun y₁ h₁ y₂ h₂ hseg => ?_⟩
  have hext' : IsExtreme ℝ K {y | y ∈ K ∧ c + ℓ y = 0} := by rw [hF]; exact hext
  have hxF : x ∈ {y | y ∈ K ∧ c + ℓ y = 0} := by rw [hFeq]; rfl
  have a := hext'.2 h₁ h₂ hxF hseg
  have b := hext'.2 h₂ h₁ hxF (by rwa [openSegment_symm])
  rw [hFeq] at a b
  exact ⟨a, b⟩

/-- If every point of a compact set `M` is exposed by an affine function, `M` is the set of
extreme points of its convex hull. -/
theorem extremePoints_hull {M : Set (U N)} (hM : IsCompact M)
    (hexp : ∀ x ∈ M, ∃ (ℓ : U N →ₗ[ℝ] ℝ) (c : ℝ), (∀ y ∈ M, 0 ≤ c + ℓ y) ∧
      (∀ y ∈ M, c + ℓ y = 0 → y = x) ∧ c + ℓ x = 0) :
    Set.extremePoints ℝ (convexHull ℝ M) = M := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun x hx => ?_
  obtain ⟨ℓ, c, h1, h2, h3⟩ := hexp x hx
  exact (exposed_level hM hx ℓ c h1 h2 h3).2

end Hull

/-! ### Small helpers -/

/-- The linear form `y ↦ ∑ aᵢ yᵢ`. -/
def dotL {N : ℕ} (a : U N) : U N →ₗ[ℝ] ℝ where
  toFun y := ∑ i, a i * y i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem dotL_apply {N : ℕ} (a y : U N) : dotL a y = ∑ i, a i * y i := rfl

theorem isCompact_unitSphere (n : ℕ) : IsCompact (unitSphere n) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : U n)) (r := 1)).subset fun u hu => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : u i ^ 2 ≤ ∑ j, u j ^ 2 :=
      Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hu] at h1
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact h1

/-- For unit vectors, `1 − u · w = |u − w|²/2`. -/
theorem one_sub_dot {n : ℕ} {u w : U n} (hu : u ∈ unitSphere n) (hw : w ∈ unitSphere n) :
    1 - ∑ i, w i * u i = (∑ i, (u i - w i) ^ 2) / 2 := by
  simp only [unitSphere, Set.mem_ofPred_eq] at hu hw
  have : ∑ i, (u i - w i) ^ 2 = ∑ i, u i ^ 2 + ∑ i, w i ^ 2 - 2 * ∑ i, w i * u i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, hu, hw]; ring

theorem eq_of_sum_sq_sub {n : ℕ} {u w : U n} (h : ∑ i, (u i - w i) ^ 2 = 0) : u = w := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j - w j))).mp h i
    (Finset.mem_univ _)
  nlinarith [sq_nonneg (u i - w i)]

/-- A linear form on `ℝ²` in terms of its values on the standard basis. -/
theorem dual_apply_two (e : Module.Dual ℝ (U 2)) (x : U 2) :
    e x = x 0 * e (Pi.single 0 1) + x 1 * e (Pi.single 1 1) := by
  conv_lhs => rw [show x = x 0 • (Pi.single 0 1 : U 2) + x 1 • Pi.single 1 1 by
    ext i; fin_cases i <;> simp]
  simp [map_add, map_smul]

/-- If every standard basis vector lies in the vector span, the affine span is everything. -/
theorem affineSpan_eq_top_of_single {N : ℕ} {S : Set (U N)} (hne : S.Nonempty)
    (h : ∀ j, (Pi.single j 1 : U N) ∈ vectorSpan ℝ S) : affineSpan ℝ S = ⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (U N) (U N) hne,
    Submodule.eq_top_iff']
  intro x
  have hx : x = ∑ j, x j • (Pi.single j 1 : U N) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h j)

end ProjectiveFaces.PointwiseExamples
