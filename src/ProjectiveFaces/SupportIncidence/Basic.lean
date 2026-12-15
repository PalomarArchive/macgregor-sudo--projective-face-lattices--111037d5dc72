module

public import ProjectiveFaces.SupportData
public import ProjectiveFaces.Faces
public import ProjectiveFaces.Pyramid

/-!
# Affine functions on `ℝ^N` and their zero sets

Elementary facts used for the common zeros of supporting functionals. An affine function on
`ℝ^N` is given by its coefficients `e : ℝ × ℝ^N` and evaluated by `affEval`.

* `affMap e`: the affine map `x ↦ affEval e x`.
* `coefLin a ℓ`: the coefficients of `x ↦ a + ℓ x` for a linear functional `ℓ`.
* `zeroSet_face`: the zeros in `K` of an affine function nonnegative on a convex `K` form a face.
* `eq_zero_of_intrinsicInterior`: an affine function nonnegative on `K` and vanishing at a
  relative interior point vanishes on `K`.
* `strict_zero`: on a strictly convex body (relative boundary made of extreme points), a
  nonnegative affine function that is not identically zero vanishes at most at one point, which
  lies on the relative boundary.
-/

@[expose] public section

namespace ProjectiveFaces.SupportIncidence

open Set Module ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.SupportData
open ProjectiveFaces.Pyramid

variable {N : ℕ}

/-- The affine map `x ↦ affEval e x`. -/
noncomputable def affMap (e : ℝ × U N) : U N →ᵃ[ℝ] ℝ :=
  (linForm e).toAffineMap + AffineMap.const ℝ (U N) e.1

theorem affMap_apply (e : ℝ × U N) (x : U N) : affMap e x = affEval e x := by
  simp [affMap, affEval_eq, add_comm]

/-- The coefficients of `x ↦ a + ℓ x`. -/
def coefLin (a : ℝ) (ℓ : U N →ₗ[ℝ] ℝ) : ℝ × U N :=
  (a, fun i => ℓ (fun j => if i = j then 1 else 0))

theorem affEval_coefLin (a : ℝ) (ℓ : U N →ₗ[ℝ] ℝ) (x : U N) :
    affEval (coefLin a ℓ) x = a + ℓ x := by
  rw [affEval, coefLin, LinearMap.pi_apply_eq_sum_univ ℓ x]
  simp only [smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem affEval_zero (x : U N) : affEval (0 : ℝ × U N) x = 0 := by
  simp [affEval]

/-- An affine function that is not identically zero has nonzero coefficients. -/
theorem ne_zero_of_eval {e : ℝ × U N} {x : U N} (hx : affEval e x ≠ 0) : e ≠ 0 := by
  rintro rfl
  exact hx (affEval_zero x)

theorem convex_nonneg (e : ℝ × U N) : Convex ℝ {x : U N | 0 ≤ affEval e x} := by
  have : {x : U N | 0 ≤ affEval e x} = affMap e ⁻¹' Ici 0 := by
    ext x; simp [affMap_apply]
  rw [this]
  exact (convex_Ici 0).affine_preimage _

theorem convex_zero (e : ℝ × U N) : Convex ℝ {x : U N | affEval e x = 0} := by
  have : {x : U N | affEval e x = 0} = affMap e ⁻¹' {0} := by
    ext x; simp [affMap_apply]
  rw [this]
  exact (convex_singleton 0).affine_preimage _

theorem affEval_midpoint (e : ℝ × U N) (p q : U N) :
    affEval e (midpoint ℝ p q) = midpoint ℝ (affEval e p) (affEval e q) := by
  rw [← affMap_apply, AffineMap.map_midpoint, affMap_apply, affMap_apply]

/-- The zeros in `K` of an affine function nonnegative on a convex `K` form a face of `K`. -/
theorem zeroSet_face {K : Set (U N)} (hcv : Convex ℝ K) {e : ℝ × U N}
    (hnn : ∀ x ∈ K, 0 ≤ affEval e x) :
    Convex ℝ {x ∈ K | affEval e x = 0} ∧ IsExtreme ℝ K {x ∈ K | affEval e x = 0} := by
  have hset : {x ∈ K | affEval e x = 0} = {x ∈ K | linForm e x = -e.1} := by
    ext x
    simp only [mem_ofPred_eq, linForm_apply, affEval_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hset]
  refine ⟨Faces.convex_level hcv _ _, Faces.isExtreme_level _ fun y hy => ?_⟩
  have := hnn y hy
  rw [affEval_eq] at this
  rw [linForm_apply]
  linarith

/-- A nonnegative affine function on `S` vanishing at a relative interior point vanishes on `S`. -/
theorem eq_zero_of_intrinsicInterior {S : Set (U N)} {e : ℝ × U N}
    (hnn : ∀ x ∈ S, 0 ≤ affEval e x) {y : U N} (hy : y ∈ intrinsicInterior ℝ S)
    (hy0 : affEval e y = 0) : ∀ x ∈ S, affEval e x = 0 := by
  intro x hx
  obtain ⟨ε, hε, hz⟩ := Faces.extend_past_intrinsicInterior hy (subset_affineSpan ℝ S hx)
  have h1 := hnn _ hz
  rw [affEval_add_vec, linEval_smul, ← affEval_sub, hy0] at h1
  have h2 := hnn x hx
  nlinarith

/-- A point of a closed set outside its relative interior lies on its relative boundary. -/
theorem mem_intrinsicFrontier {S : Set (U N)} {x : U N} (hx : x ∈ S)
    (hxi : x ∉ intrinsicInterior ℝ S) : x ∈ intrinsicFrontier ℝ S := by
  rw [← intrinsicClosure_sdiff_intrinsicInterior]
  exact ⟨subset_intrinsicClosure hx, hxi⟩

/-- The relative boundary of a closed set lies in the set. -/
theorem intrinsicFrontier_subset_of_closed {S : Set (U N)} (hS : IsClosed S) :
    intrinsicFrontier ℝ S ⊆ S := fun x hx => by
  have := intrinsicClosure_subset_closure (intrinsicFrontier_subset_intrinsicClosure hx)
  rwa [hS.closure_eq] at this

/-- On a strictly convex body `B`, a nonnegative affine function that does not vanish on all of `B`
and vanishes at `x ∈ B` vanishes on `B` only at `x`, and `x` lies on the relative boundary. -/
theorem strict_zero {B : Set (U N)} (hB : IsStrictBody B) {e : ℝ × U N}
    (hnn : ∀ y ∈ B, 0 ≤ affEval e y) {x : U N} (hxB : x ∈ B) (hx0 : affEval e x = 0)
    (hne : ∃ y ∈ B, affEval e y ≠ 0) :
    x ∈ intrinsicFrontier ℝ B ∧ ∀ y ∈ B, affEval e y = 0 → y = x := by
  obtain ⟨hFc, hF⟩ := zeroSet_face hB.2.1 hnn
  have hFB : {y ∈ B | affEval e y = 0} ≠ B := by
    intro h
    obtain ⟨y, hy, hy0⟩ := hne
    have : y ∈ {y ∈ B | affEval e y = 0} := by rw [h]; exact hy
    exact hy0 this.2
  have hsub := Faces.face_subset_intrinsicFrontier hF hFB
  have hext : {y ∈ B | affEval e y = 0} ⊆ B.extremePoints ℝ := hsub.trans hB.2.2.2
  have hsing := eq_singleton_of_subset_extremePoints hFc hext (show x ∈ _ from ⟨hxB, hx0⟩)
  refine ⟨hsub ⟨hxB, hx0⟩, fun y hy hy0 => ?_⟩
  have : y ∈ {y ∈ B | affEval e y = 0} := ⟨hy, hy0⟩
  rw [hsing] at this
  exact this

/-- On a strictly convex body, a nonnegative affine function vanishing at two distinct points
vanishes on the whole body. -/
theorem strict_zero_two {B : Set (U N)} (hB : IsStrictBody B) {e : ℝ × U N}
    (hnn : ∀ y ∈ B, 0 ≤ affEval e y) {p q : U N} (hp : p ∈ B) (hq : q ∈ B) (hpq : p ≠ q)
    (hp0 : affEval e p = 0) (hq0 : affEval e q = 0) : ∀ y ∈ B, affEval e y = 0 := by
  by_contra h
  push Not at h
  exact hpq ((strict_zero hB hnn hq hq0 h).2 p hp hp0)

/-- Membership in the family `E` from a normalized support and two distinct extreme zeros. -/
theorem mem_family {K : Set (U N)} {c : U N} {e : ℝ × U N} (he : IsSupport K c e) {p q : U N}
    (hp : p ∈ K.extremePoints ℝ) (hq : q ∈ K.extremePoints ℝ) (hpq : p ≠ q)
    (hp0 : affEval e p = 0) (hq0 : affEval e q = 0) : e ∈ supportFamily K c :=
  ⟨he.1, he.2.1, p, hp, q, hq, hpq, hp0, hq0⟩

/-- With full affine hull in positive dimension, `K` has positive dimension. -/
theorem one_le_finrank_of_full {K : Set (U N)} (hfull : affineSpan ℝ K = ⊤) (hN : 0 < N) :
    1 ≤ finrank ℝ (vectorSpan ℝ K) := by
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top,
    Module.finrank_fin_fun]
  exact hN

end ProjectiveFaces.SupportIncidence
