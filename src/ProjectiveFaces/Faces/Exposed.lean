module

public import ProjectiveFaces.Faces.Basic
public import ProjectiveFaces.Homogeneous.Lift
public import ProjectiveFaces.Hull.Compact
public import ProjectiveFaces.Hull.Exact

/-!
# Maximal proper faces are exposed

Lemma 2.1 of the paper: a nonempty maximal proper face `L` of a convex set `K` in finite dimension
is cut out of the lifted cone `C(K)` by a nonzero linear functional that is nonnegative on `C(K)`.
The functional comes from a supporting hyperplane at a relative interior point of `L`.

We also record the exact generation of the convex hull of a compact set by its extreme points.
-/

@[expose] public section

namespace ProjectiveFaces.Faces

open Set Module ProjectiveFaces.Homogeneous

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Lemma 2.1 (`exposeCoatom`).** Let `K` be convex and `L` a nonempty maximal proper face of
`K`. There is a linear functional `h` on `ℝ × V`, nonnegative on the lifted cone `C(K)` and not
identically zero on it, with `C(K) ∩ ker h = C(L)`. (Its restriction to the span of `C(K)` is the
functional of the paper; see `exposeCoatom_span`.) -/
theorem exposeCoatom {K L : Set V} (hK : Convex ℝ K) (hLc : Convex ℝ L) (hL : IsExtreme ℝ K L)
    (hne : L.Nonempty) (hLK : L ≠ K)
    (hmax : ∀ H : Set V, Convex ℝ H → IsExtreme ℝ K H → L ⊆ H → H = L ∨ H = K) :
    ∃ h : ℝ × V →ₗ[ℝ] ℝ, (∃ p ∈ liftCone K, h p ≠ 0) ∧ (∀ p ∈ liftCone K, 0 ≤ h p) ∧
      ∀ p : ℝ × V, (p ∈ liftCone K ∧ h p = 0 ↔ p ∈ liftCone L) := by
  obtain ⟨y, hy⟩ := (intrinsicInterior_nonempty hLc).2 hne
  have hyL : y ∈ L := intrinsicInterior_subset hy
  have hyK : y ∉ intrinsicInterior ℝ K := fun h => hLK (face_eq_of_mem_intrinsicInterior hL hyL h)
  obtain ⟨f, hf, k₁, hk₁, hfk₁⟩ := exists_support_of_not_mem_intrinsicInterior hK (hL.1 hyL) hyK
  -- the supporting functional is constant on `L`
  have hLG : ∀ x ∈ L, f x = f y := by
    intro x hx
    obtain ⟨ε, hε, hz⟩ := extend_past_intrinsicInterior hy (subset_affineSpan ℝ L hx)
    have h1 := hf _ (hL.1 hz)
    have h2 := hf x (hL.1 hx)
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at h1
    nlinarith
  -- so the exposed face is `L`
  have hGL : {z ∈ K | f z = f y} = L := by
    rcases hmax _ (convex_level hK f _) (isExtreme_level f hf)
        (fun x hx => ⟨hL.1 hx, hLG x hx⟩) with h | h
    · exact h
    · exfalso
      have : k₁ ∈ {z ∈ K | f z = f y} := by rw [h]; exact hk₁
      exact hfk₁.ne' this.2
  let h : ℝ × V →ₗ[ℝ] ℝ := f ∘ₗ LinearMap.snd ℝ ℝ V - (f y) • LinearMap.fst ℝ ℝ V
  have happ : ∀ (t : ℝ) (x : V), h (t • liftPt x) = t * (f x - f y) := by
    intro t x
    simp [h, liftPt]
    ring
  refine ⟨h, ⟨liftPt k₁, liftPt_mem_liftCone hk₁, ?_⟩, ?_, ?_⟩
  · have := happ 1 k₁
    rw [one_smul, one_mul] at this
    rw [this]
    linarith
  · intro p hp
    rcases (mem_liftCone hK).1 hp with rfl | ⟨t, ht, x, hx, rfl⟩
    · simp
    · rw [happ]
      exact mul_nonneg ht.le (by linarith [hf x hx])
  · intro p
    constructor
    · rintro ⟨hp, hp0⟩
      rcases (mem_liftCone hK).1 hp with rfl | ⟨t, ht, x, hx, rfl⟩
      · exact zero_mem _
      · rw [happ] at hp0
        have hfx : f x = f y := by
          rcases mul_eq_zero.1 hp0 with h0 | h0
          · exact absurd h0 ht.ne'
          · linarith
        have hxL : x ∈ L := hGL ▸ (⟨hx, hfx⟩ : x ∈ {z ∈ K | f z = f y})
        exact smul_liftPt_mem ht.le hxL
    · intro hp
      refine ⟨liftCone_mono hL.1 hp, ?_⟩
      rcases (mem_liftCone hLc).1 hp with rfl | ⟨t, ht, x, hx, rfl⟩
      · simp
      · rw [happ, hLG x hx, sub_self, mul_zero]

/-- Lemma 2.1 with the functional on the linear span of `C(K)`, as in the paper: a nonzero linear
functional on `span C(K)`, nonnegative on `C(K)`, whose kernel meets `C(K)` exactly in `C(L)`. -/
theorem exposeCoatom_span {K L : Set V} (hK : Convex ℝ K) (hLc : Convex ℝ L)
    (hL : IsExtreme ℝ K L) (hne : L.Nonempty) (hLK : L ≠ K)
    (hmax : ∀ H : Set V, Convex ℝ H → IsExtreme ℝ K H → L ⊆ H → H = L ∨ H = K) :
    ∃ h : Submodule.span ℝ (liftCone K : Set (ℝ × V)) →ₗ[ℝ] ℝ, h ≠ 0 ∧
      (∀ p : Submodule.span ℝ (liftCone K : Set (ℝ × V)), (p : ℝ × V) ∈ liftCone K → 0 ≤ h p) ∧
      ∀ p : Submodule.span ℝ (liftCone K : Set (ℝ × V)),
        ((p : ℝ × V) ∈ liftCone K ∧ h p = 0 ↔ (p : ℝ × V) ∈ liftCone L) := by
  obtain ⟨h, ⟨q, hq, hq0⟩, hnn, hker⟩ := exposeCoatom hK hLc hL hne hLK hmax
  refine ⟨h ∘ₗ Submodule.subtype _, fun h0 => hq0 ?_, fun p hp => hnn p hp, fun p => hker p⟩
  have := LinearMap.congr_fun h0 ⟨q, Submodule.subset_span hq⟩
  simpa using this

/-- The cone over a nonempty face `F` of a convex set `K` is the part of `C(K)` in the linear span
of `C(F)`: `C_F = C ∩ E_F` (paper, setup of Section 2). -/
theorem coneFace_eq_inter_span {K F : Set V} (hK : Convex ℝ K) (hF : IsExtreme ℝ K F)
    (hFc : Convex ℝ F) (hne : F.Nonempty) :
    (liftCone F : Set (ℝ × V)) =
      (liftCone K : Set (ℝ × V)) ∩ Submodule.span ℝ (liftPt '' F) := by
  refine Subset.antisymm (fun p hp => ⟨liftCone_mono hF.1 hp, PointedCone.hull_le_span ℝ _ hp⟩) ?_
  rintro p ⟨hpK, hpE⟩
  rcases (mem_liftCone hK).1 hpK with rfl | ⟨t, ht, x, hx, rfl⟩
  · exact zero_mem (liftCone F)
  have hxE : liftPt x ∈ Submodule.span ℝ (liftPt '' F) := by
    have := Submodule.smul_mem _ t⁻¹ hpE
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  have hxF : x ∈ F := by
    rw [faceSpanCut hF hFc hne]
    exact ⟨hx, mem_affineSpan_of_liftPt_mem_span hxE⟩
  exact smul_liftPt_mem ht.le hxF

/-- **`compactHullExt`.** For a compact set `S` in finite dimension, the convex hull of `S` is
compact, its extreme points lie in `S`, and it is exactly the convex hull of its extreme points. -/
theorem compactHullExt {S : Set V} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) ∧ (convexHull ℝ S).extremePoints ℝ ⊆ S ∧
      convexHull ℝ ((convexHull ℝ S).extremePoints ℝ) = convexHull ℝ S :=
  ⟨Hull.compactHull hS, extremePoints_convexHull_subset,
    Hull.exactExt (Hull.compactHull hS) (convex_convexHull ℝ S)⟩

end ProjectiveFaces.Faces
