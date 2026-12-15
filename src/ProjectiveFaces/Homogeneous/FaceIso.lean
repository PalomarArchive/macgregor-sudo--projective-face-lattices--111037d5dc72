module

public import ProjectiveFaces.Homogeneous.Lift
public import Mathlib.Geometry.Convex.Cone.Face.Lattice

/-!
# Faces of a convex set and faces of its lifted cone

For a convex set `K`, the map `F ↦ C(F)` is an order isomorphism from the faces of `K` (sets `F`
with `Convex ℝ F` and `IsExtreme ℝ K F`, ordered by inclusion, the empty face included) onto the
faces of the pointed cone `C(K)` in the sense of `PointedCone.Face`. The empty face goes to the
zero cone `{0}`; the inverse is the slice at height one.
-/

@[expose] public section

namespace ProjectiveFaces.Homogeneous

open Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- If `t > 0` and `t • (1, w) ∈ C(F)` with `F` convex, then `w ∈ F`. -/
theorem mem_of_smul_liftPt_mem {F : Set V} (hF : Convex ℝ F) {t : ℝ} (ht : 0 < t) {w : V}
    (h : t • liftPt w ∈ liftCone F) : w ∈ F := by
  have h0 : t • liftPt w ≠ 0 := by
    intro h0
    have := congrArg Prod.fst h0
    simp [liftPt] at this
    exact ht.ne' this
  have := (ray_norm hF h h0).2.1
  simpa [liftPt, smul_smul, inv_mul_cancel₀ ht.ne'] using this

/-- The cone over a face of `K` is a face of the cone over `K`. -/
theorem liftCone_isFaceOf {K F : Set V} (hK : Convex ℝ K) (hF : IsExtreme ℝ K F)
    (hFc : Convex ℝ F) : (liftCone F).IsFaceOf (liftCone K) := by
  refine ⟨liftCone_mono hF.1, ?_⟩
  intro x y a hx hy ha h
  rcases (mem_liftCone hK).1 hx with rfl | ⟨s, hs, u, hu, rfl⟩
  · exact zero_mem _
  rcases (mem_liftCone hK).1 hy with rfl | ⟨r, hr, v, hv, rfl⟩
  · rw [add_zero, smul_smul] at h
    exact smul_liftPt_mem hs.le (mem_of_smul_liftPt_mem hFc (mul_pos ha hs) h)
  -- the combination is a positive multiple of the lift of a point of the segment `[u, v]`
  have hpos : 0 < a * s + r := by positivity
  set w : V := (a * s / (a * s + r)) • u + (r / (a * s + r)) • v
  have hw : a • s • liftPt u + r • liftPt v = (a * s + r) • liftPt w := by
    have hne : a * s + r ≠ 0 := hpos.ne'
    ext
    · simp [liftPt]
    · simp only [liftPt, Prod.smul_snd, Prod.snd_add, w, smul_add, smul_smul]
      rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
  rw [hw] at h
  have hwF := mem_of_smul_liftPt_mem hFc hpos h
  have hseg : w ∈ openSegment ℝ u v :=
    ⟨a * s / (a * s + r), r / (a * s + r), by positivity, by positivity,
      by rw [← add_div]; exact div_self hpos.ne', rfl⟩
  exact smul_liftPt_mem hs.le (hF.2 hu hv hwF hseg)

/-- The slice at height one of a face `G` of `C(K)` is a face of `K` whose cone is `G`. -/
theorem slice_face {K : Set V} (hK : Convex ℝ K) {G : PointedCone ℝ (ℝ × V)}
    (hG : G.IsFaceOf (liftCone K)) :
    Convex ℝ (liftPt ⁻¹' (G : Set (ℝ × V))) ∧ IsExtreme ℝ K (liftPt ⁻¹' (G : Set (ℝ × V))) ∧
      liftCone (liftPt ⁻¹' (G : Set (ℝ × V))) = G := by
  have hcomb : ∀ (x y : V) (a b : ℝ), a + b = 1 →
      liftPt (a • x + b • y) = a • liftPt x + b • liftPt y := by
    intro x y a b hab
    ext
    · simp [liftPt, hab]
    · simp [liftPt]
  have hsub : liftPt ⁻¹' (G : Set (ℝ × V)) ⊆ K := by
    intro x hx
    have : liftPt x ∈ liftCone K := hG.le hx
    rw [← slice hK]
    exact this
  refine ⟨?_, ⟨hsub, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [mem_preimage, hcomb x y a b hab]
    exact G.convex hx hy ha hb hab
  · rintro x₁ hx₁ x₂ hx₂ w hw ⟨a, b, ha, hb, hab, rfl⟩
    simp only [mem_preimage, hcomb x₁ x₂ a b hab] at hw
    exact hG.mem_of_smul_add_smul_mem_left (liftPt_mem_liftCone hx₁) (liftPt_mem_liftCone hx₂)
      ha hb hw
  · apply le_antisymm
    · exact Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact hx)
    · intro p hp
      by_cases h0 : p = 0
      · rw [h0]
        exact zero_mem _
      obtain ⟨ht, -, hpeq⟩ := ray_norm hK (hG.le hp) h0
      have hmem : liftPt (p.1⁻¹ • p.2) ∈ G := by
        have e : p.1⁻¹ • p = liftPt (p.1⁻¹ • p.2) := by
          ext
          · simp [liftPt, ht.ne']
          · simp [liftPt]
        rw [← e]
        exact G.smul_mem (inv_nonneg.2 ht.le) hp
      rw [hpeq]
      exact smul_liftPt_mem ht.le hmem

/-- **`coneFaceOrderIso`.** For convex `K`, `F ↦ C(F)` is an order isomorphism from the faces of
`K` (empty face included, ordered by inclusion) to the faces of the pointed cone `C(K)`. The empty
face corresponds to the zero cone. -/
noncomputable def coneFaceOrderIso {K : Set V} (hK : Convex ℝ K) :
    {F : Set V // Convex ℝ F ∧ IsExtreme ℝ K F} ≃o PointedCone.Face (liftCone K) where
  toFun F := ⟨liftCone F.1, liftCone_isFaceOf hK F.2.2 F.2.1⟩
  invFun G := ⟨liftPt ⁻¹' (G : Set (ℝ × V)), (slice_face hK G.isFaceOf).1,
    (slice_face hK G.isFaceOf).2.1⟩
  left_inv F := Subtype.ext (slice F.2.1)
  right_inv G := by
    obtain ⟨G, hG⟩ := G
    apply PointedCone.Face.ext
    intro x
    show x ∈ liftCone (liftPt ⁻¹' (G : Set (ℝ × V))) ↔ x ∈ G
    rw [(slice_face hK hG).2.2]
  map_rel_iff' {F F'} := by
    show liftCone F.1 ≤ liftCone F'.1 ↔ F.1 ⊆ F'.1
    refine ⟨fun h x hx => ?_, liftCone_mono⟩
    have := h (liftPt_mem_liftCone hx)
    rw [← slice F'.2.1]
    exact this

@[simp] theorem coneFaceOrderIso_apply {K : Set V} (hK : Convex ℝ K)
    (F : {F : Set V // Convex ℝ F ∧ IsExtreme ℝ K F}) :
    (coneFaceOrderIso hK F : PointedCone ℝ (ℝ × V)) = liftCone F.1 := rfl

@[simp] theorem coneFaceOrderIso_symm_apply {K : Set V} (hK : Convex ℝ K)
    (G : PointedCone.Face (liftCone K)) :
    ((coneFaceOrderIso hK).symm G).1 = liftPt ⁻¹' (G : Set (ℝ × V)) := rfl

end ProjectiveFaces.Homogeneous
