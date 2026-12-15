module

public import ProjectiveFaces.Projection.Tangent
public import ProjectiveFaces.Homogeneous.Lift

/-!
# Smoothness is carried along linear automorphisms of a lifted cone

Let `B` be a convex set in a real vector space `V`, placed at height one in `ℝ × V`, with lifted cone
`C_B`. A linear map `Φ` of `ℝ × V` that maps `C_B` onto itself and sends the ray of `(1, x)` into
the ray of `(1, y)` (`x, y ∈ B`) transports supporting functionals: if `g` supports `B` at `y`, then
the affine function `v ↦ (g_lift ∘ Φ)(1, v)` supports `B` at `x`, where `g_lift (s, v) = g v - s g y`.
Hence a unique supporting hyperplane at `x` forces a unique one at `y` (`smoothAt_of_coneMap`),
provided some supporting functional exists at `y`.

This is the final step of the proof of Proposition 3.5 of the paper: the composite of two
perspectivities lifts to a linear automorphism of the cone over a line face and hence matches the
supporting hyperplanes at the two rays.
-/

@[expose] public section

namespace ProjectiveFaces.AllCentres

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Regular (IsSupportAt SmoothAt)
open ProjectiveFaces.Projection (liftForm liftForm_apply)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- For a linear functional `H` on `ℝ × V` vanishing at `(1, x)`, its values at height one are
`H (1, v) = f v - f x` with `f = H ∘ inr`. -/
theorem lift_eval {W : Type*} [AddCommGroup W] [Module ℝ W] (H : ℝ × W →ₗ[ℝ] ℝ) {x : W}
    (hx : H (liftPt x) = 0) (v : W) :
    H (liftPt v) = (H ∘ₗ LinearMap.inr ℝ ℝ W) v - (H ∘ₗ LinearMap.inr ℝ ℝ W) x := by
  have h1 : liftPt v = liftPt x + LinearMap.inr ℝ ℝ W (v - x) := by
    ext <;> simp [liftPt]
  rw [h1, map_add, hx, zero_add, map_sub (LinearMap.inr ℝ ℝ W), map_sub]
  rfl

/-- The lifted supporting functional `(s, v) ↦ g v - s g y` of a supporting functional `g` at `y`
is nonnegative on the lifted cone. -/
theorem liftForm_nonneg {B : Set V} (hB : Convex ℝ B) {y : V} {g : V →ₗ[ℝ] ℝ}
    (hg : ∀ w ∈ B, g y ≤ g w) {z : ℝ × V} (hz : z ∈ liftCone B) : 0 ≤ liftForm g y z := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · rw [ProjectiveFaces.Homogeneous.liftCone_empty] at hz
    have : z = 0 := hz
    simp [this]
  obtain ⟨t, ht, u, hu, rfl⟩ := (mem_liftCone_of_nonempty hB hne).1 hz
  have := hg u hu
  simp only [map_smul, liftForm_apply, liftPt_fst, liftPt_snd, one_mul, smul_eq_mul]
  have : 0 ≤ g u - g y := by linarith
  exact mul_nonneg ht this

/-- **Transport of smoothness.** Let `B` be convex, `x` a smooth point of `B`, and `y ∈ B` a point
with some supporting functional. If a linear map `Φ` of `ℝ × V` maps the lifted cone `C_B` into
and onto itself and sends `(1, x)` to a multiple of `(1, y)`, then `y` is a smooth point of `B`. -/
theorem smoothAt_of_coneMap {B : Set V} (hB : Convex ℝ B) {x y : V} (hx : SmoothAt B x)
    (hyB : y ∈ B) (hy : ∃ g, IsSupportAt B y g) (Φ : ℝ × V →ₗ[ℝ] ℝ × V)
    (hmaps : ∀ z ∈ liftCone B, Φ z ∈ liftCone B)
    (honto : ∀ w ∈ liftCone B, ∃ z ∈ liftCone B, Φ z = w)
    (hxy : ∃ t : ℝ, Φ (liftPt x) = t • liftPt y) : SmoothAt B y := by
  have hne : B.Nonempty := ⟨y, hyB⟩
  obtain ⟨t, ht⟩ := hxy
  -- the pulled-back functional
  let H : (V →ₗ[ℝ] ℝ) → ℝ × V →ₗ[ℝ] ℝ := fun g => liftForm g y ∘ₗ Φ
  let F : (V →ₗ[ℝ] ℝ) → V →ₗ[ℝ] ℝ := fun g => H g ∘ₗ LinearMap.inr ℝ ℝ V
  have hHx : ∀ g, H g (liftPt x) = 0 := by
    intro g
    simp [H, ht]
  have hHv : ∀ g v, H g (liftPt v) = F g v - F g x := fun g v => lift_eval (H g) (hHx g) v
  -- every element of `C_B` with value at height one
  have hcone : ∀ w ∈ liftCone B, ∃ s : ℝ, 0 ≤ s ∧ ∃ u ∈ B, w = s • liftPt u :=
    fun w hw => (mem_liftCone_of_nonempty hB hne).1 hw
  -- pulled-back supports
  have hsupp : ∀ g, IsSupportAt B y g → IsSupportAt B x (F g) := by
    intro g hg
    refine ⟨fun w hw => ?_, ?_⟩
    · have h0 := liftForm_nonneg hB hg.1 (hmaps _ (liftPt_mem_liftCone hw))
      have : H g (liftPt w) = liftForm g y (Φ (liftPt w)) := rfl
      rw [← this, hHv] at h0
      linarith
    · obtain ⟨y', hy'B, hy'⟩ := hg.2
      obtain ⟨z, hz, hzΦ⟩ := honto _ (liftPt_mem_liftCone hy'B)
      obtain ⟨s, hs, u, hu, rfl⟩ := hcone z hz
      have hval : H g (s • liftPt u) = g y' - g y := by
        show liftForm g y (Φ (s • liftPt u)) = _
        rw [hzΦ]; simp
      rw [map_smul, hHv, smul_eq_mul] at hval
      refine ⟨u, hu, ?_⟩
      by_contra hcon
      push Not at hcon
      have : s * (F g u - F g x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs (by linarith)
      linarith
  refine ⟨hyB, hy, fun g₁ g₂ hg₁ hg₂ => ?_⟩
  obtain ⟨c, hc, hcx⟩ := hx.2.2 (F g₁) (F g₂) (hsupp g₁ hg₁) (hsupp g₂ hg₂)
  refine ⟨c, hc, fun u hu => ?_⟩
  obtain ⟨z, hz, hzΦ⟩ := honto _ (liftPt_mem_liftCone hu)
  obtain ⟨s, hs, w, hw, rfl⟩ := hcone z hz
  have e1 : H g₁ (s • liftPt w) = g₁ u - g₁ y := by
    show liftForm g₁ y (Φ (s • liftPt w)) = _
    rw [hzΦ]; simp
  have e2 : H g₂ (s • liftPt w) = g₂ u - g₂ y := by
    show liftForm g₂ y (Φ (s • liftPt w)) = _
    rw [hzΦ]; simp
  rw [map_smul, hHv, smul_eq_mul] at e1 e2
  rw [← e1, ← e2, hcx w hw]
  ring

end ProjectiveFaces.AllCentres
