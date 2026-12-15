module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Relative interior points and supporting functionals

Two basic facts about a set `K` in a finite-dimensional real normed space.

* `extend_past_intrinsicInterior`: from a point `y` of the relative interior of `K` one can step
  a little past `y`, away from any point `x` of the affine hull, and stay in `K`.
* `exists_support_of_not_mem_intrinsicInterior`: a point of a convex set outside its relative
  interior has a supporting linear functional that is not constant on the set (the supporting
  hyperplane theorem, Minkowski; see Rockafellar, *Convex Analysis*, Theorem 11.6).

Together with `isExtreme_level`, which says that the minimum set of a linear functional on a
set is an extreme subset, these are the tools behind every face statement of this module.
-/

@[expose] public section

namespace ProjectiveFaces.Faces

open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If `y` lies in the relative interior of `K` and `x` lies in the affine hull of `K`, then
`y + ε • (y - x) ∈ K` for some `ε > 0`. -/
theorem extend_past_intrinsicInterior {K : Set V} {x y : V}
    (hy : y ∈ intrinsicInterior ℝ K) (hx : x ∈ affineSpan ℝ K) :
    ∃ ε : ℝ, 0 < ε ∧ y + ε • (y - x) ∈ K := by
  obtain ⟨y', hy', rfl⟩ := hy
  have hmem : ∀ t : ℝ, (y' : V) + t • ((y' : V) - x) ∈ affineSpan ℝ K := by
    intro t
    have h := AffineMap.lineMap_mem (k := ℝ) (-t) y'.2 hx
    rw [AffineMap.lineMap_apply] at h
    convert h using 1
    simp only [vsub_eq_sub, vadd_eq_add, smul_sub, neg_smul, sub_neg_eq_add]
    abel
  let g : ℝ → affineSpan ℝ K := fun t => ⟨(y' : V) + t • ((y' : V) - x), hmem t⟩
  have hg : Continuous g :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hg0 : g 0 = y' := by ext; simp [g]
  have hev : ∀ᶠ t in nhds (0 : ℝ), g t ∈ interior ((↑) ⁻¹' K : Set (affineSpan ℝ K)) :=
    hg.continuousAt.preimage_mem_nhds (by rw [hg0]; exact isOpen_interior.mem_nhds hy')
  obtain ⟨t, ht, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨t, ht0, interior_subset (s := ((↑) ⁻¹' K : Set (affineSpan ℝ K))) ht⟩

/-- The set of points of `K` where a linear functional attains a lower bound `c` is an extreme
subset of `K`. -/
theorem isExtreme_level {K : Set V} (f : V →ₗ[ℝ] ℝ) {c : ℝ} (hc : ∀ y ∈ K, c ≤ f y) :
    IsExtreme ℝ K {y ∈ K | f y = c} := by
  refine ⟨fun y hy => hy.1, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ y ⟨_, hyc⟩ ⟨a, b, ha, hb, hab, rfl⟩
  have h1 := hc x₁ hx₁
  have h2 := hc x₂ hx₂
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hyc
  have hs : a * (f x₁ - c) + b * (f x₂ - c) = 0 := by linear_combination hyc - c * hab
  have t1 := mul_nonneg ha.le (sub_nonneg.2 h1)
  have t2 := mul_nonneg hb.le (sub_nonneg.2 h2)
  have hz : a * (f x₁ - c) = 0 := by linarith
  have e1 : f x₁ = c := by
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h ha.ne'
    · linarith
  exact ⟨hx₁, e1⟩

/-- The level set of `isExtreme_level` is convex when `K` is. -/
theorem convex_level {K : Set V} (hK : Convex ℝ K) (f : V →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {y ∈ K | f y = c} := by
  have : {y ∈ K | f y = c} = K ∩ f ⁻¹' {c} := rfl
  rw [this]
  exact hK.inter ((convex_singleton c).linear_preimage f)

variable [FiniteDimensional ℝ V]

/-- Supporting hyperplane theorem: if `x ∈ K` is not in the relative interior of the convex set
`K`, some linear functional attains its minimum over `K` at `x` and is not constant on `K`.
(Minkowski; Rockafellar, *Convex Analysis*, Theorem 11.6.) -/
theorem exists_support_of_not_mem_intrinsicInterior {K : Set V} (hK : Convex ℝ K) {x : V}
    (hxK : x ∈ K) (hx : x ∉ intrinsicInterior ℝ K) :
    ∃ f : V →ₗ[ℝ] ℝ, (∀ y ∈ K, f x ≤ f y) ∧ ∃ y ∈ K, f x < f y := by
  set A := affineSpan ℝ K
  set W := A.direction
  have hxA : x ∈ A := subset_affineSpan ℝ K hxK
  -- coordinates on the affine hull centred at `x`
  let ψ : A → W := fun a => ⟨(a : V) - x, AffineSubspace.vsub_mem_direction a.2 hxA⟩
  have hψ : Continuous ψ :=
    Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _
  let φ : W → A := fun w => ⟨(w : V) + x, AffineSubspace.vadd_mem_of_mem_direction w.2 hxA⟩
  have hφ : Continuous φ :=
    Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _
  let T : Set W := {w | (w : V) + x ∈ K}
  have hT : Convex ℝ T := by
    intro u hu v hv a b ha hb hab
    have := hK hu hv ha hb hab
    simp only [T, mem_ofPred_eq, Submodule.coe_add, Submodule.coe_smul] at this ⊢
    convert this using 1
    linear_combination (norm := module) -(hab • x)
  -- `0` is not an interior point of `T`
  have h0 : (0 : W) ∉ interior T := by
    intro h0
    apply hx
    refine ⟨⟨x, hxA⟩, ?_, rfl⟩
    have hopen : IsOpen (ψ ⁻¹' interior T) := isOpen_interior.preimage hψ
    have hsub : ψ ⁻¹' interior T ⊆ ((↑) ⁻¹' K : Set A) := by
      intro a ha
      have := interior_subset ha
      simpa [T, ψ] using this
    have hψx : ψ ⟨x, hxA⟩ = 0 := by ext; simp [ψ]
    exact interior_maximal hsub hopen (by rw [mem_preimage, hψx]; exact h0)
  -- a relative interior point gives an interior point of `T`
  obtain ⟨y₀, hy₀⟩ := (intrinsicInterior_nonempty hK).2 ⟨x, hxK⟩
  obtain ⟨y₀', hy₀', rfl⟩ := hy₀
  have hint : ψ y₀' ∈ interior T := by
    have hopen : IsOpen (φ ⁻¹' interior ((↑) ⁻¹' K : Set A)) := isOpen_interior.preimage hφ
    have hsub : φ ⁻¹' interior ((↑) ⁻¹' K : Set A) ⊆ T := fun w hw =>
      show (w : V) + x ∈ K from interior_subset (s := ((↑) ⁻¹' K : Set A)) hw
    refine interior_maximal hsub hopen ?_
    have : φ (ψ y₀') = y₀' := by ext; simp [φ, ψ]
    simpa [this] using hy₀'
  obtain ⟨g, hg⟩ := geometric_hahn_banach_point_open hT.interior isOpen_interior h0
  have hgT : ∀ w ∈ T, 0 ≤ g w := by
    have hcl : T ⊆ closure (interior T) := by
      rw [hT.closure_interior_eq_closure_of_nonempty_interior ⟨_, hint⟩]
      exact subset_closure
    have hclosed : IsClosed {w : W | 0 ≤ g w} := isClosed_le continuous_const g.continuous
    intro w hw
    have := closure_minimal (s := interior T) (t := {w : W | 0 ≤ g w})
      (fun b hb => by simpa using (hg b hb).le) hclosed (hcl hw)
    exact this
  obtain ⟨G, hG⟩ := LinearMap.exists_extend (g : W →ₗ[ℝ] ℝ)
  have hGw : ∀ w : W, G w = g w := fun w => by
    simpa using LinearMap.congr_fun hG w
  have hy0K : (y₀' : V) ∈ K := interior_subset (s := ((↑) ⁻¹' K : Set A)) hy₀'
  have key : ∀ (y : V) (hy : y ∈ K), G y - G x = g (ψ ⟨y, subset_affineSpan ℝ K hy⟩) := by
    intro y hy
    rw [← hGw]
    simp [ψ]
  refine ⟨G, fun y hy => ?_, ⟨y₀'.1, hy0K, ?_⟩⟩
  · have := key y hy
    have h2 := hgT (ψ ⟨y, subset_affineSpan ℝ K hy⟩) (by simp [T, ψ, hy])
    linarith
  · have h1 := key y₀'.1 hy0K
    have h2 := hg _ hint
    simp only [map_zero] at h2
    have h3 : ψ ⟨y₀'.1, subset_affineSpan ℝ K hy0K⟩ = ψ y₀' := rfl
    rw [h3] at h1
    linarith

end ProjectiveFaces.Faces
