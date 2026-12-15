module

public import ProjectiveFaces.Reverse.Family

/-!
# The converse part of Theorem 6.1: the models satisfy all its conclusions

For each allowed `d` (`ℝ, ℂ, ℍ, 𝕆`) and every affine copy `K ⊆ ℝ^N` of `S₃(D)` whose affine hull
is all of `ℝ^N`, and every interior point `c`: the extreme points `M` and the family `E` of
normalized supporting functionals with two distinct zeros on `M` are compact, connected, embedded
smooth submanifolds of dimension `2d`, and every two distinct points of `M` are zeros of one
member of `E` (`modelSupports`). The octonionic case runs through the same proof, using the
spectral theorem for the Albert algebra.

Also `exists_fullHull`: every nonempty subset of a finite-dimensional real space has an affine copy
in some `ℝ^N` with full affine hull; with it the hypotheses of `modelSupports` are satisfiable.

Reference: the paper's Theorem 6.1, converse part, and Lemma 2.7.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Reverse

open ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.Spectral Set
open scoped ContDiff

set_option linter.unusedSectionVars false

/-- **Theorem 6.1, converse part.** For each allowed `d` and every affine copy `K` of `S₃(D)` with
full affine hull in `ℝ^N`, and every interior point `c`: the extreme points and the family of
normalized supports with two distinct extreme zeros are compact, connected, embedded `C^∞`
submanifolds of dimension `2d`, and every two distinct extreme points are zeros of one member of
the family. -/
theorem modelSupports :
    ∀ (d : ℕ), Allowed 3 d → ∀ (N : ℕ) (K : Set (U N)), affineSpan ℝ K = ⊤ →
      AffIsoOn K (St 3 d) → ∀ c ∈ interior K,
        IsCompact (Set.extremePoints ℝ K) ∧ IsConnected (Set.extremePoints ℝ K) ∧
        Embedded ∞ (Set.extremePoints ℝ K) (2 * d) ∧
        IsCompact (supportFamily K c) ∧ IsConnected (supportFamily K c) ∧
        Embedded ∞ (supportFamily K c) (2 * d) ∧
        ∀ p ∈ Set.extremePoints ℝ K, ∀ q ∈ Set.extremePoints ℝ K, p ≠ q →
          ∃ ε ∈ supportFamily K c, affEval ε p = 0 ∧ affEval ε q = 0 := by
  intro d h N K hfull hiso c hc
  obtain ⟨Pf⟩ := nonempty_pres hiso
  have hj : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨h1, h2⟩ := Pf.ext_compact_connected h hfull
  obtain ⟨h4, h5⟩ := Pf.family_compact_connected h hfull hc
  exact ⟨h1, h2, Pf.embedded_ext h hfull ∞ hj, h4, h5, Pf.embedded_family h hfull hc ∞ hj,
    fun p hp q hq hpq => Pf.shared h hfull hc hp hq hpq⟩

/-- Every nonempty subset `L` of a finite-dimensional real space is affinely isomorphic to a subset
of some `ℝ^N` with full affine hull: coordinates on the affine hull of `L`. -/
theorem exists_fullHull {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : Set V} (hL : L.Nonempty) :
    ∃ (N : ℕ) (K : Set (U N)) (φ : V →ᵃ[ℝ] U N), K = φ '' L ∧ affineSpan ℝ K = ⊤ ∧
      AffIsoOn K L := by
  obtain ⟨a, ha⟩ := hL
  set W := vectorSpan ℝ L
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl W
  let π : V →ₗ[ℝ] W := W.projectionOnto q hq
  have hπ : ∀ w : W, π w = w := fun w => Submodule.projectionOnto_apply_left hq w
  set N := Module.finrank ℝ W
  let e : W ≃ₗ[ℝ] U N := LinearEquiv.ofFinrankEq W (U N) (by simp [N])
  let eπ : V →ₗ[ℝ] U N := e.toLinearMap ∘ₗ π
  let φ : V →ᵃ[ℝ] U N := eπ.toAffineMap + AffineMap.const ℝ V (-eπ a)
  let γ : U N →ᵃ[ℝ] V := (W.subtype ∘ₗ e.symm.toLinearMap).toAffineMap + AffineMap.const ℝ (U N) a
  have hφ : ∀ v, φ v = eπ (v - a) := fun v => by
    simp [φ, sub_eq_add_neg]
  have hγ : ∀ u, γ u = (e.symm u : V) + a := fun u => by simp [γ]
  have hγφ : ∀ v ∈ L, γ (φ v) = v := fun v hv => by
    have hw : v - a ∈ W := vsub_mem_vectorSpan ℝ hv ha
    rw [hγ, hφ]
    simp only [eπ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    rw [show π (v - a) = ⟨v - a, hw⟩ from hπ ⟨v - a, hw⟩]
    simp
  have hφγ : ∀ u, φ (γ u) = u := fun u => by
    rw [hφ, hγ, add_sub_cancel_right]
    simp only [eπ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hπ,
      LinearEquiv.apply_symm_apply]
  refine ⟨N, φ '' L, φ, rfl, ?_, γ, φ, ?_, ?_, ?_, ?_⟩
  · have hne : (affineSpan ℝ (φ '' L) : Set (U N)).Nonempty :=
      ⟨φ a, subset_affineSpan ℝ _ (mem_image_of_mem _ ha)⟩
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hne, ← AffineSubspace.map_span,
      AffineSubspace.map_direction, direction_affineSpan]
    rw [eq_top_iff]
    intro u _
    refine ⟨(e.symm u : V), (e.symm u).2, ?_⟩
    have hlin : φ.linear = eπ := by
      ext v; simp [φ]
    rw [hlin]
    simp only [eπ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hπ,
      LinearEquiv.apply_symm_apply]
  · rintro _ ⟨v, hv, rfl⟩; rw [hγφ v hv]; exact hv
  · intro v hv; exact mem_image_of_mem _ hv
  · intro y hy; exact hφγ y
  · intro v hv; exact hγφ v hv

/-- Non-vacuity of `modelSupports`: for each allowed `d` there are `N`, an affine copy `K` of
`S₃(D)` in `ℝ^N` with full affine hull, and an interior point. -/
theorem model_exists {d : ℕ} (h : Allowed 3 d) :
    ∃ (N : ℕ) (K : Set (U N)), affineSpan ℝ K = ⊤ ∧ AffIsoOn K (St 3 d) ∧
      (interior K).Nonempty := by
  have pkg := allowedPackage h
  have hne : (St 3 d).Nonempty := by
    obtain ⟨-, -, -, -, hk⟩ := Atlas.pivotAtlas h
    have : AnalyticContinuation.pivotParam (d := d) (0 : Fin 3) 0 ∈
        AnalyticContinuation.chart 3 d 0 :=
      (hk 0).2.1 ▸ mem_range_self _
    exact ⟨_, pkg.idem_subset_st this.1⟩
  obtain ⟨N, K, φ, rfl, hfull, hiso⟩ := exists_fullHull hne
  refine ⟨N, _, hfull, hiso, ?_⟩
  exact ((pkg.convex_st.affine_image φ).interior_nonempty_iff_affineSpan_eq_top).2 hfull

/-- The full statement is non-vacuous: its conclusions hold for an actual presentation. -/
example : ∃ (N : ℕ) (K : Set (U N)) (c : U N), affineSpan ℝ K = ⊤ ∧ AffIsoOn K (St 3 8) ∧
    c ∈ interior K ∧ Embedded ∞ (supportFamily K c) (2 * 8) := by
  have h : Allowed 3 8 := Or.inr ⟨rfl, rfl⟩
  obtain ⟨N, K, hfull, hiso, c, hc⟩ := model_exists h
  exact ⟨N, K, c, hfull, hiso, hc, (modelSupports 8 h N K hfull hiso c hc).2.2.2.2.2.1⟩

end ProjectiveFaces.Reverse
