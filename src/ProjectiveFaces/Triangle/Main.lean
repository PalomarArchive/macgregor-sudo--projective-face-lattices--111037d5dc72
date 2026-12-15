module

public import ProjectiveFaces.Triangle.Decomp

/-!
# Coordinates from a triangle (Lemma 4.1)

For a compact convex set `K` whose faces form a projective plane, a choice `h` of exposing
functionals and a triangle `e` of extreme points not on one line face, the lifted span `E_K`
decomposes as

  `E_K = ℝ(1, e₀) ⊕ ℝ(1, e₁) ⊕ ℝ(1, e₂) ⊕ X ⊕ Y ⊕ Z`,

with the coordinate along `(1, e k)` equal to the normalized exposing functional `a_k` of the
opposite side, and side spaces `X, Y, Z` (`sideSpace K h e 1, 0, 2`, in the paper's order
`L₁₃, L₂₃, L₁₂`) of dimension `d`, where `dim K = 3d + 2` (`triangleCoordinates`). The projection
`P_k` from `e k` onto the lifted span of the opposite side along `W_{e k}` keeps the two vertex
coordinates of that side and its side coordinate and sets the other three to zero
(`deletionMaps`). The decomposition is packaged as a linear equivalence
`E_K ≃ ℝ³ × X × Y × Z` (`triangleEquiv`), and `W_{e k} = ℝ(1, e k) ⊕` (the two side spaces through
`e k`) (`centreSpace_eq`).

Every point of `K` is a centre of projection by Proposition 3.5
(`ProjectiveFaces.AllCentres.smoothOnAllLines`), so no regularity hypothesis on the vertices is
needed.
-/

@[expose] public section

namespace ProjectiveFaces.Triangle

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Projection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- Triangles exist: two distinct line faces, their common point, and a further extreme point on
each. -/
theorem exists_triangle (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) :
    ∃ e : Fin 3 → V, IsTriangle K e := by
  have hA := hP.lineAxioms
  obtain ⟨L, L', hL, hL', hne⟩ := hP.2.2.2.2
  obtain ⟨hint, hpext⟩ := meet_spec hA hL hL' hne
  set p := meet L L'
  have hpL : p ∈ L := (hint.symm ▸ mem_singleton p : p ∈ L ∩ L').1
  have hpL' : p ∈ L' := (hint.symm ▸ mem_singleton p : p ∈ L ∩ L').2
  have other : ∀ M, IsLineFace K M → ∃ a ∈ M, a ∈ K.extremePoints ℝ ∧ a ≠ p := by
    intro M hM
    obtain ⟨a, b, -, ha, hb, -, haM, hbM, -, hab, -, -⟩ := hP.2.2.2.1 M hM
    by_cases hap : a = p
    · exact ⟨b, hbM, hb, fun hbp => hab (hap.trans hbp.symm)⟩
    · exact ⟨a, haM, ha, hap⟩
  obtain ⟨a, haL, ha, hap⟩ := other L hL
  obtain ⟨b, hbL', hb, hbp⟩ := other L' hL'
  refine ⟨![p, a, b], fun k => by fin_cases k <;> assumption, ?_⟩
  rintro ⟨M, hM, hall⟩
  have hpM : p ∈ M := hall 0
  have haM : a ∈ M := hall 1
  have hbM : b ∈ M := hall 2
  have e1 : M = L := hA.eq_of_mem hM hL hap.symm hpM hpL haM haL
  have e2 : M = L' := hA.eq_of_mem hM hL' hbp.symm hpM hpL' hbM hbL'
  exact hne (e1.symm.trans e2)

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {e : Fin 3 → V} (hT : IsTriangle K e)
include hK hcv hP hh hT

/-- **Lemma 4.1, coordinates.** For a triangle `e` (three extreme points not on one line face)
and normalized exposing functionals `a_k = vcoord K h e k` of the opposite sides:

* `a_k (1, e j) = δ_{jk}`; `a_k ≥ 0` on the cone `C`, vanishing there exactly on the cone over the
  side opposite `e k`; every `a_k` vanishes on every side space;
* the side spaces have dimension `d`, where `dim K = 3d + 2`;
* every `z ∈ E_K` is `∑ a_k(z) (1, e k) + ∑ σ_k(z)` with `σ_k(z) = sideCoord K h e k z` in the
  side space of the side opposite `e k`;
* this decomposition is unique: in `∑ c_j (1, e j) + ∑ s_j` with `s_j` in the side spaces, the
  coordinates are `c_k = a_k(…)` and `s_k = σ_k(…)`. -/
theorem triangleCoordinates :
    (∀ k j, vcoord K h e k (liftPt (e j)) = if j = k then 1 else 0) ∧
    (∀ k, ∀ z ∈ liftCone K, 0 ≤ vcoord K h e k z) ∧
    (∀ k z, z ∈ liftCone K ∧ vcoord K h e k z = 0 ↔ z ∈ liftCone (side K e k)) ∧
    (∀ k j, ∀ s ∈ sideSpace K h e j, vcoord K h e k s = 0) ∧
    (∃ d : ℕ, 1 ≤ d ∧ finrank ℝ (vectorSpan ℝ K) = 3 * d + 2 ∧
      ∀ k, finrank ℝ (sideSpace K h e k) = d) ∧
    (∀ z ∈ spanLift K, (∀ k, sideCoord K h e k z ∈ sideSpace K h e k) ∧
      z = ∑ k, vcoord K h e k z • liftPt (e k) + ∑ k, sideCoord K h e k z) ∧
    ∀ (c : Fin 3 → ℝ) (s : Fin 3 → ℝ × V), (∀ j, s j ∈ sideSpace K h e j) → ∀ k,
      vcoord K h e k (∑ j, c j • liftPt (e j) + ∑ j, s j) = c k ∧
      sideCoord K h e k (∑ j, c j • liftPt (e j) + ∑ j, s j) = s k := by
  refine ⟨fun k j => vcoord_vertex hK hcv hP hh hT k j,
    fun k z hz => vcoord_nonneg hK hcv hP hh hT k hz,
    fun k z => vcoord_eq_zero_iff hK hcv hP hh hT k z,
    fun k j s hs => vcoord_sideSpace hK hcv hP hh hT k j hs,
    finrank_sideSpace hK hcv hP hh hT, fun z hz => ?_,
    fun c s hs k => ⟨vcoord_decomp hK hcv hP hh hT c s hs k,
      sideCoord_decomp hK hcv hP hh hT c s hs k⟩⟩
  refine ⟨fun k => sideCoord_mem hK hcv hP hh hT k hz, ?_⟩
  obtain ⟨c, s, hs, rfl⟩ := exists_decomp hK hcv hP hh hT hz
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [vcoord_decomp hK hcv hP hh hT c s hs k]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [sideCoord_decomp hK hcv hP hh hT c s hs k]

/-- **Lemma 4.1, deletion maps.** The projection `P_k = deletion K h e k` from `e k` onto the
lifted span of the opposite side along `W_{e k}` (Remark 3.3) keeps the two vertex coordinates
and the side coordinate of that side and sets the other three coordinates to zero. It maps
`E_K` onto the lifted span of the side, fixes that span, kills `W_{e k}` and maps the cone `C`
onto the cone over the side. -/
theorem deletionMaps (k : Fin 3) :
    (∀ (c : Fin 3 → ℝ) (s : Fin 3 → ℝ × V), (∀ j, s j ∈ sideSpace K h e j) →
      deletion K h e k (∑ j, c j • liftPt (e j) + ∑ j, s j) =
        c (k + 1) • liftPt (e (k + 1)) + c (k + 2) • liftPt (e (k + 2)) + s k) ∧
    (∀ z ∈ spanLift K, deletion K h e k z =
      vcoord K h e (k + 1) z • liftPt (e (k + 1)) + vcoord K h e (k + 2) z • liftPt (e (k + 2)) +
        sideCoord K h e k z) ∧
    (∀ z ∈ spanLift K, deletion K h e k z ∈ spanLift (side K e k) ∧
      z - deletion K h e k z ∈ centreSpace K h (e k)) ∧
    (∀ b ∈ spanLift (side K e k), deletion K h e k b = b) ∧
    (∀ w ∈ centreSpace K h (e k), deletion K h e k w = 0) ∧
    deletion K h e k '' (liftCone K : Set (ℝ × V)) = liftCone (side K e k) := by
  obtain ⟨s1, s2, s3⟩ := deletion_spec hK hcv hP hh hT k
  obtain ⟨-, -, -, -, s5, -⟩ := ProjectiveFaces.AllCentres.allCentreProjection_spec hK hcv hP hh
    (hT.1 k) (side_isLineFace hK hcv hP hT k) (vertex_not_mem_side hK hcv hP hT k)
  refine ⟨fun c s hs => deletion_decomp hK hcv hP hh hT c s hs k, fun z _ => ?_, s1, s2, s3, s5⟩
  rw [sideCoord_apply]
  abel

/-- **The centre space at a vertex.** `W_{e k}` is spanned by `(1, e k)` and the side spaces of
the two sides through `e k`. -/
theorem centreSpace_eq (k : Fin 3) :
    centreSpace K h (e k) =
      Submodule.span ℝ {liftPt (e k)} ⊔ sideSpace K h e (k + 1) ⊔ sideSpace K h e (k + 2) := by
  apply le_antisymm
  · intro w hw
    have hwK : w ∈ spanLift K := (mem_centreSpace.1 hw).1
    obtain ⟨-, -, -, -, -, hdec, -⟩ := triangleCoordinates hK hcv hP hh hT
    obtain ⟨hmem, hw'⟩ := hdec w hwK
    have h1 : vcoord K h e (k + 1) w = 0 :=
      vcoord_centreSpace hK hcv hP hh hT (fin3_succ_ne k) hw
    have h2 : vcoord K h e (k + 2) w = 0 :=
      vcoord_centreSpace hK hcv hP hh hT (fin3_succ_succ_ne k) hw
    have h3 : sideCoord K h e k w = 0 := by
      rw [sideCoord_apply, (deletion_spec hK hcv hP hh hT k).2.2 w hw, h1, h2]
      simp
    rw [hw', sum_fin3_rot k, sum_fin3_rot k, h1, h2, h3]
    simp only [zero_smul, add_zero, zero_add]
    refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hmem _))
    · exact Submodule.mem_sup_right (hmem _)
  · refine sup_le (sup_le ?_ (sideSpace_le_centreSpace hK hcv hP hh hT (fin3_succ_ne k)))
      (sideSpace_le_centreSpace hK hcv hP hh hT (fin3_succ_succ_ne k))
    rw [Submodule.span_singleton_le_iff_mem, mem_centreSpace]
    refine ⟨Submodule.subset_span (mem_image_of_mem _ (hT.1 k).1), fun G hG hkG => ?_⟩
    exact (((hh G hG).2 _).2 (liftPt_mem_liftCone hkG)).2

omit hh in
/-- The vertices and the side spaces lie in `E_K`. -/
theorem mem_spanLift_of_decomp (c : Fin 3 → ℝ) (s : Fin 3 → ℝ × V)
    (hs : ∀ j, s j ∈ sideSpace K h e j) : ∑ j, c j • liftPt (e j) + ∑ j, s j ∈ spanLift K := by
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_image_of_mem _ (hT.1 j).1))) (Submodule.sum_mem _ fun j _ => ?_)
  exact Submodule.span_mono (image_mono (lf_subset (side_isLineFace hK hcv hP hT j)))
    (mem_sideSpace_iff.1 (hs j)).1

end Plane

set_option backward.proofsInPublic true in
/-- **Lemma 4.1 as a linear equivalence.** `E_K ≃ ℝ³ × X × Y × Z`, with `X, Y, Z` the side spaces
of `L₁₃, L₂₃, L₁₂` (`sideSpace K h e 1, 0, 2`). The forward map sends `z` to its vertex
coordinates `(a₀ z, a₁ z, a₂ z)` and its three side coordinates; the inverse sends
`(c, x, y, w)` to `∑ c_k (1, e k) + x + y + w`. -/
noncomputable def triangleEquiv (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {e : Fin 3 → V}
    (hT : IsTriangle K e) :
    spanLift K ≃ₗ[ℝ]
      (Fin 3 → ℝ) × sideSpace K h e 1 × sideSpace K h e 0 × sideSpace K h e 2 where
  toFun z := (fun k => vcoord K h e k z,
    ⟨sideCoord K h e 1 z, sideCoord_mem hK hcv hP hh hT 1 z.2⟩,
    ⟨sideCoord K h e 0 z, sideCoord_mem hK hcv hP hh hT 0 z.2⟩,
    ⟨sideCoord K h e 2 z, sideCoord_mem hK hcv hP hh hT 2 z.2⟩)
  map_add' z w := by
    ext <;> simp
  map_smul' c z := by
    ext <;> simp
  invFun p := ⟨∑ k, p.1 k • liftPt (e k) + ∑ k, (![(p.2.2.1 : ℝ × V), p.2.1, p.2.2.2] k),
    mem_spanLift_of_decomp hK hcv hP hT p.1 _ (fun j => by
      fin_cases j
      · exact p.2.2.1.2
      · exact p.2.1.2
      · exact p.2.2.2.2)⟩
  left_inv z := by
    obtain ⟨-, -, -, -, -, hdec, -⟩ := triangleCoordinates hK hcv hP hh hT
    apply Subtype.ext
    simp only
    conv_rhs => rw [(hdec z z.2).2]
    congr 1
  right_inv p := by
    obtain ⟨-, -, -, -, -, -, huniq⟩ := triangleCoordinates hK hcv hP hh hT
    have hs : ∀ j, (![(p.2.2.1 : ℝ × V), p.2.1, p.2.2.2] j) ∈ sideSpace K h e j := fun j => by
      fin_cases j
      · exact p.2.2.1.2
      · exact p.2.1.2
      · exact p.2.2.2.2
    obtain ⟨c, x, y, w⟩ := p
    refine Prod.ext (funext fun k => (huniq c _ hs k).1) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact Subtype.ext (huniq c _ hs 1).2
    · exact Subtype.ext (huniq c _ hs 0).2
    · exact Subtype.ext (huniq c _ hs 2).2

end ProjectiveFaces.Triangle
