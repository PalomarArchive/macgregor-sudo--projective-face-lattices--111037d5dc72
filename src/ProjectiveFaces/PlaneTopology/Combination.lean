module

public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Affine combinations used in the dimension count

Linear-algebra facts used to place a simplex in a moving line face:

* a convex combination with strictly positive weights of two or more distinct points of a convex
  set is not an extreme point (`not_mem_extremePoints_of_sum`);
* barycentric coordinates with respect to an affinely independent family are unique
  (`eq_of_affineIndependent_sum`);
* if a linear map `P` keeps `d + 2` points of a set `L` of affine dimension `d + 1` affinely
  independent, then `P` is injective on the direction of `L` (`eq_zero_of_affineIndependent_comp`);
* such a map exists for a given affinely independent family (`exists_proj`).
-/

@[expose] public section

namespace ProjectiveFaces.PlaneTopology

open Set Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A convex combination with strictly positive weights of points of a convex set, two of which
differ, is not an extreme point of the set. -/
theorem not_mem_extremePoints_of_sum {ι : Type*} [Fintype ι] {A : Set V} (hA : Convex ℝ A)
    {w : ι → V} (hw : ∀ i, w i ∈ A) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (hs : ∑ i, c i = 1)
    {i j : ι} (hij : w i ≠ w j) : ∑ k, c k • w k ∉ A.extremePoints ℝ := by
  classical
  intro hx
  set x := ∑ k, c k • w k with hxdef
  have hconv : Convex ℝ (A \ {x}) := (hA.mem_extremePoints_iff_convex_sdiff.mp hx).2
  set S := Finset.univ.filter (fun k => w k ≠ x) with hSdef
  have hmemS : ∀ k, k ∈ S ↔ w k ≠ x := fun k => by simp [hSdef]
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hi : w i = x := by
      by_contra hne
      have : i ∈ S := (hmemS i).mpr hne
      simp [h] at this
    have hj : w j = x := by
      by_contra hne
      have : j ∈ S := (hmemS j).mpr hne
      simp [h] at this
    exact hij (hi.trans hj.symm)
  have hpos : 0 < ∑ k ∈ S, c k := Finset.sum_pos (fun k _ => hc k) hSne
  have h1 : ∑ k, c k • (w k - x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul, hxdef, sub_self]
  have hzero : ∑ k ∈ S, c k • (w k - x) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ S) ?_]
    · exact h1
    · intro k _ hk
      have : w k = x := by
        by_contra hne
        exact hk ((hmemS k).mpr hne)
      simp [this]
  have hsum : ∑ k ∈ S, c k • w k = (∑ k ∈ S, c k) • x := by
    have := hzero
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at this
    exact sub_eq_zero.mp this
  have hcm : S.centerMass c w = x := by
    rw [Finset.centerMass, hsum, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hmem := hconv.centerMass_mem (fun k _ => (hc k).le) hpos
    (fun k hk => ⟨hw k, (hmemS k).mp hk⟩)
  rw [hcm] at hmem
  exact hmem.2 rfl

/-- Barycentric coordinates with respect to an affinely independent family are unique. -/
theorem eq_of_affineIndependent_sum {ι : Type*} [Fintype ι] {w : ι → V}
    (hw : AffineIndependent ℝ w) {a b : ι → ℝ} (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1)
    (h : ∑ i, a i • w i = ∑ i, b i • w i) : a = b := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hw
  apply hw a b ha hb
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ha,
    Finset.affineCombination_eq_linear_combination _ _ _ hb]
  exact h

variable [FiniteDimensional ℝ V]

/-- If a linear map `P` keeps `d + 2` points of a set `L` of affine dimension `d + 1` affinely
independent, then `P` is injective on the direction of `L`. -/
theorem eq_zero_of_affineIndependent_comp {d : ℕ} {L : Set V}
    (hL : finrank ℝ (vectorSpan ℝ L) = d + 1) {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (P : V →ₗ[ℝ] W) {w : Fin (d + 2) → V} (hw : ∀ i, w i ∈ L)
    (hind : AffineIndependent ℝ (P ∘ w)) {v : V} (hv : v ∈ vectorSpan ℝ L) (hPv : P v = 0) :
    v = 0 := by
  have hind' : AffineIndependent ℝ w := AffineIndependent.of_comp P.toAffineMap hind
  have hsub : vectorSpan ℝ (range w) ≤ vectorSpan ℝ L :=
    vectorSpan_mono ℝ (range_subset_iff.mpr hw)
  have hr : finrank ℝ (vectorSpan ℝ (range w)) = d + 1 := hind'.finrank_vectorSpan (by simp)
  have heq : vectorSpan ℝ (range w) = vectorSpan ℝ L :=
    Submodule.eq_of_le_of_finrank_eq hsub (by rw [hr, hL])
  have hr2 : finrank ℝ (vectorSpan ℝ (range (P ∘ w))) = d + 1 :=
    hind.finrank_vectorSpan (by simp)
  have hmap : (vectorSpan ℝ L).map P = vectorSpan ℝ (range (P ∘ w)) := by
    rw [← heq, range_comp]
    have := AffineMap.map_vectorSpan (k := ℝ) (f := P.toAffineMap) (s := range w)
    simpa using this
  have key := LinearMap.finrank_range_add_finrank_ker (P.domRestrict (vectorSpan ℝ L))
  rw [LinearMap.range_domRestrict, hmap, hr2, hL] at key
  have hker : LinearMap.ker (P.domRestrict (vectorSpan ℝ L)) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hmem : (⟨v, hv⟩ : vectorSpan ℝ L) ∈ LinearMap.ker (P.domRestrict (vectorSpan ℝ L)) := by
    simp [hPv]
  rw [hker] at hmem
  simpa using hmem

/-- For `d + 2` affinely independent points of a set of affine dimension `d + 1` there is a
linear map to `ℝ^{d+1}` keeping them affinely independent. -/
theorem exists_proj {d : ℕ} {B : Set V} (hBd : finrank ℝ (vectorSpan ℝ B) = d + 1)
    {z : Fin (d + 2) → V} (hz : AffineIndependent ℝ z) (hzB : ∀ i, z i ∈ B) :
    ∃ P : V →ₗ[ℝ] (Fin (d + 1) → ℝ), AffineIndependent ℝ (P ∘ z) := by
  set W := vectorSpan ℝ B
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  let e : W ≃ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hBd, Module.finrank_fin_fun])
  refine ⟨e.toLinearMap ∘ₗ g, ?_⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin (d + 2))] at hz ⊢
  have hmem : ∀ i, z i -ᵥ z 0 ∈ W := fun i => vsub_mem_vectorSpan ℝ (hzB i) (hzB 0)
  have hgW : ∀ v (hv : v ∈ W), g v = ⟨v, hv⟩ := by
    intro v hv
    have := LinearMap.congr_fun hg ⟨v, hv⟩
    simpa using this
  have hli := hz.map (f := e.toLinearMap ∘ₗ g) ?_
  · convert hli using 1
    ext1 i
    simp [Function.comp, vsub_eq_sub, map_sub]
  · rw [Submodule.disjoint_def]
    intro v hv hker
    have hvW : v ∈ W := by
      refine Submodule.span_le.mpr ?_ hv
      rintro _ ⟨i, rfl⟩
      exact hmem i
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hgW v hvW] at hker
    have := e.map_eq_zero_iff.mp hker
    simpa using congrArg Subtype.val this

end ProjectiveFaces.PlaneTopology
