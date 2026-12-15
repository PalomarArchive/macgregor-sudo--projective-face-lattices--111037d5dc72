module

public import ProjectiveFaces.Topology.BrouwerAdapter
public import ProjectiveFaces.Topology.LocalTopology

/-!
# Invariance of domain and invariance of dimension for finite-dimensional real normed spaces

The adapted proof (Kai Lam's invariance of domain, with harfe's Brouwer fixed-point theorem) is
stated for a single finite-dimensional real inner product space.  This file transports it along
continuous linear equivalences to arbitrary finite-dimensional real normed spaces.

* `openInEqualDim`: a continuous injective map from an open subset of one finite-dimensional real
  normed space into another of the same dimension has open image and is an open embedding
  (Brouwer's invariance of domain; L. E. J. Brouwer, *Beweis der Invarianz des n-dimensionalen
  Gebiets*, Math. Ann. 71 (1912), 305–313).
* `chartDimLe`: a nonempty open subset of `E` admits no continuous injection into `F` unless
  `finrank E ≤ finrank F`.
* `chartDimEq`: homeomorphic nonempty open subsets force equal dimension (invariance of dimension;
  Brouwer, *Beweis der Invarianz der Dimensionenzahl*, Math. Ann. 70 (1911), 161–165).
-/

@[expose] public section

namespace ProjectiveFaces.Topology

open Module

section Transport

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A fixed continuous linear identification of `E` with the Euclidean space of its dimension. -/
noncomputable def euclid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

/-- Invariance of domain for maps into a space of the same finite dimension: the image of an open
set under a continuous map injective on it is open. -/
theorem isOpen_image_of_finrank_eq (hdim : finrank ℝ E = finrank ℝ F) {U : Set E}
    (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) (hinj : Set.InjOn f U) :
    IsOpen (f '' U) := by
  set n := finrank ℝ E
  let φ : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := euclid E
  let ψ : F ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hdim])
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => ψ (f (φ.symm x))
  have hφU : IsOpen (φ '' U) := φ.toHomeomorph.isOpenMap U hU
  have hpre : φ '' U = φ.symm ⁻¹' U := φ.toEquiv.image_eq_preimage_symm U
  have hg : ContinuousOn g (φ '' U) := by
    refine ψ.continuous.comp_continuousOn (hf.comp φ.symm.continuous.continuousOn ?_)
    intro x hx
    rw [hpre] at hx
    exact hx
  have hginj : Set.InjOn g (φ '' U) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    simp only [g, ContinuousLinearEquiv.symm_apply_apply] at hxy
    rw [hinj hx hy (ψ.injective hxy)]
  have himg : IsOpen (g '' (φ '' U)) :=
    isOpen_image_of_continuousOn_injOn g _ hφU hg hginj
  have heq : f '' U = ψ.symm '' (g '' (φ '' U)) := by
    ext y
    simp only [Set.mem_image, g]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ψ (f x), ⟨φ x, ⟨x, hx, rfl⟩, by simp⟩, by simp⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp⟩
  rw [heq]
  exact ψ.symm.toHomeomorph.isOpenMap _ himg

end Transport

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Invariance of domain** (Brouwer 1912), for an open subset `U` of a finite-dimensional real
normed space `E` and a target `F` of the same finite dimension.  A map `f` continuous and injective
on `U` has open image `f '' U`, and its restriction `U → F` is an open embedding. -/
theorem openInEqualDim (hdim : finrank ℝ E = finrank ℝ F) {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContinuousOn f U) (hinj : Set.InjOn f U) :
    IsOpen (f '' U) ∧ Topology.IsOpenEmbedding (U.domRestrict f) := by
  refine ⟨isOpen_image_of_finrank_eq hdim hU hf hinj, ?_⟩
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp hf) ?_ ?_
  · intro x y hxy
    exact Subtype.ext (hinj x.2 y.2 hxy)
  · intro V hV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
    have hsub : U.domRestrict f '' (Subtype.val ⁻¹' W) = f '' (W ∩ U) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨hx, x.2⟩, rfl⟩
      · rintro ⟨x, ⟨hxW, hxU⟩, rfl⟩
        exact ⟨⟨x, hxU⟩, hxW, rfl⟩
    rw [hsub]
    exact isOpen_image_of_finrank_eq hdim (hW.inter hU) (hf.mono Set.inter_subset_right)
      (hinj.mono Set.inter_subset_right)

/-- **Invariance of domain, subtype form.** A continuous injective map from an open subset `U` of `E`
(as a subspace) into a space `F` of the same finite dimension has open range and is an open
embedding. -/
theorem openInEqualDim_range (hdim : finrank ℝ E = finrank ℝ F) {U : Set E} (hU : IsOpen U)
    {f : U → F} (hf : Continuous f) (hinj : Function.Injective f) :
    IsOpen (Set.range f) ∧ Topology.IsOpenEmbedding f := by
  classical
  let g : E → F := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else 0
  have hgf : U.domRestrict g = f := by
    funext x
    change (if hx : (x : E) ∈ U then f ⟨x, hx⟩ else 0) = _
    rw [dite_eq_left x.2]
  have hg : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict, hgf]
    exact hf
  have hginj : Set.InjOn g U := by
    intro x hx y hy hxy
    have h1 : U.domRestrict g ⟨x, hx⟩ = U.domRestrict g ⟨y, hy⟩ := hxy
    rw [hgf] at h1
    exact congrArg Subtype.val (hinj h1)
  obtain ⟨hopen, hemb⟩ := openInEqualDim hdim hU hg hginj
  have hrange : Set.range f = g '' U := by
    rw [← hgf]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [hgf] at hemb
  exact ⟨hrange ▸ hopen, hemb⟩

/-- **No continuous injection lowers dimension.** If a map `f : E → F` is continuous and injective
on a nonempty open subset of `E`, then `finrank ℝ E ≤ finrank ℝ F`.  Equivalently, for `m < n` no
nonempty open subset of `ℝⁿ` injects continuously into `ℝᵐ` (Brouwer 1911). -/
theorem chartDimLe {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) {f : E → F}
    (hf : ContinuousOn f U) (hinj : Set.InjOn f U) : finrank ℝ E ≤ finrank ℝ F := by
  obtain ⟨u, hu, hiu⟩ := exists_continuous_injective_into_open hU hne
  let φ := euclid E
  let ψ := euclid F
  let g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    fun x => ψ (f (u (φ.symm x)))
  have hg : Continuous g :=
    ψ.continuous.comp ((continuousOn_iff_continuous_domRestrict.mp hf).comp
      (hu.comp φ.symm.continuous))
  have hginj : Function.Injective g := by
    intro x y hxy
    have h1 : f (u (φ.symm x)) = f (u (φ.symm y)) := ψ.injective hxy
    have h2 := hinj (u (φ.symm x)).2 (u (φ.symm y)).2 h1
    exact φ.symm.injective (hiu (Subtype.ext h2))
  have := dim_le_of_injective_continuous g hg hginj
  simpa [finrank_euclideanSpace_fin] using this

/-- **Invariance of dimension** (Brouwer 1911). Homeomorphic nonempty open subsets of
finite-dimensional real normed spaces `E` and `F` force `finrank ℝ E = finrank ℝ F`. -/
theorem chartDimEq {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hneU : U.Nonempty) (e : U ≃ₜ V) : finrank ℝ E = finrank ℝ F := by
  have hneV : V.Nonempty := by
    obtain ⟨x, hx⟩ := hneU
    exact ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2⟩
  classical
  -- extend `e` and its inverse by an arbitrary value outside the domains
  obtain ⟨x0, hx0⟩ := hneU
  obtain ⟨y0, hy0⟩ := hneV
  let f : E → F := fun x => if hx : x ∈ U then (e ⟨x, hx⟩ : F) else y0
  let g : F → E := fun y => if hy : y ∈ V then (e.symm ⟨y, hy⟩ : E) else x0
  have hf : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict f = fun x : U => (e x : F) := by
      funext x
      change (if hx : (x : E) ∈ U then (e ⟨x, hx⟩ : F) else y0) = _
      rw [dite_eq_left x.2]
    rw [this]
    exact continuous_subtype_val.comp e.continuous
  have hg : ContinuousOn g V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : V.domRestrict g = fun y : V => (e.symm y : E) := by
      funext y
      change (if hy : (y : F) ∈ V then (e.symm ⟨y, hy⟩ : E) else x0) = _
      rw [dite_eq_left y.2]
    rw [this]
    exact continuous_subtype_val.comp e.symm.continuous
  have hfi : Set.InjOn f U := by
    intro x hx y hy hxy
    simp only [f, hx, hy, dite_true] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  have hgi : Set.InjOn g V := by
    intro x hx y hy hxy
    simp only [g, hx, hy, dite_true] at hxy
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hxy))
  exact le_antisymm (chartDimLe hU ⟨x0, hx0⟩ hf hfi) (chartDimLe hV ⟨y0, hy0⟩ hg hgi)

end ProjectiveFaces.Topology
