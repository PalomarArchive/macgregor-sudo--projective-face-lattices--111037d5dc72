module

public import ProjectiveFaces.Graph.Chart

/-!
# Tangent space, normal quotient, ambient graph map and re-centring

For a local graph `s ↦ p + A⁻¹ (s, f s)` of `M` at `p`:

* `tangent`: the tangent space `A⁻¹(ℝ^m × 0)`, which is the image of the derivative of the
  parametrization at `0`, is the same for every `C¹` local graph of `M` at `p`;
* `normalQuot`: `k ↦ [A⁻¹(0, k)]` is a linear isomorphism of `ℝ^b` onto the quotient of the
  ambient space by the tangent space, and under a change of chart it is transformed by the
  isomorphism `S` of `graphChangeFirst`; `secondFormIntrinsic`: the second fundamental form with
  values in this quotient does not depend on the chart;
* `ambientGraph`: the map `(s, k) ↦ p + A⁻¹ (s, f s + k)` is a `C^j` diffeomorphism of `Ω × ℝ^b`
  onto an open set of the ambient space, with explicit `C^j` inverse, and it restricts to the
  `C^j` parametrization of `M` near `p`;
* `recentre`: the graph over the same tangent plane re-expanded at a nearby point `q = φ(a)` of `M`,
  `f_a(s) = f(a + s) - f(a) - Df(a) s` after the shear `(s, k) ↦ (s, k - Df(a) s)`, is again a
  `C^j` local graph, and `(a, s) ↦ f_a(s)` is jointly `C^n` for `n + 1 ≤ j`;
* `embeddedDimEq`: a nonempty embedded submanifold has a single dimension.
-/

@[expose] public section

namespace ProjectiveFaces.Graph

open Filter ProjectiveFacesTargets
open scoped _root_.Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Tangent space -/

/-- The tangent space `A⁻¹(ℝ^m × 0)` of a chart. -/
def graphTangent {m b : ℕ} (A : X ≃L[ℝ] U m × U b) : Submodule ℝ X :=
  LinearMap.range (((A.symm : (U m × U b) →L[ℝ] X).comp
    (ContinuousLinearMap.inl ℝ (U m) (U b)) : U m →L[ℝ] X) : U m →ₗ[ℝ] X)

theorem mem_graphTangent {m b : ℕ} (A : X ≃L[ℝ] U m × U b) (x : X) :
    x ∈ graphTangent A ↔ ∃ s, A.symm (s, 0) = x := by
  simp [graphTangent]

section Tangent

variable {j : WithTop ℕ∞} {M : Set X} {p : X} {m b m' b' : ℕ}
  {A : X ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set X}
  {A' : X ≃L[ℝ] U m' × U b'} {Ω' : Set (U m')} {f' : U m' → U b'} {W' : Set X}

/-- The derivative of the parametrization at `0` is `s ↦ A⁻¹(s, 0)`. -/
theorem hasFDerivAt_graphParam (hj : 1 ≤ j) (h : IsGraphAt j M p A Ω f W) :
    HasFDerivAt (graphParam p A f)
      ((A.symm : (U m × U b) →L[ℝ] X).comp (ContinuousLinearMap.inl ℝ (U m) (U b))) 0 := by
  have hfd : HasFDerivAt f (0 : U m →L[ℝ] U b) 0 := by
    rw [← h.2.2.2.2.1]
    exact ((IsGraphAt.contDiffAt h h.2.1).differentiableAt
      (zero_lt_one.trans_le hj).ne').hasFDerivAt
  have h1 := (A.symm.hasFDerivAt.comp (0 : U m) ((hasFDerivAt_id (0 : U m)).prodMk hfd)).const_add p
  exact h1.congr_fderiv (ContinuousLinearMap.ext fun s => by simp)

/-- The tangent space is the range of the derivative of the parametrization. -/
theorem range_fderiv_graphParam (hj : 1 ≤ j) (h : IsGraphAt j M p A Ω f W) :
    LinearMap.range (fderiv ℝ (graphParam p A f) 0 : U m →ₗ[ℝ] X) = graphTangent A := by
  rw [(hasFDerivAt_graphParam hj h).fderiv]; rfl

/-- **The tangent space does not depend on the chart.** Two `C^j` (`j ≥ 1`) local graphs of the
same set at the same point have the same tangent space. -/
theorem tangent (hj : 1 ≤ j) (h : IsGraphAt j M p A Ω f W) (h' : IsGraphAt j M p A' Ω' f' W') :
    graphTangent A = graphTangent A' := by
  obtain ⟨rfl, rfl⟩ := graphDimEq ⟨A, Ω, W, h⟩ ⟨A', Ω', W', h'⟩
  have le : ∀ {A A' : X ≃L[ℝ] U m × U b} {Ω Ω' : Set (U m)} {f f' : U m → U b} {W W' : Set X},
      IsGraphAt j M p A Ω f W → IsGraphAt j M p A' Ω' f' W' →
        graphTangent A ≤ graphTangent A' := by
    intro A A' Ω Ω' f f' W W' h h'
    obtain ⟨P, -, -, -, -, -, -, hT, -⟩ := graphChangeFirst hj h h'
    intro x hx
    rw [mem_graphTangent] at hx ⊢
    obtain ⟨s, rfl⟩ := hx
    exact ⟨P s, (hT s).symm⟩
  exact le_antisymm (le h h') (le h' h)

end Tangent

/-! ### Normal quotient -/

section Normal

variable {m b : ℕ}

/-- The map `k ↦ [A⁻¹(0, k)]` into the quotient by the tangent space. -/
noncomputable def normalMap (A : X ≃L[ℝ] U m × U b) : U b →ₗ[ℝ] X ⧸ graphTangent A :=
  (graphTangent A).mkQ ∘ₗ (((A.symm : (U m × U b) →L[ℝ] X).comp
    (ContinuousLinearMap.inr ℝ (U m) (U b)) : U b →L[ℝ] X) : U b →ₗ[ℝ] X)

theorem normalMap_apply (A : X ≃L[ℝ] U m × U b) (k : U b) :
    normalMap A k = Submodule.Quotient.mk (A.symm (0, k)) := rfl

theorem normalMap_bijective (A : X ≃L[ℝ] U m × U b) : Function.Bijective (normalMap A) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro k hk
    rw [normalMap_apply, Submodule.Quotient.mk_eq_zero, mem_graphTangent] at hk
    obtain ⟨s, hs⟩ := hk
    have := congrArg A hs
    simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.mk.injEq] at this
    exact this.2.symm
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H x =>
      refine ⟨(A x).2, ?_⟩
      rw [normalMap_apply, Submodule.Quotient.eq, mem_graphTangent]
      refine ⟨-(A x).1, ?_⟩
      apply A.injective
      simp only [ContinuousLinearEquiv.apply_symm_apply, map_sub]
      ext <;> simp

/-- **Normal quotient.** `k ↦ [A⁻¹(0, k)]` is a linear isomorphism of `ℝ^b` onto the quotient of
the ambient space by the tangent space; in particular that quotient has dimension `b`. -/
theorem normalQuot (A : X ≃L[ℝ] U m × U b) :
    ∃ ν : U b ≃ₗ[ℝ] X ⧸ graphTangent A, (∀ k, ν k = Submodule.Quotient.mk (A.symm (0, k))) ∧
      Module.finrank ℝ (X ⧸ graphTangent A) = b := by
  let ν := LinearEquiv.ofBijective (normalMap A) (normalMap_bijective A)
  refine ⟨ν, fun k => rfl, ?_⟩
  rw [← ν.finrank_eq, Module.finrank_fin_fun]

variable {j : WithTop ℕ∞} {M : Set X} {p : X}
  {A : X ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set X}
  {A' : X ≃L[ℝ] U m × U b} {Ω' : Set (U m)} {f' : U m → U b} {W' : Set X}

/-- **The second fundamental form with values in the normal quotient is intrinsic.** For two
`C^j` (`j ≥ 2`) local graphs at `p`, with `P` relating their tangent coordinates
(`A⁻¹(u, 0) = A'⁻¹(P u, 0)`), the classes of `A'⁻¹(0, D²f'(0)(P u, P v))` and
`A⁻¹(0, D²f(0)(u, v))` in the quotient by the (common) tangent space coincide. -/
theorem secondFormIntrinsic (hj : 2 ≤ j) (h : IsGraphAt j M p A Ω f W)
    (h' : IsGraphAt j M p A' Ω' f' W') :
    ∃ P : U m ≃L[ℝ] U m, (∀ u, A.symm (u, 0) = A'.symm (P u, 0)) ∧
      ∀ u v, (Submodule.Quotient.mk (A'.symm (0, secondDeriv f' (P u) (P v))) :
          X ⧸ graphTangent A') = Submodule.Quotient.mk (A.symm (0, secondDeriv f u v)) := by
  obtain ⟨P, S, -, -, -, -, -, hT, hN, H⟩ := graphChangeIsGraph hj h h'
  refine ⟨P, hT, fun u v => ?_⟩
  rw [H]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨s, hs⟩ := hN (secondDeriv f u v)
  rw [hs, Submodule.Quotient.eq, mem_graphTangent]
  refine ⟨-s, ?_⟩
  rw [← map_sub]
  apply A'.injective
  simp

end Normal

/-! ### The ambient graph map -/

section AmbientGraph

variable {j : WithTop ℕ∞} {M : Set X} {p : X} {m b : ℕ}
  {A : X ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set X}

/-- The ambient graph map `(s, k) ↦ p + A⁻¹ (s, f s + k)`. -/
def ambientMap (p : X) (A : X ≃L[ℝ] U m × U b) (f : U m → U b) : U m × U b → X :=
  fun z => p + A.symm (z.1, f z.1 + z.2)

/-- Its inverse `x ↦ (s, k - f s)` where `(s, k) = A (x - p)`. -/
def ambientInv (p : X) (A : X ≃L[ℝ] U m × U b) (f : U m → U b) : X → U m × U b :=
  fun x => ((A (x - p)).1, (A (x - p)).2 - f (A (x - p)).1)

/-- **The ambient graph map.** For a `C^j` local graph, `(s, k) ↦ p + A⁻¹ (s, f s + k)` is a `C^j`
map from `Ω × ℝ^b` onto the open set `{x | (A (x - p))₁ ∈ Ω}`, with `C^j` inverse
`x ↦ (s, k - f s)`; at `k = 0` it is the parametrization of the graph, which is therefore `C^j`. -/
theorem ambientGraph (h : IsGraphAt j M p A Ω f W) :
    ContDiffOn ℝ j (ambientMap p A f) (Ω ×ˢ Set.univ) ∧
      ContDiffOn ℝ j (ambientInv p A f) (graphCoord p A ⁻¹' Ω) ∧
      IsOpen (graphCoord p A ⁻¹' Ω) ∧
      Set.MapsTo (ambientMap p A f) (Ω ×ˢ Set.univ) (graphCoord p A ⁻¹' Ω) ∧
      Set.MapsTo (ambientInv p A f) (graphCoord p A ⁻¹' Ω) (Ω ×ˢ Set.univ) ∧
      (∀ z, ambientInv p A f (ambientMap p A f z) = z) ∧
      (∀ x, ambientMap p A f (ambientInv p A f x) = x) ∧
      (∀ s, ambientMap p A f (s, 0) = graphParam p A f s) ∧
      ContDiffOn ℝ j (graphParam p A f) Ω := by
  have hf : ContDiffOn ℝ j f Ω := h.2.2.1
  have hcoordC : ContDiff ℝ j (graphCoord p A) := by
    unfold graphCoord
    exact (ContinuousLinearMap.fst ℝ _ _).contDiff.comp
      ((A : X →L[ℝ] U m × U b).contDiff.comp (contDiff_id.sub contDiff_const))
  have hinvf : ∀ x, ambientInv p A f x = ((A (x - p)).1, (A (x - p)).2 - f (A (x - p)).1) :=
    fun x => rfl
  refine ⟨?_, ?_, h.1.preimage (continuous_graphCoord p A), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ambientMap
    refine contDiffOn_const.add (A.symm.contDiff.comp_contDiffOn ?_)
    refine contDiffOn_fst.prodMk ((hf.comp contDiffOn_fst ?_).add contDiffOn_snd)
    intro z hz; exact hz.1
  · unfold ambientInv
    have hA : ContDiff ℝ j (fun x => A (x - p)) :=
      (A : X →L[ℝ] U m × U b).contDiff.comp (contDiff_id.sub contDiff_const)
    refine (contDiff_fst.comp hA).contDiffOn.prodMk ((contDiff_snd.comp hA).contDiffOn.sub ?_)
    exact hf.comp hcoordC.contDiffOn (fun x hx => hx)
  · intro z hz
    simp [ambientMap, graphCoord, hz.1]
  · intro x hx
    exact ⟨hx, Set.mem_univ _⟩
  · intro z
    simp [ambientMap, ambientInv]
  · intro x
    simp only [ambientMap, ambientInv, Prod.mk.eta,
      ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  · intro s
    simp [ambientMap, graphParam]
  · unfold graphParam
    exact contDiffOn_const.add (A.symm.contDiff.comp_contDiffOn (contDiffOn_id.prodMk hf))

end AmbientGraph

/-! ### Re-centring at a nearby point -/

section Recentre

variable {m b : ℕ}

/-- The shear `(s, k) ↦ (s, k - L s)` of `ℝ^m × ℝ^b`. -/
noncomputable def shearEquiv (L : U m →L[ℝ] U b) : (U m × U b) ≃L[ℝ] (U m × U b) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _ - L.comp (ContinuousLinearMap.fst ℝ _ _)))
    ((ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _ + L.comp (ContinuousLinearMap.fst ℝ _ _)))
    (fun z => by simp) (fun z => by simp)

theorem shearEquiv_symm_apply (L : U m →L[ℝ] U b) (s : U m) (k : U b) :
    (shearEquiv L).symm (s, k) = (s, k + L s) := rfl

variable {j : WithTop ℕ∞} {M : Set X} {p : X}
  {A : X ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set X}

/-- **Re-centring a local graph.** If `f` is a `C^j` (`j ≥ 1`) local graph of `M` at `p` and
`a ∈ Ω`, then at the nearby point `q = p + A⁻¹(a, f a)` of `M` the set `M` is the graph of
`f_a(s) = f(a + s) - f(a) - Df(a) s` over the same tangent plane, after the shear
`(s, k) ↦ (s, k - Df(a) s)`, on the translated domain and the same window. -/
theorem recentre (hj : 1 ≤ j) (h : IsGraphAt j M p A Ω f W) {a : U m} (ha : a ∈ Ω) :
    IsGraphAt j M (graphParam p A f a) (A.trans (shearEquiv (fderiv ℝ f a)))
      ((fun s => a + s) ⁻¹' Ω) (fun s => f (a + s) - f a - fderiv ℝ f a s) W := by
  obtain ⟨hΩ, h0, hf, hf0, hDf, hW, hpW, hMW⟩ := id h
  set L := fderiv ℝ f a
  have hfa : HasFDerivAt f L a :=
    ((IsGraphAt.contDiffAt h ha).differentiableAt (zero_lt_one.trans_le hj).ne').hasFDerivAt
  have key : ∀ s, graphParam p A f a + (A.trans (shearEquiv L)).symm (s, f (a + s) - f a - L s) =
      p + A.symm (a + s, f (a + s)) := by
    intro s
    rw [ContinuousLinearEquiv.symm_trans_apply, shearEquiv_symm_apply, graphParam, add_assoc,
      ← map_add]
    congr 2
    ext <;> simp
  refine ⟨hΩ.preimage (continuous_const.add continuous_id), by simpa using ha, ?_, by simp,
    ?_, hW, (IsGraphAt.param_mem h ha).2, ?_⟩
  · refine ((hf.comp (contDiffOn_const.add contDiffOn_id) (fun s hs => hs)).sub
      contDiffOn_const).sub L.contDiff.contDiffOn
  · have h1 : HasFDerivAt (fun s => f (a + s)) L 0 := by
      have hfa' : HasFDerivAt f L (a + 0) := by simpa using hfa
      have := hfa'.comp (0 : U m) ((hasFDerivAt_id (0 : U m)).const_add a)
      simpa using this
    have h2 := (h1.sub_const (f a)).sub L.hasFDerivAt
    have h3 : HasFDerivAt (fun s => f (a + s) - f a - L s) (L - L) 0 := h2
    rw [h3.fderiv, sub_self]
  · rw [hMW]
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t - a, by simpa using ht, by rw [key]; simp⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨a + s, hs, (key s).symm⟩

/-- The re-centred graph functions depend jointly smoothly on the base point:
`(a, s) ↦ f(a + s) - f(a) - Df(a) s` is `C^n` wherever `a, a + s ∈ Ω`, for `n + 1 ≤ j` (one
derivative is spent on `Df(a)`). -/
theorem recentre_contDiffOn {n : WithTop ℕ∞} (hn : n + 1 ≤ j) (h : IsGraphAt j M p A Ω f W) :
    ContDiffOn ℝ n (fun z : U m × U m => f (z.1 + z.2) - f z.1 - fderiv ℝ f z.1 z.2)
      {z | z.1 ∈ Ω ∧ z.1 + z.2 ∈ Ω} := by
  have hf : ContDiffOn ℝ j f Ω := h.2.2.1
  have hfn : ContDiffOn ℝ n f Ω := hf.of_le (le_trans le_self_add hn)
  have hD : ContDiffOn ℝ n (fderiv ℝ f) Ω := hf.fderiv_of_isOpen h.1 hn
  have m1 : Set.MapsTo (fun z : U m × U m => z.1) {z | z.1 ∈ Ω ∧ z.1 + z.2 ∈ Ω} Ω :=
    fun z hz => hz.1
  have m2 : Set.MapsTo (fun z : U m × U m => z.1 + z.2) {z | z.1 ∈ Ω ∧ z.1 + z.2 ∈ Ω} Ω :=
    fun z hz => hz.2
  refine ((hfn.comp (contDiffOn_fst.add contDiffOn_snd) m2).sub
    (hfn.comp contDiffOn_fst m1)).sub ?_
  exact (hD.comp contDiffOn_fst m1).clm_apply contDiffOn_snd

end Recentre

/-! ### Embedded submanifolds -/

/-- An embedded submanifold has a local graph at each of its points. -/
theorem embedded_graphAt {j : WithTop ℕ∞} {M : Set X} {m : ℕ} (hM : Embedded j M m) {p : X}
    (hp : p ∈ M) : ∃ (b : ℕ) (f : U m → U b), GraphAt j M p m b f :=
  hM p hp

/-- **The dimension of a nonempty embedded submanifold is determined.** -/
theorem embeddedDimEq {j j' : WithTop ℕ∞} {M : Set X} {m m' : ℕ} (hM : Embedded j M m)
    (hM' : Embedded j' M m') (hne : M.Nonempty) : m = m' := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨b, f, hf⟩ := hM x hx
  obtain ⟨b', f', hf'⟩ := hM' x hx
  exact (graphDimEq hf hf').1

end ProjectiveFaces.Graph
