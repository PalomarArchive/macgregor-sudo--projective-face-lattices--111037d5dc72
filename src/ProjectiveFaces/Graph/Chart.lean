module

public import ProjectiveFaces.Canonical.Local
public import ProjectiveFaces.Topology.OpenMaps
public import ProjectiveFaces.Graph.Calculus

/-!
# Change of local graph chart

Let `M` be, near `p`, the graph `s ↦ p + A⁻¹ (s, f s)` of a map `f : ℝ^m → ℝ^b` with `f 0 = 0` and
`Df(0) = 0` (`ProjectiveFacesTargets.IsGraphAt`), and also the graph of `f' : ℝ^{m'} → ℝ^{b'}` for a
second change of coordinates `A'`. This file proves:

* `graphDimEq`: `m = m'` and `b = b'` (invariance of dimension);
* `graphChange`: write `A' A⁻¹ = [[C₁₁, C₁₂], [C₂₁, C₂₂]]` in block form. Then `C₂₁ = 0` because
  both graphs have the same tangent space at `p`, so `P = C₁₁` and `S = C₂₂` are linear
  isomorphisms, the map `ψ(s) = C₁₁ s + C₁₂ f(s)` satisfies `f' (ψ s) = S (f s)` near `0`, and
  `D²f'(0)(u, v) = S (D²f(0)(P⁻¹u, P⁻¹v))`.

The chain-rule computation is the standard proof that the second fundamental form of a submanifold
is well defined (M. Spivak, *A comprehensive introduction to differential geometry*, vol. III,
Chapter 1).
-/

@[expose] public section

namespace ProjectiveFaces.Graph

open scoped _root_.Topology
open Filter ProjectiveFacesTargets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The parametrization `s ↦ p + A⁻¹ (s, f s)` of a local graph. -/
def graphParam {m b : ℕ} (p : X) (A : X ≃L[ℝ] U m × U b) (f : U m → U b) : U m → X :=
  fun s => p + A.symm (s, f s)

/-- The tangent coordinate `x ↦ (A (x - p))₁`, a left inverse of `graphParam`. -/
def graphCoord {m b : ℕ} (p : X) (A : X ≃L[ℝ] U m × U b) : X → U m :=
  fun x => (A (x - p)).1

theorem graphCoord_param {m b : ℕ} (p : X) (A : X ≃L[ℝ] U m × U b) (f : U m → U b) (s : U m) :
    graphCoord p A (graphParam p A f s) = s := by
  simp [graphCoord, graphParam]

theorem continuous_graphCoord {m b : ℕ} (p : X) (A : X ≃L[ℝ] U m × U b) :
    Continuous (graphCoord p A) := by
  unfold graphCoord; fun_prop

theorem graphParam_zero {m b : ℕ} (p : X) (A : X ≃L[ℝ] U m × U b) {f : U m → U b}
    (hf0 : f 0 = 0) : graphParam p A f 0 = p := by
  simp [graphParam, hf0]

theorem A_graphParam {m b : ℕ} (p : X) (A : X ≃L[ℝ] U m × U b) (f : U m → U b) (s : U m) :
    A (graphParam p A f s - p) = (s, f s) := by
  simp [graphParam]

section IsGraphAt

variable {j : WithTop ℕ∞} {M : Set X} {p : X} {m b : ℕ} {A : X ≃L[ℝ] U m × U b} {Ω : Set (U m)}
  {f : U m → U b} {W : Set X}

theorem IsGraphAt.continuousOn_param (h : IsGraphAt j M p A Ω f W) :
    ContinuousOn (graphParam p A f) Ω := by
  have hf : ContinuousOn f Ω := h.2.2.1.continuousOn
  unfold graphParam
  exact continuousOn_const.add (A.symm.continuous.comp_continuousOn
    (continuousOn_id.prodMk hf))

theorem IsGraphAt.param_mem (h : IsGraphAt j M p A Ω f W) {s : U m} (hs : s ∈ Ω) :
    graphParam p A f s ∈ M ∧ graphParam p A f s ∈ W := by
  have : graphParam p A f s ∈ M ∩ W := by
    rw [h.2.2.2.2.2.2.2]; exact ⟨s, hs, rfl⟩
  exact this

theorem IsGraphAt.coord_mem (h : IsGraphAt j M p A Ω f W) {x : X} (hx : x ∈ M) (hxW : x ∈ W) :
    graphCoord p A x ∈ Ω ∧ graphParam p A f (graphCoord p A x) = x := by
  have : x ∈ M ∩ W := ⟨hx, hxW⟩
  rw [h.2.2.2.2.2.2.2] at this
  obtain ⟨s, hs, rfl⟩ := this
  change graphCoord p A (graphParam p A f s) ∈ Ω ∧
    graphParam p A f (graphCoord p A (graphParam p A f s)) = graphParam p A f s
  rw [graphCoord_param]; exact ⟨hs, rfl⟩

theorem IsGraphAt.contDiffAt (h : IsGraphAt j M p A Ω f W) {s : U m} (hs : s ∈ Ω) :
    ContDiffAt ℝ j f s :=
  h.2.2.1.contDiffAt (h.1.mem_nhds hs)

theorem IsGraphAt.mono {j' : WithTop ℕ∞} (h : IsGraphAt j M p A Ω f W) (hj : j' ≤ j) :
    IsGraphAt j' M p A Ω f W :=
  ⟨h.1, h.2.1, h.2.2.1.of_le hj, h.2.2.2⟩

/-- A local graph of class `C^j` is a local graph of every lower class. -/
theorem GraphAt.mono {j' : WithTop ℕ∞} {f : U m → U b} (h : GraphAt j M p m b f) (hj : j' ≤ j) :
    GraphAt j' M p m b f := by
  obtain ⟨A, Ω, W, hA⟩ := h
  exact ⟨A, Ω, W, (IsGraphAt.mono hA) hj⟩

end IsGraphAt

section Transition

variable {j : WithTop ℕ∞} {M : Set X} {p : X} {m b m' b' : ℕ}
  {A : X ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set X}
  {A' : X ≃L[ℝ] U m' × U b'} {Ω' : Set (U m')} {f' : U m' → U b'} {W' : Set X}

/-- The common domain: parameters of the first graph whose point lies in the second window. -/
def transDom (p : X) (A : X ≃L[ℝ] U m × U b) (Ω : Set (U m)) (f : U m → U b) (W' : Set X) :
    Set (U m) :=
  Ω ∩ graphParam p A f ⁻¹' W'

theorem isOpen_transDom (h : IsGraphAt j M p A Ω f W) (h' : IsGraphAt j M p A' Ω' f' W') :
    IsOpen (transDom p A Ω f W') :=
  (IsGraphAt.continuousOn_param h).isOpen_inter_preimage h.1 h'.2.2.2.2.2.1

theorem zero_mem_transDom (h : IsGraphAt j M p A Ω f W) (h' : IsGraphAt j M p A' Ω' f' W') :
    (0 : U m) ∈ transDom p A Ω f W' :=
  ⟨h.2.1, by simp [graphParam_zero p A h.2.2.2.1, h'.2.2.2.2.2.2.1]⟩

/-- On the common domain the transition `s ↦ (A' (param s - p))₁` lands in the second domain and
reproduces the point. -/
theorem trans_spec (h : IsGraphAt j M p A Ω f W) (h' : IsGraphAt j M p A' Ω' f' W') {s : U m}
    (hs : s ∈ transDom p A Ω f W') :
    graphCoord p A' (graphParam p A f s) ∈ Ω' ∧
      graphParam p A' f' (graphCoord p A' (graphParam p A f s)) = graphParam p A f s :=
  (IsGraphAt.coord_mem h') ((IsGraphAt.param_mem h) hs.1).1 hs.2

/-- **Invariance of the dimensions of a local graph.** Two local graphs of the same set at the
same point have the same numbers of tangent and normal coordinates. -/
theorem graphDimEq {j j' : WithTop ℕ∞} {f : U m → U b} {f' : U m' → U b'}
    (hf : GraphAt j M p m b f) (hf' : GraphAt j' M p m' b' f') : m = m' ∧ b = b' := by
  -- both are continuous graphs
  have key : ∀ {m b m' b' : ℕ} {A : X ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b}
      {W : Set X} {A' : X ≃L[ℝ] U m' × U b'} {Ω' : Set (U m')} {f' : U m' → U b'} {W' : Set X},
      IsGraphAt 0 M p A Ω f W → IsGraphAt 0 M p A' Ω' f' W' → m ≤ m' := by
    intro m b m' b' A Ω f W A' Ω' f' W' h h'
    have hopen := isOpen_transDom h h'
    have hne : (transDom p A Ω f W').Nonempty := ⟨0, zero_mem_transDom h h'⟩
    have hcont : ContinuousOn (fun s => graphCoord p A' (graphParam p A f s))
        (transDom p A Ω f W') :=
      (continuous_graphCoord p A').comp_continuousOn
        ((IsGraphAt.continuousOn_param h).mono Set.inter_subset_left)
    have hinj : Set.InjOn (fun s => graphCoord p A' (graphParam p A f s))
        (transDom p A Ω f W') := by
      intro s hs t ht hst
      have e1 := (trans_spec h h' hs).2
      have e2 := (trans_spec h h' ht).2
      simp only at hst
      have : graphParam p A f s = graphParam p A f t := by rw [← e1, ← e2, hst]
      have := congrArg (graphCoord p A) this
      simpa [graphCoord_param] using this
    have := ProjectiveFaces.Topology.chartDimLe hopen hne hcont hinj
    simpa using this
  obtain ⟨A, Ω, W, hA : IsGraphAt j M p A Ω f W⟩ := hf
  obtain ⟨A', Ω', W', hA' : IsGraphAt j' M p A' Ω' f' W'⟩ := hf'
  have h0 := (IsGraphAt.mono hA) (zero_le (a := j))
  have h0' := (IsGraphAt.mono hA') (zero_le (a := j'))
  have hm : m = m' := le_antisymm (key h0 h0') (key h0' h0)
  refine ⟨hm, ?_⟩
  have e1 := A.toLinearEquiv.finrank_eq
  have e2 := A'.toLinearEquiv.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_fin_fun] at e1 e2
  omega

end Transition

section Change

variable {m b : ℕ}

/-- The block `C₁₁ s = (C (s, 0))₁` of a linear map of `ℝ^m × ℝ^b`. -/
def blk11 (C : (U m × U b) →L[ℝ] (U m × U b)) : U m →L[ℝ] U m :=
  (ContinuousLinearMap.fst ℝ _ _).comp (C.comp (ContinuousLinearMap.inl ℝ _ _))

/-- The block `C₁₂ h = (C (0, h))₁`. -/
def blk12 (C : (U m × U b) →L[ℝ] (U m × U b)) : U b →L[ℝ] U m :=
  (ContinuousLinearMap.fst ℝ _ _).comp (C.comp (ContinuousLinearMap.inr ℝ _ _))

/-- The block `C₂₁ s = (C (s, 0))₂`. -/
def blk21 (C : (U m × U b) →L[ℝ] (U m × U b)) : U m →L[ℝ] U b :=
  (ContinuousLinearMap.snd ℝ _ _).comp (C.comp (ContinuousLinearMap.inl ℝ _ _))

/-- The block `C₂₂ h = (C (0, h))₂`. -/
def blk22 (C : (U m × U b) →L[ℝ] (U m × U b)) : U b →L[ℝ] U b :=
  (ContinuousLinearMap.snd ℝ _ _).comp (C.comp (ContinuousLinearMap.inr ℝ _ _))

theorem blk_apply (C : (U m × U b) →L[ℝ] (U m × U b)) (s : U m) (h : U b) :
    C (s, h) = (blk11 C s + blk12 C h, blk21 C s + blk22 C h) := by
  have : (s, h) = ((s, 0) : U m × U b) + (0, h) := by simp
  rw [this, map_add]
  rfl

end Change

section GraphChange

variable {j : WithTop ℕ∞} {M : Set X} {p : X} {m b : ℕ}
  {A : X ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set X}
  {A' : X ≃L[ℝ] U m × U b} {Ω' : Set (U m)} {f' : U m → U b} {W' : Set X}

/-- **First-order change of chart.** For two `C^j` (`j ≥ 1`) local graphs at `p` with the same
numbers of coordinates there are linear isomorphisms `P`, `S` and a `C^j` map `ψ` with `ψ 0 = 0`,
`Dψ(0) = P`, `f' (ψ s) = S (f s)` near `0`, `A⁻¹(s, 0) = A'⁻¹(P s, 0)` (the two charts have the
same tangent space) and `A⁻¹(0, k) ≡ A'⁻¹(0, S k)` modulo that tangent space. -/
theorem graphChangeFirst (hj : 1 ≤ j) (h : IsGraphAt j M p A Ω f W)
    (h' : IsGraphAt j M p A' Ω' f' W') :
    ∃ (P : U m ≃L[ℝ] U m) (S : U b ≃L[ℝ] U b) (ψ : U m → U m),
      ψ 0 = 0 ∧ HasFDerivAt ψ (P : U m →L[ℝ] U m) 0 ∧ ContDiffAt ℝ j ψ 0 ∧
      (∀ᶠ s in 𝓝 0, f' (ψ s) = S (f s)) ∧ (∀ s, A.symm (s, 0) = A'.symm (P s, 0)) ∧
      ∀ k, ∃ s, A.symm (0, k) = A'.symm (s, S k) := by
  obtain ⟨hΩ, h0, hfC, hf0, hDf, -, -, -⟩ := id h
  obtain ⟨hΩ', h0', hfC', hf0', hDf', -, -, -⟩ := id h'
  set C : (U m × U b) →L[ℝ] (U m × U b) := ((A.symm.trans A' : (U m × U b) ≃L[ℝ] (U m × U b)) :
    (U m × U b) →L[ℝ] (U m × U b)) with hCdef
  set ψ : U m → U m := fun s => blk11 C s + blk12 C (f s) with hψdef
  have hfA : ContDiffAt ℝ j f 0 := hfC.contDiffAt (hΩ.mem_nhds h0)
  have hfA' : ContDiffAt ℝ j f' 0 := hfC'.contDiffAt (hΩ'.mem_nhds h0')
  have hj0 : j ≠ 0 := (zero_lt_one.trans_le hj).ne'
  have hfd : HasFDerivAt f (0 : U m →L[ℝ] U b) 0 := by
    rw [← hDf]; exact (hfA.differentiableAt hj0).hasFDerivAt
  have hfd' : HasFDerivAt f' (0 : U m →L[ℝ] U b) 0 := by
    rw [← hDf']; exact (hfA'.differentiableAt hj0).hasFDerivAt
  -- the transition identity near `0`
  have hrel : ∀ᶠ s in 𝓝 (0 : U m), ψ s ∈ Ω' ∧ f' (ψ s) = blk21 C s + blk22 C (f s) := by
    have hmem : transDom p A Ω f W' ∈ 𝓝 (0 : U m) :=
      (isOpen_transDom h h').mem_nhds (zero_mem_transDom h h')
    filter_upwards [hmem] with s hs
    obtain ⟨hmem', hpt⟩ := trans_spec h h' hs
    have e := congrArg (fun x => A' (x - p)) hpt
    simp only [A_graphParam] at e
    have hC : C (s, f s) = A' (graphParam p A f s - p) := by
      simp [hCdef, graphParam]
    rw [blk_apply] at hC
    have e2 : (graphCoord p A' (graphParam p A f s), f' (graphCoord p A' (graphParam p A f s))) =
        (blk11 C s + blk12 C (f s), blk21 C s + blk22 C (f s)) := e.trans hC.symm
    rw [Prod.mk.injEq] at e2
    obtain ⟨e3, e4⟩ := e2
    refine ⟨?_, ?_⟩
    · show blk11 C s + blk12 C (f s) ∈ Ω'
      rw [← e3]; exact hmem'
    · show f' (blk11 C s + blk12 C (f s)) = _
      rw [← e3]; exact e4
  have hψC : ContDiffAt ℝ j ψ 0 := by
    rw [hψdef]
    exact (blk11 C).contDiff.contDiffAt.add ((blk12 C).contDiff.contDiffAt.comp 0 hfA)
  have hψ0 : ψ 0 = 0 := by simp [hψdef, hf0]
  have hψd : HasFDerivAt ψ (blk11 C) 0 := by
    have := (blk11 C).hasFDerivAt.add ((blk12 C).hasFDerivAt.comp 0 hfd)
    simpa [hψdef] using this
  have h21 : blk21 C = 0 := by
    have hL : HasFDerivAt (fun s => f' (ψ s)) (0 : U m →L[ℝ] U b) 0 := by
      have hfd'' : HasFDerivAt f' (0 : U m →L[ℝ] U b) (ψ 0) := by rw [hψ0]; exact hfd'
      have := hfd''.comp 0 hψd
      simpa using this
    have hR : HasFDerivAt (fun s => blk21 C s + blk22 C (f s)) (blk21 C) 0 := by
      have := (blk21 C).hasFDerivAt.add ((blk22 C).hasFDerivAt.comp 0 hfd)
      simpa using this
    have hL' := hL.congr_of_eventuallyEq (hrel.mono fun s hs => hs.2.symm)
    exact hR.unique hL'
  have hCinj : Function.Injective C := (A.symm.trans A').injective
  have h11inj : Function.Injective (blk11 C) := by
    intro s t hst
    have : C (s, 0) = C (t, 0) := by simp [blk_apply, hst, h21]
    simpa using hCinj this
  have h22surj : Function.Surjective (blk22 C) := by
    intro k
    obtain ⟨y, hy⟩ : ∃ y, C y = (0, k) := ⟨(A.symm.trans A').symm (0, k), by simp [hCdef]⟩
    refine ⟨y.2, ?_⟩
    have := congrArg Prod.snd hy
    rw [show y = (y.1, y.2) from rfl, blk_apply] at this
    simpa [h21] using this
  have h22inj : Function.Injective (blk22 C) :=
    (LinearMap.injective_iff_surjective (f := (blk22 C : U b →ₗ[ℝ] U b))).mpr h22surj
  let P : U m ≃L[ℝ] U m :=
    (LinearEquiv.ofInjectiveEndo (blk11 C : U m →ₗ[ℝ] U m) h11inj).toContinuousLinearEquiv
  let S : U b ≃L[ℝ] U b :=
    (LinearEquiv.ofInjectiveEndo (blk22 C : U b →ₗ[ℝ] U b) h22inj).toContinuousLinearEquiv
  have hP : ∀ s, P s = blk11 C s := fun s => rfl
  have hS : ∀ h, S h = blk22 C h := fun h => rfl
  have hPL : (P : U m →L[ℝ] U m) = blk11 C := by ext1 s; exact hP s
  have hSL : (S : U b →L[ℝ] U b) = blk22 C := by ext1 s; exact hS s
  have hev : (fun s => f' (ψ s)) =ᶠ[𝓝 0] fun s => S (f s) := by
    filter_upwards [hrel] with s hs
    rw [hs.2, h21, hS]; simp
  have hCA : ∀ y, A.symm y = A'.symm (C y) := fun y => by simp [hCdef]
  refine ⟨P, S, ψ, hψ0, hPL ▸ hψd, hψC, hev, fun s => ?_, fun k => ⟨blk12 C k, ?_⟩⟩
  · rw [hCA, blk_apply, h21, hP]; simp
  · rw [hCA, blk_apply, h21, hS]; simp

/-- Change of chart with second derivatives, for explicit local graphs. -/
theorem graphChangeIsGraph (hj : 2 ≤ j) (h : IsGraphAt j M p A Ω f W)
    (h' : IsGraphAt j M p A' Ω' f' W') :
    ∃ (P : U m ≃L[ℝ] U m) (S : U b ≃L[ℝ] U b) (ψ : U m → U m),
      ψ 0 = 0 ∧ HasFDerivAt ψ (P : U m →L[ℝ] U m) 0 ∧ ContDiffAt ℝ j ψ 0 ∧
      (∀ᶠ s in 𝓝 0, f' (ψ s) = S (f s)) ∧ (∀ s, A.symm (s, 0) = A'.symm (P s, 0)) ∧
      (∀ k, ∃ s, A.symm (0, k) = A'.symm (s, S k)) ∧
      ∀ u v, secondDeriv f' u v = S (secondDeriv f (P.symm u) (P.symm v)) := by
  obtain ⟨P, S, ψ, hψ0, hψd, hψC, hev, hT, hN⟩ :=
    graphChangeFirst (le_trans (by norm_num) hj) h h'
  refine ⟨P, S, ψ, hψ0, hψd, hψC, hev, hT, hN, ?_⟩
  have hf2 : ContDiffAt ℝ 2 f 0 := (IsGraphAt.contDiffAt h h.2.1).of_le hj
  have hf2' : ContDiffAt ℝ 2 f' 0 := (IsGraphAt.contDiffAt h' h'.2.1).of_le hj
  have hDf' : fderiv ℝ f' 0 = 0 := h'.2.2.2.2.1
  have key : ∀ u v, secondDeriv f' (P u) (P v) = S (secondDeriv f u v) := by
    intro u v
    have hf2'' : ContDiffAt ℝ 2 f' (ψ 0) := by rw [hψ0]; exact hf2'
    have e1 := secondDeriv_comp_of_crit hf2'' (hψC.of_le hj) (by rw [hψ0, hDf']) u v
    have e2 := secondDeriv_clm_comp hf2 (S : U b →L[ℝ] U b) u v
    have hev' : (fun s => f' (ψ s)) =ᶠ[𝓝 0] fun s => S (f s) := hev
    have e3 := (hev'.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    rw [e3, hψd.fderiv, hψ0] at e1
    simp only [ContinuousLinearEquiv.coe_coe] at e2
    rw [e2] at e1
    exact e1.symm
  intro u v
  have := key (P.symm u) (P.symm v)
  simpa using this

/-- **Change of local graph chart.** Two `C^j` (`j ≥ 2`) local graphs `f`, `f'` of the same set at
the same point, with the same numbers of coordinates, are related by linear isomorphisms `P` of
`ℝ^m` and `S` of `ℝ^b` and a `C^j` map `ψ` with `ψ 0 = 0` and `Dψ(0) = P` such that
`f' (ψ s) = S (f s)` near `0`; consequently `D²f'(0)(u, v) = S (D²f(0)(P⁻¹ u, P⁻¹ v))`. -/
theorem graphChange (hj : 2 ≤ j) {f f' : U m → U b} (hf : GraphAt j M p m b f)
    (hf' : GraphAt j M p m b f') :
    ∃ (P : U m ≃L[ℝ] U m) (S : U b ≃L[ℝ] U b) (ψ : U m → U m),
      ψ 0 = 0 ∧ HasFDerivAt ψ (P : U m →L[ℝ] U m) 0 ∧ ContDiffAt ℝ j ψ 0 ∧
      (∀ᶠ s in 𝓝 0, f' (ψ s) = S (f s)) ∧
      ∀ u v, secondDeriv f' u v = S (secondDeriv f (P.symm u) (P.symm v)) := by
  obtain ⟨A, Ω, W, h : IsGraphAt j M p A Ω f W⟩ := hf
  obtain ⟨A', Ω', W', h' : IsGraphAt j M p A' Ω' f' W'⟩ := hf'
  obtain ⟨P, S, ψ, h1, h2, h3, h4, -, -, h7⟩ := graphChangeIsGraph hj h h'
  exact ⟨P, S, ψ, h1, h2, h3, h4, h7⟩

end GraphChange

end ProjectiveFaces.Graph
