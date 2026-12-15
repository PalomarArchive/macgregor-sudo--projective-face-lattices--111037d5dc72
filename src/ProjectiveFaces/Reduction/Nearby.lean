module

public import ProjectiveFaces.Reduction.Bridge
public import ProjectiveFaces.Graph.Ambient
public import ProjectiveFaces.FiniteTests
public import ProjectiveFaces.Herm.Basic

/-!
# The type of the Hessian at nearby points of a graph

Let `M` be written near `p` as a `C²` graph `f` over an open set `Ω` of `ℝ^m`, and suppose the
second fundamental form of `M` has type `D` at every point. Then:

* at every `a ∈ Ω` the Hessian `D²f(a)` has type `D` (`hessType_of_graph`), via the recentred
  graph at the point over `a`, whose second derivative at the origin is `D²f(a)`;
* the span of the values of `D²f(a)` has dimension `d + 2` (`finrank_valueSpan`);
* a linear map `π` that is injective on the span at `0` and onto its target stays injective on the
  span and onto near `0` (`projection_nearby`), because the values on finitely many fixed pairs
  stay a basis;
* consequently, for a splitting `e : ℝ^b ≃ W × W'` whose first component is such a `π`, the first
  component of `D²f(a)` has model type and the second factors through it (`split_nearby`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Reduction

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm Module Filter
open scoped _root_.Topology
open scoped ContDiff

/-- The span of the values of a bilinear map. -/
def valueSpan {m b : ℕ} (B : U m →L[ℝ] U m →L[ℝ] U b) : Submodule ℝ (U b) :=
  Submodule.span ℝ (Set.range fun uv : U m × U m => B uv.1 uv.2)

/-- The bilinear map `B` has type `D` (dimension `d`) on the span of its values. -/
def HessType {m b : ℕ} (B : U m →L[ℝ] U m →L[ℝ] U b) (d : ℕ) : Prop :=
  ∃ (σ : U m →ₗ[ℝ] (Fin 2 → Coef)) (χ : Mat 2 →ₗ[ℝ] U b),
    Function.Injective σ ∧ Set.range σ = Col 2 d ∧ Set.InjOn χ (Herm 2 d) ∧
    χ '' Herm 2 d = valueSpan B ∧ ∀ s, χ (Jmap (σ s)) = B s s

theorem formTypeIn_iff {m b : ℕ} (f : U m → U b) (d : ℕ) :
    ProjectiveFaces.Jet.FormTypeIn f d ↔ HessType (secondDeriv f) d := Iff.rfl

theorem finrank_hermSub_two {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) :
    finrank ℝ (hermSub 2 d) = d + 2 := by
  have h := hermDim (n := 2) hd
  norm_num at h
  omega

/-- The span of the values of a Hessian of type `D` has dimension `d + 2`. -/
theorem finrank_valueSpan {m b d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8)
    {B : U m →L[ℝ] U m →L[ℝ] U b} (h : HessType B d) : finrank ℝ (valueSpan B) = d + 2 := by
  obtain ⟨σ, χ, -, -, hχ, himage, -⟩ := h
  have hinj : Function.Injective (χ.comp (hermSub 2 d).subtype) := by
    intro x y hxy
    exact Subtype.ext (hχ x.2 y.2 hxy)
  have heq : valueSpan B = LinearMap.range (χ.comp (hermSub 2 d).subtype) := by
    apply SetLike.coe_injective
    rw [← himage, LinearMap.range_comp, Submodule.range_subtype, Submodule.map_coe]
    rfl
  rw [heq, LinearMap.finrank_range_of_inj hinj, finrank_hermSub_two hd]

/-- The recentred graph `s ↦ f(a + s) - f(a) - Df(a) s` has second derivative `D²f(a)` at the
origin. -/
theorem secondDeriv_recentre {m b : ℕ} {f : U m → U b} {Ω : Set (U m)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) {a : U m} (ha : a ∈ Ω) :
    secondDeriv (fun s => f (a + s) - f a - fderiv ℝ f a s) = fderiv ℝ (fderiv ℝ f) a := by
  have hev : (fderiv ℝ fun s => f (a + s) - f a - fderiv ℝ f a s) =ᶠ[𝓝 0]
      fun s => fderiv ℝ f (a + s) - fderiv ℝ f a := by
    have hU : ∀ᶠ s in 𝓝 (0 : U m), a + s ∈ Ω := by
      have : Filter.Tendsto (fun s : U m => a + s) (𝓝 0) (𝓝 a) := by
        simpa using (continuous_const_add a).tendsto (0 : U m)
      exact this (hΩ.mem_nhds ha)
    filter_upwards [hU] with s hs
    have hd : DifferentiableAt ℝ f (a + s) :=
      (hf.contDiffAt (hΩ.mem_nhds hs)).differentiableAt (by norm_num)
    have h1 : HasFDerivAt (fun s => f (a + s)) (fderiv ℝ f (a + s)) s := by
      simpa using hd.hasFDerivAt.comp s ((hasFDerivAt_id s).const_add a)
    have h2 := (h1.sub_const (f a)).sub (fderiv ℝ f a).hasFDerivAt
    exact h2.fderiv
  unfold secondDeriv
  rw [hev.fderiv_eq, fderiv_sub_const, fderiv_comp_add_left, add_zero]

/-- At every point of the base of a `C²` local graph of `M`, the Hessian has type `D`, provided
the second fundamental form of `M` has type `D` at every point of `M`. -/
theorem hessType_of_graph {N m b d : ℕ} {M : Set (U N)} {p : U N}
    {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)}
    (h : IsGraphAt 2 M p A Ω f W) (htype : ∀ q ∈ M, SecondFormType M q d) {a : U m}
    (ha : a ∈ Ω) : HessType (fderiv ℝ (fderiv ℝ f) a) d := by
  have hq : ProjectiveFaces.Graph.graphParam p A f a ∈ M := by
    have : ProjectiveFaces.Graph.graphParam p A f a ∈ M ∩ W := by
      rw [h.2.2.2.2.2.2.2]; exact ⟨a, ha, rfl⟩
    exact this.1
  have hg := ProjectiveFaces.Graph.recentre (by norm_num) h ha
  have ht := ProjectiveFaces.Jet.formTypeIn_of_secondFormType (htype _ hq) le_rfl
    ⟨_, _, _, hg⟩
  rw [formTypeIn_iff, secondDeriv_recentre h.1 h.2.2.1 ha] at ht
  exact ht

/-- Values of `π ∘ B` on finitely many pairs, as a linear map of the coefficients. -/
theorem valueSpan_le_ker_iff {m b : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : U m →L[ℝ] U m →L[ℝ] U b) (y : U b) (hy : y ∈ valueSpan B) (g : U b →ₗ[ℝ] W)
    (hg : ∀ u v, g (B u v) = 0) : g y = 0 := by
  have : valueSpan B ≤ LinearMap.ker g := by
    rw [valueSpan, Submodule.span_le]
    rintro _ ⟨uv, rfl⟩
    exact hg uv.1 uv.2
  exact this hy

/-- **Nearby projection.** If `π` is injective on the span of the values of `D²f(0)` and maps it
onto `W`, the same holds for `D²f(a)` with `a` near `0`. -/
theorem projection_nearby {m b d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) {f : U m → U b}
    {Ω : Set (U m)} (hΩ : IsOpen Ω) (h0 : (0 : U m) ∈ Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hT : ∀ a ∈ Ω, HessType (fderiv ℝ (fderiv ℝ f) a) d)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (π : U b →L[ℝ] W) (hπ0 : Set.InjOn π (valueSpan (fderiv ℝ (fderiv ℝ f) 0)))
    (hπs0 : ∀ w : W, ∃ y ∈ valueSpan (fderiv ℝ (fderiv ℝ f) 0), π y = w) :
    ∃ Ω₁ ⊆ Ω, IsOpen Ω₁ ∧ (0 : U m) ∈ Ω₁ ∧ ∀ a ∈ Ω₁,
      Set.InjOn π (valueSpan (fderiv ℝ (fderiv ℝ f) a)) ∧
        ∀ w : W, ∃ y ∈ valueSpan (fderiv ℝ (fderiv ℝ f) a), π y = w := by
  set H := fun a => fderiv ℝ (fderiv ℝ f) a with hH
  -- dimension of `W`
  have hW : finrank ℝ W = d + 2 := by
    have hbij : Function.Bijective ((π : U b →ₗ[ℝ] W).comp (valueSpan (H 0)).subtype) := by
      refine ⟨fun x y hxy => Subtype.ext (hπ0 x.2 y.2 hxy), fun w => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hπs0 w
      exact ⟨⟨y, hy⟩, rfl⟩
    rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, finrank_valueSpan hd (hT 0 h0)]
  -- the values of `π ∘ D²f(0)` span `W`
  have hspan0 : Submodule.span ℝ (Set.range fun uv : U m × U m => π (H 0 uv.1 uv.2)) = ⊤ := by
    refine eq_top_iff.mpr fun w _ => ?_
    obtain ⟨y, hy, rfl⟩ := hπs0 w
    have hle : (valueSpan (H 0)).map (π : U b →ₗ[ℝ] W) ≤
        Submodule.span ℝ (Set.range fun uv : U m × U m => π (H 0 uv.1 uv.2)) := by
      rw [valueSpan, Submodule.map_span_le]
      rintro _ ⟨uv, rfl⟩
      exact Submodule.subset_span ⟨uv, rfl⟩
    exact hle ⟨y, hy, rfl⟩
  obtain ⟨t, hti, hts⟩ := ProjectiveFaces.FiniteTests.spanningTests _ hspan0
  -- the coefficient map `c ↦ ∑ c_k π (D²f(a)(x_k, y_k))`
  let L : U m → (Fin (finrank ℝ W) → ℝ) →L[ℝ] W := fun a =>
    Symbol.pairSys (fun k => (t k).1) (fun k => (t k).2) (Symbol.postLL π (H a))
  have hL : ContDiffOn ℝ 0 L Ω := by
    have hH2 : ContDiffOn ℝ 0 H Ω :=
      ((hf.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).fderiv_of_isOpen (m := 0) hΩ (by norm_num))
    exact contDiffOn_zero.mpr ((Symbol.pairSys _ _).continuous.comp_continuousOn
      ((Symbol.postLL (V := U m) π).continuous.comp_continuousOn hH2.continuousOn))
  have hL0 : Function.Injective (L 0) := by
    intro c c' hcc
    have := hti
    rw [linearIndependent_iff'] at this
    have h1 : ∑ k, (c - c') k • π (H 0 (t k).1 (t k).2) = 0 := by
      have := hcc
      simp only [L, Symbol.pairSys_apply, Symbol.postLL_apply] at this
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, this, sub_self]
    have h2 := this Finset.univ (c - c') (by simpa using h1)
    funext k
    have := h2 k (Finset.mem_univ k)
    simpa [sub_eq_zero] using this
  obtain ⟨Ω₁, hΩ₁, hΩ₁o, h0₁, R, -, hinj⟩ := ProjectiveFaces.FiniteTests.invertMinor hΩ h0 hL hL0
  refine ⟨Ω₁, hΩ₁, hΩ₁o, h0₁, fun a ha => ?_⟩
  have hsurj : Function.Surjective (L a) := by
    have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L a : (Fin (finrank ℝ W) → ℝ) →ₗ[ℝ] W)) (by simp)).mp (hinj a ha).2
    exact this
  -- `π` maps the span at `a` onto `W`
  have honto : ∀ w : W, ∃ y ∈ valueSpan (H a), π y = w := by
    intro w
    obtain ⟨c, rfl⟩ := hsurj w
    refine ⟨∑ k, c k • H a (t k).1 (t k).2, ?_, ?_⟩
    · exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(t k), rfl⟩)
    · simp [L, Symbol.pairSys_apply, map_sum, map_smul]
  refine ⟨?_, honto⟩
  -- injectivity on the span, by dimension count
  have hdim : finrank ℝ (valueSpan (H a)) = finrank ℝ W := by
    rw [finrank_valueSpan hd (hT a (hΩ₁ ha)), hW]
  let g : valueSpan (H a) →ₗ[ℝ] W := (π : U b →ₗ[ℝ] W).comp (valueSpan (H a)).subtype
  have hgs : Function.Surjective g := by
    intro w
    obtain ⟨y, hy, rfl⟩ := honto w
    exact ⟨⟨y, hy⟩, rfl⟩
  have hgi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hgs
  intro x hx y hy hxy
  have := @hgi ⟨x, hx⟩ ⟨y, hy⟩ hxy
  exact congrArg Subtype.val this

/-- If `π` is injective on the span of the values of `B` and maps it onto `W`, then every linear
map `κ` of the values factors through `π ∘ B`: `κ (B x y) = α (π (B x y))`. -/
theorem factor_through {m b : ℕ} {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (B : U m →L[ℝ] U m →L[ℝ] U b) (π : U b →L[ℝ] W) (κ : U b →L[ℝ] W')
    (hπ : Set.InjOn π (valueSpan B)) (hπs : ∀ w : W, ∃ y ∈ valueSpan B, π y = w) :
    ∃ α : W →L[ℝ] W', ∀ x x', κ (B x x') = α (π (B x x')) := by
  let g : valueSpan B →ₗ[ℝ] W := (π : U b →ₗ[ℝ] W).comp (valueSpan B).subtype
  have hgb : Function.Bijective g := by
    refine ⟨fun x y hxy => Subtype.ext (hπ x.2 y.2 hxy), fun w => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hπs w
    exact ⟨⟨y, hy⟩, rfl⟩
  let ψ := LinearEquiv.ofBijective g hgb
  let α : W →ₗ[ℝ] W' := ((κ : U b →ₗ[ℝ] W').comp (valueSpan B).subtype).comp ψ.symm.toLinearMap
  refine ⟨LinearMap.toContinuousLinearMap α, fun x x' => ?_⟩
  have hmem : B x x' ∈ valueSpan B := Submodule.subset_span ⟨(x, x'), rfl⟩
  have : ψ.symm (π (B x x')) = ⟨B x x', hmem⟩ := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp [α, this]

end ProjectiveFaces.Reduction
