module

public import ProjectiveFaces.Regular.Contact
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Unit normals and their limits

Fix a linear isomorphism `e` of a finite-dimensional real normed space `V` onto a Euclidean space
`E`. For a set `L ⊆ V` and `p ∈ L`, `normals e L p` is the set of unit vectors `u` in the image of
the direction space of `L` with `⟪u, e (y - p)⟫ ≥ 0` for all `y ∈ L` (inner unit normals of `L` at
`p`, in the affine hull of `L`).

* `smoothAt_iff_normals`: `p` is smooth on `L` exactly when `L` has a supporting functional at
  `p` and at most one unit normal there.
* `mem_vectorSpan_of_tendsto`: if sets `Lⱼ` approximate `L` from inside (every point of `L` is a
  limit of points of `Lⱼ`) and `dim Lⱼ ≤ dim L`, then limits of direction vectors of `Lⱼ` are
  direction vectors of `L`.
* `mem_normals_of_tendsto`: under the same hypotheses, limits of unit normals of `Lⱼ` at `pⱼ → p`
  are unit normals of `L` at `p` ("a limit of normals is a normal").
* `approx_of_tendsto`: Hausdorff convergence of nonempty compact sets gives the approximation.
-/

@[expose] public section

namespace ProjectiveFaces.Regular

open Set Metric Filter Topology Module
open scoped RealInnerProductSpace Pointwise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unit inner normals of `L` at `p`, in the image of the direction space of `L` under `e`. -/
def normals (e : V ≃L[ℝ] E) (L : Set V) (p : V) : Set E :=
  {u | ‖u‖ = 1 ∧ u ∈ (vectorSpan ℝ L).map e.toLinearEquiv.toLinearMap ∧
    ∀ y ∈ L, 0 ≤ ⟪u, e (y - p)⟫}

/-- The linear functional `y ↦ ⟪u, e y⟫`. -/
noncomputable def innerFun (e : V ≃L[ℝ] E) (u : E) : V →ₗ[ℝ] ℝ :=
  (innerSL ℝ u).toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
@[simp] theorem innerFun_apply (e : V ≃L[ℝ] E) (u : E) (y : V) : innerFun e u y = ⟪u, e y⟫ := by
  simp [innerFun]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
/-- A vector of the image of the direction space orthogonal to all `e (y - p)`, `y ∈ L`, is
zero. -/
theorem eq_zero_of_inner_eq_zero (e : V ≃L[ℝ] E) {L : Set V} {p : V} (hp : p ∈ L) {z : E}
    (hz : z ∈ (vectorSpan ℝ L).map e.toLinearEquiv.toLinearMap)
    (h : ∀ y ∈ L, ⟪z, e (y - p)⟫ = 0) : z = 0 := by
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
  have hle : vectorSpan ℝ L ≤ LinearMap.ker (innerFun e (e w)) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    simpa [vsub_eq_sub] using h y hy
  have := hle hw
  rw [LinearMap.mem_ker, innerFun_apply] at this
  simpa using this

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem isSupportAt_of_mem_normals (e : V ≃L[ℝ] E) {L : Set V} {p : V} (hp : p ∈ L) {u : E}
    (hu : u ∈ normals e L p) : IsSupportAt L p (innerFun e u) := by
  obtain ⟨hu1, hum, hineq⟩ := hu
  refine ⟨fun y hy => ?_, ?_⟩
  · have := hineq y hy
    rw [map_sub, inner_sub_right] at this
    simp only [innerFun_apply]
    linarith
  · by_contra hcon
    push Not at hcon
    have h0 : u = 0 := eq_zero_of_inner_eq_zero e hp hum fun y hy => by
      have h1 := hineq y hy
      have h2 := hcon y hy
      simp only [innerFun_apply] at h2
      rw [map_sub, inner_sub_right] at h1 ⊢
      linarith
    rw [h0, norm_zero] at hu1
    exact zero_ne_one hu1

omit [FiniteDimensional ℝ E] in
/-- A supporting functional is a positive multiple of a unit normal on `L`. -/
theorem exists_normal_of_support (e : V ≃L[ℝ] E) {L : Set V} {p : V} (hp : p ∈ L)
    {f : V →ₗ[ℝ] ℝ} (hf : IsSupportAt L p f) :
    ∃ u ∈ normals e L p, ∃ α : ℝ, 0 < α ∧ ∀ y ∈ L, f y - f p = α * ⟪u, e (y - p)⟫ := by
  obtain ⟨hmin, y₀, hy₀L, hy₀⟩ := hf
  set W' := (vectorSpan ℝ L).map e.toLinearEquiv.toLinearMap
  let φ : W' →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((f ∘ₗ e.symm.toLinearEquiv.toLinearMap) ∘ₗ W'.subtype)
  obtain ⟨a, haW, ha⟩ : ∃ a ∈ W', ∀ z ∈ W', ⟪a, z⟫ = f (e.symm z) := by
    refine ⟨(((InnerProductSpace.toDual ℝ W').symm φ : W') : E),
      ((InnerProductSpace.toDual ℝ W').symm φ).2, fun z hz => ?_⟩
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := W') (x := ⟨z, hz⟩) (y := φ)
    rw [Submodule.coe_inner] at this
    simpa [φ] using this
  have hmemW : ∀ y ∈ L, e (y - p) ∈ W' := fun y hy =>
    Submodule.mem_map_of_mem (by simpa using vsub_mem_vectorSpan ℝ hy hp)
  have hval : ∀ y ∈ L, ⟪a, e (y - p)⟫ = f y - f p := by
    intro y hy
    rw [ha _ (hmemW y hy)]
    simp
  have ha0 : a ≠ 0 := by
    intro h
    have := hval y₀ hy₀L
    rw [h, inner_zero_left] at this
    linarith
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  refine ⟨‖a‖⁻¹ • a, ⟨?_, W'.smul_mem _ haW, fun y hy => ?_⟩, ‖a‖, hna, fun y hy => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
  · rw [real_inner_smul_left, hval y hy]
    exact mul_nonneg (inv_nonneg.mpr hna.le) (by linarith [hmin y hy])
  · rw [real_inner_smul_left, hval y hy, ← mul_assoc, mul_inv_cancel₀ hna.ne', one_mul]

/-- On a smooth point there is at most one unit normal. -/
theorem eq_of_mem_normals (e : V ≃L[ℝ] E) {L : Set V} {p : V} (h : SmoothAt L p) {u v : E}
    (hu : u ∈ normals e L p) (hv : v ∈ normals e L p) : u = v := by
  obtain ⟨hp, -, huniq⟩ := h
  obtain ⟨c, hc, hcv⟩ := huniq _ _ (isSupportAt_of_mem_normals e hp hu)
    (isSupportAt_of_mem_normals e hp hv)
  have hz : v - c • u ∈ (vectorSpan ℝ L).map e.toLinearEquiv.toLinearMap :=
    Submodule.sub_mem _ hv.2.1 (Submodule.smul_mem _ _ hu.2.1)
  have h0 := eq_zero_of_inner_eq_zero e hp hz fun y hy => by
    have := hcv y hy
    simp only [innerFun_apply] at this
    rw [inner_sub_left, real_inner_smul_left, map_sub, inner_sub_right, inner_sub_right]
    linarith
  have hvu : v = c • u := sub_eq_zero.mp h0
  have hc1 : c = 1 := by
    have := congrArg norm hvu
    rw [hv.1, norm_smul, hu.1, Real.norm_eq_abs, abs_of_pos hc, mul_one] at this
    exact this.symm
  rw [hvu, hc1, one_smul]

/-- A point with a supporting functional and at most one unit normal is smooth. -/
theorem smoothAt_of_normals (e : V ≃L[ℝ] E) {L : Set V} {p : V} (hp : p ∈ L)
    (hex : ∃ f, IsSupportAt L p f)
    (huniq : ∀ u ∈ normals e L p, ∀ v ∈ normals e L p, u = v) : SmoothAt L p := by
  refine ⟨hp, hex, fun f g hf hg => ?_⟩
  obtain ⟨u, hu, α, hα, hfα⟩ := exists_normal_of_support e hp hf
  obtain ⟨v, hv, β, hβ, hgβ⟩ := exists_normal_of_support e hp hg
  have huv := huniq u hu v hv
  subst huv
  refine ⟨β / α, div_pos hβ hα, fun y hy => ?_⟩
  rw [hfα y hy, hgβ y hy]
  field_simp

theorem smoothAt_iff_normals (e : V ≃L[ℝ] E) {L : Set V} {p : V} (hp : p ∈ L) :
    SmoothAt L p ↔ (∃ f, IsSupportAt L p f) ∧
      ∀ u ∈ normals e L p, ∀ v ∈ normals e L p, u = v :=
  ⟨fun h => ⟨h.2.1, fun _ hu _ hv => eq_of_mem_normals e h hu hv⟩,
    fun h => smoothAt_of_normals e hp h.1 h.2⟩

/-- Limits of direction vectors of sets approximating `L` from inside, with dimension at most that
of `L`, are direction vectors of `L`. -/
theorem mem_vectorSpan_of_tendsto {Ls : ℕ → Set V} {L : Set V}
    (happrox : ∀ y ∈ L, ∃ Y : ℕ → V, (∀ j, Y j ∈ Ls j) ∧ Tendsto Y atTop (𝓝 y))
    (hdim : ∀ j, finrank ℝ (vectorSpan ℝ (Ls j)) ≤ finrank ℝ (vectorSpan ℝ L))
    {w : ℕ → V} (hw : ∀ j, w j ∈ vectorSpan ℝ (Ls j)) {w₀ : V}
    (hlim : Tendsto w atTop (𝓝 w₀)) : w₀ ∈ vectorSpan ℝ L := by
  by_contra hw₀
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℝ (L -ᵥ L)
  have : Finite b := hli.finite
  let _ : Fintype b := Fintype.ofFinite b
  have hWb : vectorSpan ℝ L = Submodule.span ℝ b := by rw [vectorSpan_def, hspan]
  have hfin : finrank ℝ (vectorSpan ℝ L) = Fintype.card b := by
    rw [hWb, ← finrank_span_eq_card hli, Subtype.range_coe]
  have hmem : ∀ v : b, ∃ y ∈ L, ∃ y' ∈ L, (v : V) = y - y' := by
    intro v
    obtain ⟨y, hy, y', hy', h⟩ := Set.mem_vsub.mp (hbS v.2)
    exact ⟨y, hy, y', hy', by rw [← h, vsub_eq_sub]⟩
  choose y hy y' hy' hyy using hmem
  choose Y hYmem hYlim using happrox
  let G : ℕ → Option b → V := fun j o =>
    match o with
    | none => w j
    | some v => Y (y v) (hy v) j - Y (y' v) (hy' v) j
  let G₀ : Option b → V := fun o =>
    match o with
    | none => w₀
    | some v => (v : V)
  have hG : Tendsto G atTop (𝓝 G₀) := by
    rw [tendsto_pi_nhds]
    rintro (_ | v)
    · exact hlim
    · simp only [G, G₀]
      rw [hyy v]
      exact (hYlim _ _).sub (hYlim _ _)
  have hG₀ : LinearIndependent ℝ G₀ := by
    rw [linearIndependent_option]
    refine ⟨hli, ?_⟩
    have : G₀ ∘ some = ((↑) : b → V) := rfl
    rw [this, Subtype.range_coe, ← hWb]
    exact hw₀
  obtain ⟨j, hj⟩ := (hG.eventually
    ((isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := V) (ι := Option b)).mem_nhds hG₀)).exists
  have hGmem : ∀ o, G j o ∈ vectorSpan ℝ (Ls j) := by
    rintro (_ | v)
    · exact hw j
    · simpa [G] using vsub_mem_vectorSpan ℝ (hYmem _ _ j) (hYmem _ _ j)
  let G' : Option b → vectorSpan ℝ (Ls j) := fun o => ⟨G j o, hGmem o⟩
  have hG' : LinearIndependent ℝ G' :=
    LinearIndependent.of_comp (vectorSpan ℝ (Ls j)).subtype (by exact hj)
  have := hG'.fintype_card_le_finrank
  rw [Fintype.card_option] at this
  have := hdim j
  omega

omit [FiniteDimensional ℝ E] in
/-- A limit of unit normals is a unit normal. -/
theorem mem_normals_of_tendsto (e : V ≃L[ℝ] E) {Ls : ℕ → Set V} {L : Set V}
    (happrox : ∀ y ∈ L, ∃ Y : ℕ → V, (∀ j, Y j ∈ Ls j) ∧ Tendsto Y atTop (𝓝 y))
    (hdim : ∀ j, finrank ℝ (vectorSpan ℝ (Ls j)) ≤ finrank ℝ (vectorSpan ℝ L))
    {ps : ℕ → V} {p : V} (hps : Tendsto ps atTop (𝓝 p))
    {us : ℕ → E} {u : E} (hus : ∀ j, us j ∈ normals e (Ls j) (ps j))
    (hu : Tendsto us atTop (𝓝 u)) : u ∈ normals e L p := by
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · have h1 : Tendsto (fun j => ‖us j‖) atTop (𝓝 ‖u‖) := hu.norm
    have h2 : (fun j => ‖us j‖) = fun _ => (1 : ℝ) := funext fun j => (hus j).1
    rw [h2] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  · have hw : ∀ j, e.symm (us j) ∈ vectorSpan ℝ (Ls j) := by
      intro j
      obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp (hus j).2.1
      rw [← hwe]
      simpa using hw
    have hlim : Tendsto (fun j => e.symm (us j)) atTop (𝓝 (e.symm u)) :=
      (e.symm.continuous.tendsto u).comp hu
    have := mem_vectorSpan_of_tendsto happrox hdim hw hlim
    exact Submodule.mem_map.mpr ⟨e.symm u, this, by simp⟩
  · obtain ⟨Y, hYmem, hYlim⟩ := happrox y hy
    have hlim : Tendsto (fun j => ⟪us j, e (Y j - ps j)⟫) atTop (𝓝 ⟪u, e (y - p)⟫) :=
      hu.inner ((e.continuous.tendsto _).comp (hYlim.sub hps))
    exact ge_of_tendsto' hlim fun j => (hus j).2.2 _ (hYmem j)

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
/-- Hausdorff convergence of nonempty compact sets: every point of the limit is a limit of points
of the sets. -/
theorem approx_of_tendsto {Fs : ℕ → TopologicalSpace.NonemptyCompacts V}
    {C : TopologicalSpace.NonemptyCompacts V} (hF : Tendsto Fs atTop (𝓝 C)) :
    ∀ y ∈ (C : Set V), ∃ Y : ℕ → V, (∀ j, Y j ∈ (Fs j : Set V)) ∧ Tendsto Y atTop (𝓝 y) := by
  intro y hy
  have hex : ∀ j : ℕ, ∃ z ∈ (Fs j : Set V), dist y z < dist C (Fs j) + 1 / ((j : ℝ) + 1) := by
    intro j
    refine Metric.exists_dist_lt_of_hausdorffDist_lt hy ?_
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded C.nonempty (Fs j).nonempty
        C.isCompact.isBounded (Fs j).isCompact.isBounded)
    rw [← TopologicalSpace.NonemptyCompacts.dist_eq]
    have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  choose Y hYmem hYdist using hex
  refine ⟨Y, hYmem, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hd : Tendsto (fun j => dist (Fs j) C) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hF
  have h2 : Tendsto (fun j : ℕ => dist (Fs j) C + 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using hd.add tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) h2
  rw [dist_comm, dist_comm (Fs j)]
  exact (hYdist j).le

end ProjectiveFaces.Regular
