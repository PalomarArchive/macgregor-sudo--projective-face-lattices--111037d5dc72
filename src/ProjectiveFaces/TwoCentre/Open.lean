module

public import ProjectiveFaces.TwoCentre.Defs
public import ProjectiveFaces.Atlas.Charts
public import ProjectiveFaces.Atlas.Span
public import ProjectiveFaces.Topology.OpenMaps

/-!
# Trace normalization and propagation between patches

The last two paragraphs of the proof of the paper's Lemma 6.5. For a linear isomorphism
`B : ℝ × ℝ^N ≃ Herm₃(D)` carrying the lifts `(1, y)` of the points of an open part of an embedded
manifold `M` of dimension `2d` into `R₃(D)` (real multiples of trace-one idempotents), the trace
normalization `y ↦ B(1, y) / tr B(1, y)` is an injective continuous map into `J₃(D)`, a manifold of
the same dimension, hence open (invariance of domain, `Topology.openInEqualDim`; the paper uses the
inverse function theorem). Consequently (`transfer`) a second such isomorphism on an overlapping
open part differs from `B` by a linear map preserving `R₃(D)` (Lemma 2.7(iii), `minorsContinue`),
and (`propagateRayCharts`) when `M` is compact and connected and every point has such an
isomorphism nearby, `B` carries the lift of every point of `M` into `R₃(D) ∖ 0` and reaches every
line over `J₃(D)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.TwoCentre

open ProjectiveFacesTargets ProjectiveFaces.Minors ProjectiveFaces.Herm
    ProjectiveFaces.AnalyticContinuation
  ProjectiveFaces.Atlas ProjectiveFaces.Graph Set Filter
open scoped _root_.Topology Matrix.Norms.Elementwise

variable {N d : ℕ}

/-- The trace normalization `y ↦ B(1, y) / tr B(1, y)`. -/
def normal (B : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d) (x : U N) : Mat 3 :=
  (htr (B (lift x) : Mat 3))⁻¹ • (B (lift x) : Mat 3)

theorem htr_smul' {n : ℕ} (t : ℝ) (A : Mat n) : htr (t • A) = t * htr A := by
  show htrL n (t • A) = t * htrL n A
  rw [map_smul, smul_eq_mul]

theorem lift_ne_zero (x : U N) : lift x ≠ 0 := fun h => by
  have := congrArg Prod.fst h
  simp [lift] at this

theorem rankOne_smul {X : Mat 3} (hX : X ∈ rankOne 3 d) (c : ℝ) : c • X ∈ rankOne 3 d := by
  obtain ⟨t, P, hP, rfl⟩ := hX
  exact ⟨c * t, P, hP, by rw [smul_smul]⟩

/-- A lifted point mapped into `R₃(D)` is a nonzero multiple of a trace-one idempotent, namely
of its trace normalization. -/
theorem rankOne_lift (B : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d) {x : U N}
    (hx : (B (lift x) : Mat 3) ∈ rankOne 3 d) :
    ∃ P ∈ Idem 3 d, ∃ t : ℝ, t ≠ 0 ∧ (B (lift x) : Mat 3) = t • P ∧ normal B x = P := by
  obtain ⟨t, P, hP, ht⟩ := hx
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply lift_ne_zero x
    apply B.injective
    rw [map_zero]
    apply Subtype.ext
    simpa using ht
  refine ⟨P, hP, t, ht0, ht, ?_⟩
  simp only [normal, ht, htr_smul', hP.2.2, mul_one, smul_smul, inv_mul_cancel₀ ht0, one_smul]

theorem normal_inj (B : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d) {y y' : U N}
    (hy : (B (lift y) : Mat 3) ∈ rankOne 3 d) (hy' : (B (lift y') : Mat 3) ∈ rankOne 3 d)
    (h : normal B y = normal B y') : y = y' := by
  obtain ⟨P, -, t, ht, hBt, hn⟩ := rankOne_lift B hy
  obtain ⟨P', -, t', ht', hBt', hn'⟩ := rankOne_lift B hy'
  have hPP : P = P' := hn ▸ hn' ▸ h
  have h1 : B (lift y) = B ((t / t') • lift y') := by
    apply Subtype.ext
    rw [map_smul, Submodule.coe_smul, hBt, hBt', hPP, smul_smul, div_mul_cancel₀ _ ht']
  have h2 := B.injective h1
  have h3 : (1 : ℝ) = t / t' := by
    have := congrArg Prod.fst h2
    simpa [lift] using this
  rw [← h3, one_smul] at h2
  simpa [lift] using congrArg Prod.snd h2

theorem continuous_lift_B (B : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d) :
    Continuous fun x : U N => (B (lift x) : Mat 3) := by
  have h1 : Continuous (((hermSub 3 d).subtype ∘ₗ (B : (ℝ × U N) →ₗ[ℝ] hermSub 3 d)) :
      (ℝ × U N) → Mat 3) :=
    LinearMap.continuous_of_finiteDimensional _
  exact h1.comp (continuous_const.prodMk continuous_id)

theorem continuous_htr : Continuous (htr : Mat 3 → ℝ) :=
  LinearMap.continuous_of_finiteDimensional (htrL 3)

theorem continuousOn_normal (B : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d) {S : Set (U N)}
    (hS : ∀ y ∈ S, (B (lift y) : Mat 3) ∈ rankOne 3 d) : ContinuousOn (normal B) S := by
  have h1 := (continuous_lift_B B).continuousOn (s := S)
  refine ((continuous_htr.comp_continuousOn h1).inv₀ ?_).smul h1
  intro y hy
  obtain ⟨P, hP, t, ht0, ht, -⟩ := rankOne_lift B (hS y hy)
  simp [ht, htr_smul', hP.2.2, ht0]

theorem pivotParam_pivotInv (hd : Allowed 3 d) {k : Fin 3} {X : Mat 3} (hX : X ∈ chart 3 d k) :
    pivotParam k (pivotInv (d := d) k X) = X := by
  rw [← range_pivotParam hd k] at hX
  obtain ⟨t, rfl⟩ := hX
  rw [pivotInv_pivotParam]

/-- **Trace normalization is open** (paper's Lemma 6.5, paragraph "Trace normalization gives open
maps"). Let `M` be, near `x₀`, a local graph over `ℝ^{2d}`, and let `B` carry the lifts of the
points of `M` in an open set `O ∋ x₀` into `R₃(D)`. Then the trace normalization of `B` maps
`O ∩ M` onto a neighbourhood of `normal B x₀` in `J₃(D)`. The proof uses invariance of domain
between `ℝ^{2d}` and a pivot chart of `J₃(D)`. -/
theorem normOpen (hd : Allowed 3 d) (B : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d) {M : Set (U N)}
    {j : WithTop ℕ∞} {x₀ : U N} {b : ℕ} {A : U N ≃L[ℝ] U (2 * d) × U b}
    {Ω : Set (U (2 * d))} {f : U (2 * d) → U b} {W : Set (U N)}
    (hG : IsGraphAt j M x₀ A Ω f W) {O : Set (U N)} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    (hB : ∀ y ∈ O ∩ M, (B (lift y) : Mat 3) ∈ rankOne 3 d) :
    ∃ W' : Set (Mat 3), IsOpen W' ∧ normal B x₀ ∈ W' ∧ Idem 3 d ∩ W' ⊆ normal B '' (O ∩ M) := by
  obtain ⟨hΩ, h0Ω, -, hf0, -⟩ := id hG
  set param := graphParam x₀ A f with hparam
  have hpc : ContinuousOn param Ω := IsGraphAt.continuousOn_param hG
  have hpM : ∀ s ∈ Ω, param s ∈ M := fun s hs => (IsGraphAt.param_mem hG hs).1
  have hp0 : param 0 = x₀ := graphParam_zero x₀ A hf0
  have hx₀M : x₀ ∈ M := hp0 ▸ hpM 0 h0Ω
  set Ω₁ := Ω ∩ param ⁻¹' O with hΩ₁def
  have hΩ₁ : IsOpen Ω₁ := hpc.isOpen_inter_preimage hΩ hO
  have hΩ₁M : ∀ s ∈ Ω₁, param s ∈ O ∩ M := fun s hs => ⟨hs.2, hpM s hs.1⟩
  have hnc : ContinuousOn (fun s => normal B (param s)) Ω₁ :=
    (continuousOn_normal B hB).comp (hpc.mono inter_subset_left) hΩ₁M
  obtain ⟨P0, hP0, -, -, -, hn0⟩ := rankOne_lift B (hB x₀ ⟨hx₀, hx₀M⟩)
  obtain ⟨k, hk⟩ := chart_cover P0 hP0
  set Ω' := Ω₁ ∩ (fun s => normal B (param s)) ⁻¹' pivotOpen 3 k with hΩ'def
  have hΩ' : IsOpen Ω' := hnc.isOpen_inter_preimage hΩ₁ (isOpen_pivotOpen k)
  set g : U (2 * d) → Param 3 d k := fun s => pivotInv (d := d) k (normal B (param s)) with hg
  have hgc : ContinuousOn g Ω' :=
    ((contDiffOn_pivotInv (d := d) k 0).continuousOn).comp (hnc.mono inter_subset_left)
      (fun s hs => hs.2)
  have hchart : ∀ s ∈ Ω', normal B (param s) ∈ chart 3 d k := by
    intro s hs
    obtain ⟨P, hP, -, -, -, hn⟩ := rankOne_lift B (hB _ (hΩ₁M s hs.1))
    exact ⟨hn ▸ hP, hs.2⟩
  have hginj : InjOn g Ω' := by
    intro s hs s' hs' hss
    have h1 : normal B (param s) = normal B (param s') := by
      rw [← pivotParam_pivotInv hd (hchart s hs), ← pivotParam_pivotInv hd (hchart s' hs')]
      exact congrArg _ hss
    have h2 := normal_inj B (hB _ (hΩ₁M s hs.1)) (hB _ (hΩ₁M s' hs'.1)) h1
    rw [← graphCoord_param x₀ A f s, ← graphCoord_param x₀ A f s']
    exact congrArg _ h2
  have hdim : Module.finrank ℝ (U (2 * d)) = Module.finrank ℝ (Param 3 d k) := by
    rw [Module.finrank_fin_fun, finrank_param hd k]
  have hopen := (ProjectiveFaces.Topology.openInEqualDim hdim hΩ' hgc hginj).1
  have h0 : (0 : U (2 * d)) ∈ Ω' := by
    refine ⟨⟨h0Ω, ?_⟩, ?_⟩
    · show param 0 ∈ O; rw [hp0]; exact hx₀
    · show normal B (param 0) ∈ pivotOpen 3 k; rw [hp0, hn0]; exact hk.2
  refine ⟨pivotOpen 3 k ∩ pivotInv (d := d) k ⁻¹' (g '' Ω'),
    ((contDiffOn_pivotInv (d := d) k 0).continuousOn).isOpen_inter_preimage
      (isOpen_pivotOpen k) hopen, ⟨?_, 0, h0, ?_⟩, ?_⟩
  · rw [hn0]; exact hk.2
  · simp only [hg, hp0]
  · rintro X ⟨hXI, hXo, s, hs, hgs⟩
    refine ⟨param s, hΩ₁M s hs.1, ?_⟩
    rw [← pivotParam_pivotInv hd (hchart s hs), ← pivotParam_pivotInv hd ⟨hXI, hXo⟩]
    exact congrArg _ hgs

/-- **Overlap of two patches.** If `B` and `B'` both carry the lifts of the points of `M` in an
open set `O` meeting `M` into `R₃(D)`, and `M` is a `2d`-dimensional embedded manifold, then
`B ∘ B'⁻¹` carries all of `R₃(D)` into itself (paper's Lemma 6.5, closedness step, with
Lemma 2.7(iii)). -/
theorem transfer (hd : Allowed 3 d) (B B' : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d) {M : Set (U N)}
    {j : WithTop ℕ∞} (hM : Embedded j M (2 * d)) {O : Set (U N)} (hO : IsOpen O) {y : U N}
    (hy : y ∈ O ∩ M) (hB : ∀ z ∈ O ∩ M, (B (lift z) : Mat 3) ∈ rankOne 3 d)
    (hB' : ∀ z ∈ O ∩ M, (B' (lift z) : Mat 3) ∈ rankOne 3 d) :
    ∀ X : hermSub 3 d, (X : Mat 3) ∈ rankOne 3 d → (B (B'.symm X) : Mat 3) ∈ rankOne 3 d := by
  obtain ⟨b, f, A, Ω, W, hG⟩ := hM y hy.2
  obtain ⟨W', hW', hyW', hsub⟩ := normOpen hd B' hG hO hy.1 hB'
  obtain ⟨P0, hP0, -, -, -, hn0⟩ := rankOne_lift B' (hB' y hy)
  refine minorsContinue hd (B'.symm.trans B).toLinearMap hW' ⟨normal B' y, hn0 ▸ hP0, hyW'⟩ ?_
  intro X hX
  obtain ⟨z, hz, hzX⟩ := hsub hX
  set c := (htr (B' (lift z) : Mat 3))⁻¹
  have hX' : X = c • B' (lift z) := by
    apply Subtype.ext
    rw [← hzX]; rfl
  have : (B'.symm.trans B).toLinearMap X = c • B (lift z) := by
    rw [hX']; simp
  rw [this, Submodule.coe_smul]
  exact rankOne_smul (hB z hz) c

/-- **Propagation between patches** (paper's Lemma 6.5, last paragraph before the sign). Let `M`
be a compact connected embedded manifold of dimension `2d` in `ℝ^N`, near each point of which
some linear isomorphism `ℝ × ℝ^N ≃ Herm₃(D)` carries the lifts `(1, y)` into `R₃(D)`. If `B` does
so on one nonempty open part of `M`, then `B` carries the lift of every point of `M` onto a
nonzero multiple of a trace-one idempotent, and every trace-one idempotent is reached: `B` maps
the lines over `M` bijectively onto the lines over `J₃(D)`. -/
theorem propagateRayCharts (hd : Allowed 3 d) {M : Set (U N)} (hMc : IsCompact M)
    (hMconn : IsConnected M) {j : WithTop ℕ∞} (hM : Embedded j M (2 * d))
    (hloc : ∀ x ∈ M, ∃ O : Set (U N), IsOpen O ∧ x ∈ O ∧
      ∃ B' : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d, ∀ y ∈ O ∩ M, (B' (lift y) : Mat 3) ∈ rankOne 3 d)
    (B : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d) {O : Set (U N)} (hO : IsOpen O) (hne : (O ∩ M).Nonempty)
    (hB : ∀ y ∈ O ∩ M, (B (lift y) : Mat 3) ∈ rankOne 3 d) :
    (∀ x ∈ M, ∃ P ∈ Idem 3 d, ∃ t : ℝ, t ≠ 0 ∧ (B (lift x) : Mat 3) = t • P) ∧
      ∀ P ∈ Idem 3 d, ∃ x ∈ M, ∃ t : ℝ, t ≠ 0 ∧ (B (lift x) : Mat 3) = t • P := by
  -- the good set
  set G := {x : U N | ∃ O' : Set (U N), IsOpen O' ∧ x ∈ O' ∧
    ∀ y ∈ O' ∩ M, (B (lift y) : Mat 3) ∈ rankOne 3 d} with hGdef
  have hGo : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun x ⟨O', hO', hxO', hO'B⟩ => ?_
    exact Filter.mem_of_superset (hO'.mem_nhds hxO') fun z hz => ⟨O', hO', hz, hO'B⟩
  set V := {x : U N | ∃ O' : Set (U N), IsOpen O' ∧ x ∈ O' ∧ ∀ y ∈ O' ∩ M, y ∉ G} with hVdef
  have hVo : IsOpen V := by
    refine isOpen_iff_mem_nhds.2 fun x ⟨O', hO', hxO', hO'B⟩ => ?_
    exact Filter.mem_of_superset (hO'.mem_nhds hxO') fun z hz => ⟨O', hO', hz, hO'B⟩
  have hcover : M ⊆ G ∪ V := by
    intro x hx
    obtain ⟨Ox, hOx, hxOx, Bx, hBx⟩ := hloc x hx
    by_cases hmeet : ∃ y ∈ Ox ∩ M, y ∈ G
    · obtain ⟨y, hyx, Oy, hOy, hyOy, hOyB⟩ := hmeet
      have hT := transfer hd B Bx hM (hOx.inter hOy) ⟨⟨hyx.1, hyOy⟩, hyx.2⟩
        (fun z hz => hOyB z ⟨hz.1.2, hz.2⟩) (fun z hz => hBx z ⟨hz.1.1, hz.2⟩)
      refine Or.inl ⟨Ox, hOx, hxOx, fun z hz => ?_⟩
      have := hT (Bx (lift z)) (hBx z hz)
      simpa using this
    · push Not at hmeet
      exact Or.inr ⟨Ox, hOx, hxOx, hmeet⟩
  have hall : ∀ x ∈ M, (B (lift x) : Mat 3) ∈ rankOne 3 d := by
    have hMG : (M ∩ G).Nonempty := by
      obtain ⟨y, hyO, hyM⟩ := hne
      exact ⟨y, hyM, O, hO, hyO, hB⟩
    have hMV : ¬ (M ∩ V).Nonempty := by
      intro hMV
      obtain ⟨z, hzM, hzG, O', hO', hzO', hO'G⟩ :=
        hMconn.isPreconnected G V hGo hVo hcover hMG hMV
      exact hO'G z ⟨hzO', hzM⟩ hzG
    intro x hx
    rcases hcover hx with ⟨O', -, hxO', hO'B⟩ | hxV
    · exact hO'B x ⟨hxO', hx⟩
    · exact absurd ⟨x, hx, hxV⟩ hMV
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨P, hP, t, ht, hBt, -⟩ := rankOne_lift B (hall x hx)
    exact ⟨P, hP, t, ht, hBt⟩
  -- surjectivity: the trace normalization of the compact `M` is open and closed in `J₃(D)`
  set S := normal B '' M with hSdef
  have hSc : IsClosed S :=
    (hMc.image_of_continuousOn (continuousOn_normal B hall)).isClosed
  set u := {X : Mat 3 | ∃ W' : Set (Mat 3), IsOpen W' ∧ X ∈ W' ∧ Idem 3 d ∩ W' ⊆ S} with hudef
  have huo : IsOpen u := by
    refine isOpen_iff_mem_nhds.2 fun X ⟨W', hW', hXW', hsub⟩ => ?_
    exact Filter.mem_of_superset (hW'.mem_nhds hXW') fun Z hZ => ⟨W', hW', hZ, hsub⟩
  have hSu : S ⊆ u := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, f, A, Ω, W, hG⟩ := hM x hx
    obtain ⟨W', hW', hxW', hsub⟩ := normOpen hd B hG isOpen_univ (mem_univ x)
      (fun y hy => hall y hy.2)
    exact ⟨W', hW', hxW', hsub.trans (image_mono inter_subset_right)⟩
  have hIdem : Idem 3 d ⊆ S := by
    by_contra hcon
    rw [not_subset] at hcon
    obtain ⟨x0, hx0⟩ := hMconn.nonempty
    have hIu : (Idem 3 d ∩ u).Nonempty := by
      obtain ⟨P, hP, -, -, -, hn⟩ := rankOne_lift B (hall x0 hx0)
      exact ⟨P, hP, hSu ⟨x0, hx0, hn⟩⟩
    have hIv : (Idem 3 d ∩ Sᶜ).Nonempty := hcon
    have hcov : Idem 3 d ⊆ u ∪ Sᶜ := by
      intro X _
      by_cases hX : X ∈ S
      · exact Or.inl (hSu hX)
      · exact Or.inr hX
    obtain ⟨X, hXI, ⟨W', -, hXW', hsub⟩, hXS⟩ :=
      (pivotAtlas hd).2.1.isPreconnected u Sᶜ huo hSc.isOpen_compl hcov hIu hIv
    exact hXS (hsub ⟨hXI, hXW'⟩)
  intro P hP
  obtain ⟨x, hx, hxP⟩ := hIdem hP
  obtain ⟨P', -, t, ht, hBt, hn⟩ := rankOne_lift B (hall x hx)
  exact ⟨x, hx, t, ht, by rw [hBt, ← hn, hxP]⟩

end ProjectiveFaces.TwoCentre
