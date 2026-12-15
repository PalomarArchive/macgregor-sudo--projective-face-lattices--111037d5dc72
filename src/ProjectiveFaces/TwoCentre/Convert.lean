module

public import ProjectiveFaces.TwoCentre.Defs
public import ProjectiveFaces.SecondCentre.Main
public import ProjectiveFaces.Reduction.Bridge
public import ProjectiveFaces.Graph.Ambient

/-!
# From a patch to a linear isomorphism into `Herm₃(D)`

Converts the hypotheses of `IsPatch` (local graphs in the coordinates of `ProjectiveFacesTargets`)
into the coordinates `(w, s, H) ∈ ℝ × D² × Herm₂(D)` of the paper's Lemma 6.5 and applies
`SecondCentre.localRayEquiv`. The coordinates are `Ψ(w, x) = (w, A(x - w p))` for the chart `A`
of the centre `p`; the normal coordinate of a lifted point at a nearby `q` is identified with
`Quadric.piQ` through the re-centred chart (`Graph.recentre`) and the change of chart
(`Graph.graphChangeFirst`). The identification of the tangent and normal coordinates with `D²`
and `Herm₂(D)` is `Reduction.isModelType_of_formData`.

The result, `patchEquiv`, is a linear isomorphism `B : ℝ × ℝ^N ≃ Herm₃(D)` carrying the lift
`(1, x)` of every point `x` of the patch into `R₃(D)`, the real multiples of trace-one
idempotents.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.TwoCentre

open ProjectiveFacesTargets ProjectiveFaces.Minors ProjectiveFaces.Scalar ProjectiveFaces.Herm
  ProjectiveFaces.SpinBasic ProjectiveFaces.Graph CompositionAlgebra Filter Set
open scoped _root_.Topology

/-- The lift of a nonempty set spans `ℝ × ℝ^N` when the set affinely spans `ℝ^N`. -/
theorem span_lift_eq_top {N : ℕ} {T : Set (U N)} (hT : affineSpan ℝ T = ⊤) :
    Submodule.span ℝ (lift '' T) = ⊤ := by
  set S := Submodule.span ℝ (lift '' T)
  let E : AffineSubspace ℝ (U N) :=
    { carrier := {x | ((1 : ℝ), x) ∈ S}
      smul_vsub_vadd_mem' := by
        intro c p₁ p₂ p₃ h₁ h₂ h₃
        have : ((1 : ℝ), c • (p₁ -ᵥ p₂) +ᵥ p₃) =
            c • ((1 : ℝ), p₁) - c • ((1 : ℝ), p₂) + ((1 : ℝ), p₃) := by
          ext
          · simp
          · simp [vsub_eq_sub, vadd_eq_add, smul_sub]
        change ((1 : ℝ), c • (p₁ -ᵥ p₂) +ᵥ p₃) ∈ S
        rw [this]
        exact S.add_mem (S.sub_mem (S.smul_mem c h₁) (S.smul_mem c h₂)) h₃ }
  have hTE : T ⊆ (E : Set (U N)) := fun x hx =>
    Submodule.subset_span ⟨x, hx, rfl⟩
  have hE : ∀ x, ((1 : ℝ), x) ∈ S := by
    intro x
    have : (⊤ : AffineSubspace ℝ (U N)) ≤ E := hT ▸ affineSpan_le.2 hTE
    exact this (AffineSubspace.mem_top ℝ (U N) x)
  rw [eq_top_iff]
  rintro ⟨w, x⟩ -
  have h0 : ((0 : ℝ), x) ∈ S := by
    have := S.sub_mem (hE x) (hE 0)
    simpa using this
  have : ((w, x) : ℝ × U N) = w • ((1 : ℝ), (0 : U N)) + ((0 : ℝ), x) := by
    ext <;> simp
  rw [this]
  exact S.add_mem (S.smul_mem w (hE 0)) h0

/-- The linear coordinates `(w, x) ↦ (w, A(x - w p))` of the paper's Lemma 6.5 at a centre `p`
with chart `A`. -/
def coordEquiv {N m b : ℕ} (p : U N) (A : U N ≃L[ℝ] U m × U b) :
    (ℝ × U N) ≃ₗ[ℝ] ℝ × U m × U b where
  toFun v := (v.1, A (v.2 - v.1 • p))
  invFun u := (u.1, u.1 • p + A.symm u.2)
  map_add' v v' := by
    ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, add_smul, ← map_add]; congr 2; abel
    · simp only [Prod.fst_add, Prod.snd_add, add_smul, ← map_add]; congr 2; abel
  map_smul' c v := by
    ext
    · simp
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, ← smul_sub, map_smul,
        RingHom.id_apply]
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, ← smul_sub, map_smul,
        RingHom.id_apply]
  left_inv v := by
    ext
    · rfl
    · simp
  right_inv u := by
    ext
    · rfl
    · simp
    · simp

@[simp] theorem coordEquiv_apply {N m b : ℕ} (p : U N) (A : U N ≃L[ℝ] U m × U b)
    (v : ℝ × U N) : coordEquiv p A v = (v.1, A (v.2 - v.1 • p)) := rfl

section Aux

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]

/-- `patchEquiv` for a fixed embedding `e` of a composition algebra onto the coefficients. -/
theorem patchEquivAux {N d : ℕ} (hd : Allowed 3 d) (e : CoefEmb C d) {M P : Set (U N)}
    (hP : IsPatch M P d) :
    ∃ B : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d, ∀ x ∈ P, (B (lift x) : Mat 3) ∈ rankOne 3 d := by
  obtain ⟨⟨OP, hOP, rfl⟩, hspanP, p, hpP,
    ⟨m, b, f, ⟨A, Ω, W, hG⟩, σ, χ, hσ, hσr, hχ, hχr, hJχ⟩, hev⟩ := hP
  obtain ⟨hΩ, h0Ω, hf, hf0, hDf, hW, hpW, hMW⟩ := id hG
  -- the identification of the second derivative with `J`
  have hfc : ContDiffAt ℝ 2 f 0 := hf.contDiffAt (hΩ.mem_nhds h0Ω)
  have hsymm : ∀ u v, secondDeriv f u v = secondDeriv f v u := fun u v =>
    (hfc.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq u v
  have hHerm : ∀ (r : ℝ) {X : Mat 2}, X ∈ Herm 2 d → r • X ∈ Herm 2 d := fun r X hX =>
    (hermSub 2 d).smul_mem r (show X ∈ hermSub 2 d from hX)
  have hχ2 : Set.InjOn ((2 : ℝ) • χ) (Herm 2 d) := by
    intro X hX Y hY hXY
    apply hχ hX hY
    have : (2 : ℝ) • χ X = (2 : ℝ) • χ Y := by simpa using hXY
    exact smul_right_injective (U b) (two_ne_zero (α := ℝ)) this
  have hJ2 : ∀ s, ((2 : ℝ) • χ) (Jmap (σ s)) = secondDeriv f s s := by
    intro s
    rw [LinearMap.smul_apply, hJχ, smul_smul]; norm_num
  obtain ⟨γ, h', hγh⟩ := Reduction.isModelType_of_formData e (secondDeriv f) hsymm σ
    ((2 : ℝ) • χ) hσ hσr hχ2 hJ2 (ContinuousLinearMap.id ℝ (U b)) (Set.injOn_id _)
    (by
      intro w
      have hw : w ∈ χ '' Herm 2 d := hχr ▸ Set.mem_univ w
      obtain ⟨X, hX, rfl⟩ := hw
      refine ⟨((2 : ℝ) • χ) ((1 / 2 : ℝ) • X), ⟨_, hHerm _ hX, rfl⟩, ?_⟩
      simp [smul_smul])
  let h : U b ≃ₗ[ℝ] Herm2 C :=
    h'.symm.trans (LinearEquiv.smulOfNeZero ℝ (Herm2 C) 2 two_ne_zero)
  have hJ : ∀ s t, fderiv ℝ (fderiv ℝ f) 0 s t = (2 : ℝ) • h.symm (Jpair (γ s) (γ t)) := by
    intro s t
    have := hγh s t
    simp only [Symbol.postLL_apply, ContinuousLinearMap.id_apply] at this
    change secondDeriv f s t = _
    rw [this]
    simp only [h, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
    rw [show (LinearEquiv.smulOfNeZero ℝ (Herm2 C) 2 two_ne_zero).symm (Jpair (γ s) (γ t)) =
        (2 : ℝ)⁻¹ • Jpair (γ s) (γ t) from rfl, map_smul, smul_smul]
    norm_num
  -- the open set of base points
  set param := graphParam p A f with hparam
  have hcont : ContinuousAt param 0 := (IsGraphAt.continuousOn_param hG).continuousAt (hΩ.mem_nhds h0Ω)
  have hp0 : param 0 = p := graphParam_zero p A hf0
  have htend : Tendsto param (𝓝 0) (𝓝[M] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hp0 ▸ hcont.tendsto, ?_⟩
    filter_upwards [hΩ.mem_nhds h0Ω] with s hs using (IsGraphAt.param_mem hG hs).1
  have hev2 : ∀ᶠ s in 𝓝 (0 : U m),
      s ∈ Ω ∧ param s ∈ OP ∧ NullAt M (OP ∩ M) (param s) := by
    have hO : ∀ᶠ s in 𝓝 (0 : U m), param s ∈ OP :=
      hcont.preimage_mem_nhds (hp0 ▸ hOP.mem_nhds hpP.1)
    filter_upwards [hΩ.mem_nhds h0Ω, hO, htend.eventually hev] with s h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨U₀, hUsub, hUo, hU0⟩ := eventually_nhds_iff.1 hev2
  have hUΩ : U₀ ⊆ Ω := fun s hs => (hUsub s hs).1
  -- the coordinates and the image of the patch
  set Ψ := coordEquiv p A with hΨ
  set P' : Set (ℝ × U m × U b) := Ψ '' (lift '' (OP ∩ M)) with hP'
  have hΨlift : ∀ x, Ψ (lift x) = ((1 : ℝ), A (x - p)) := by
    intro x; simp [hΨ, lift]
  have hgraph : ∀ s ∈ U₀, ((1 : ℝ), s, f s) ∈ P' := by
    intro s hs
    refine ⟨lift (param s), ⟨param s, ⟨(hUsub s hs).2.1, (IsGraphAt.param_mem hG (hUΩ hs)).1⟩, rfl⟩, ?_⟩
    rw [hΨlift, A_graphParam]
  have hΨc : Continuous fun x : U N => Ψ (lift x) := by
    have h1 : Continuous (Ψ : (ℝ × U N) → ℝ × U m × U b) :=
      LinearMap.continuous_of_finiteDimensional Ψ.toLinearMap
    exact h1.comp (continuous_const.prodMk continuous_id)
  have hspan : ∀ O : Set (ℝ × U m × U b), IsOpen O → (O ∩ P').Nonempty →
      Submodule.span ℝ (O ∩ P') = ⊤ := by
    intro O hO hne
    set O'' := (fun x : U N => Ψ (lift x)) ⁻¹' O
    have hO'' : IsOpen O'' := hO.preimage hΨc
    have heq : O ∩ P' = Ψ '' (lift '' (O'' ∩ (OP ∩ M))) := by
      ext v
      constructor
      · rintro ⟨hvO, x, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨lift y, ⟨y, ⟨hvO, hy⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, ⟨hyO, hy⟩, rfl⟩, rfl⟩
        exact ⟨hyO, lift y, ⟨y, hy, rfl⟩, rfl⟩
    have hne'' : (O'' ∩ (OP ∩ M)).Nonempty := by
      obtain ⟨v, hvO, x, ⟨y, hy, rfl⟩, rfl⟩ := hne
      exact ⟨y, hvO, hy⟩
    rw [heq, eq_top_iff]
    rintro v -
    have hv : Ψ.symm v ∈ Submodule.span ℝ (lift '' (O'' ∩ (OP ∩ M))) := by
      rw [span_lift_eq_top (hspanP O'' hO'' hne'')]; trivial
    have := Submodule.apply_mem_span_image_of_mem_span (Ψ : (ℝ × U N) →ₗ[ℝ] ℝ × U m × U b) hv
    simpa using this
  -- the quadric at each base point, in the coordinates `piQ`
  have hQ : ∀ a ∈ U₀, ∃ Q : U b →L[ℝ] U b →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧
      (∀ x, (∀ y, Q x y = 0) → x = 0) ∧
      ∀ v ∈ P', Q (Quadric.piQ f a v) (Quadric.piQ f a v) = 0 := by
    intro a ha
    obtain ⟨haΩ, -, m₂, b₂, A₂, Ω₂, f₂, W₂, hG₂, Q₂, hQs, hQn, hQ0⟩ := hUsub a ha
    have hrec := recentre (j := 2) (by norm_num) hG haΩ
    obtain ⟨rfl, rfl⟩ := graphDimEq (j := 2) (j' := 1) ⟨_, _, _, hrec⟩ ⟨_, _, _, hG₂⟩
    obtain ⟨Pm, S, ψ, -, -, -, -, hPs, hSk⟩ :=
      graphChangeFirst (j := 1) le_rfl (IsGraphAt.mono hrec one_le_two) hG₂
    refine ⟨Q₂.bilinearComp (S : U b →L[ℝ] U b) (S : U b →L[ℝ] U b), ?_, ?_, ?_⟩
    · intro x y; simp [hQs]
    · intro x hx
      apply S.injective
      rw [map_zero]
      apply hQn
      intro y
      obtain ⟨y', rfl⟩ := S.surjective y
      simpa using hx y'
    · rintro v ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      -- the normal coordinate at `param a`
      set q := param a
      set A' := A.trans (shearEquiv (fderiv ℝ f a))
      have hq : A (q - p) = (a, f a) := A_graphParam p A f a
      have hz : (A' (x - q)).2 = Quadric.piQ f a (Ψ (lift x)) := by
        have e1 : A (x - q) = A (x - p) - (a, f a) := by
          rw [← hq, ← map_sub]; congr 1; abel
        have e2 : A' (x - q) =
            ((A (x - q)).1, (A (x - q)).2 - fderiv ℝ f a (A (x - q)).1) := rfl
        rw [e2, e1, hΨlift, Quadric.piQ_apply]
        simp [one_smul]
      set z := A' (x - q) with hzdef
      have hsplit : x - q = A'.symm (z.1, 0) + A'.symm (0, z.2) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, hzdef,
          ContinuousLinearEquiv.symm_apply_apply]
      obtain ⟨s', hs'⟩ := hSk z.2
      have h2 : (A₂ (x - q)).2 = S z.2 := by
        rw [hsplit, hPs, hs', ← map_add, ContinuousLinearEquiv.apply_symm_apply]
        simp
      have := hQ0 x hx
      rw [h2, hz] at this
      simpa using this
  obtain ⟨Φ, hΦP, -⟩ := SecondCentre.localRayEquiv hd e γ h hUo hU0 (hf.mono hUΩ) hf0 hDf hJ
    hgraph hspan hQ
  refine ⟨Ψ.trans Φ, fun x hx => ?_⟩
  exact hΦP _ ⟨lift x, ⟨x, hx, rfl⟩, rfl⟩

end Aux

/-- **One patch** (paper's Lemma 6.5, all steps before the trace normalization). For an allowed
`(3, d)` and a patch `P` of `M` in the sense of `IsPatch`, some linear isomorphism
`B : ℝ × ℝ^N ≃ Herm₃(D)` carries the lift `(1, x)` of every point of `P` into `R₃(D)`, the real
multiples of trace-one idempotents. -/
theorem patchEquiv {N d : ℕ} (hd : Allowed 3 d) {M P : Set (U N)} (hP : IsPatch M P d) :
    ∃ B : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d, ∀ x ∈ P, (B (lift x) : Mat 3) ∈ rankOne 3 d := by
  rcases hd with ⟨-, rfl | rfl | rfl⟩ | ⟨-, rfl⟩
  · exact patchEquivAux (Or.inl ⟨by norm_num, Or.inl rfl⟩) embReal hP
  · exact patchEquivAux (Or.inl ⟨by norm_num, Or.inr (Or.inl rfl)⟩) embComplex hP
  · exact patchEquivAux (Or.inl ⟨by norm_num, Or.inr (Or.inr rfl)⟩) embQuat hP
  · exact patchEquivAux (Or.inr ⟨rfl, rfl⟩) embOct hP

end ProjectiveFaces.TwoCentre
