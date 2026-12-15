module

public import ProjectiveFaces.Quadric.Basic

/-!
# Smooth choice of the projected quadric from finitely many values

First step of the proof of the paper's Lemma 6.5. Suppose that for every `a` near `0` some nonzero
quadratic form `Q_a` on `N ≅ V / T̂_q` vanishes on the projections `π_a(P)` of a set `P` containing
the graph near the centre. A quadratic form vanishing on all `f(t s)` vanishes on all `J(s)`,
hence is a multiple of `det` (`Division.nullQuadratic`). Finitely many values `Q(J(sᵢ))`
together with `Q(I)` therefore determine a symmetric form, and so do the values at the projections
of the fixed points `(1, t₀ sᵢ, f(t₀ sᵢ))` of `P`, for small `t₀ > 0` and `a` near `0`. Normalizing
`Q_a(I) = 1` makes `a ↦ Q_a` the `C¹` solution of an invertible linear system, with `Q_0 = det`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Quadric

open CompositionAlgebra ProjectiveFaces.SpinBasic Filter Asymptotics Set
open scoped _root_.Topology

variable {S N : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]


/-! ### The limit along rays and forms vanishing on the null cone -/

section Helpers

variable [Nontrivial C] (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C)

/-- Along each ray, `f(t s) / t²` tends to `J(s)` as `t → 0` (second-order Taylor formula). -/
theorem rayLimit {f : S → N} (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 = 0) (hDf : fderiv ℝ f 0 = 0)
    (hJ : ∀ s t, fderiv ℝ (fderiv ℝ f) 0 s t = (2 : ℝ) • h.symm (Jpair (γ s) (γ t))) (s : S) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • f (t • s)) (𝓝[≠] 0) (𝓝 (h.symm (J (γ s)))) := by
  have hT := ProjectiveFaces.Jet.taylorTwo hf hf0 hDf
  have hk : Tendsto (fun t : ℝ => t • s) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • s) (𝓝 0) (𝓝 ((0 : ℝ) • s)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := hT.comp_tendsto hk
  have h2 : (fun t : ℝ => ‖t • s‖ ^ 2) =O[𝓝[≠] 0] (fun t : ℝ => t ^ 2) := by
    refine isBigO_of_le' (c := ‖s‖ ^ 2) _ (fun t => le_of_eq ?_)
    simp only [norm_pow, norm_smul, norm_mul, norm_norm]
    ring
  have h3 := (h1.trans_isBigO h2).tendsto_inv_smul_nhds_zero
  have h4 := h3.add_const (h.symm (J (γ s)))
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [Function.comp_apply, map_smul, hJ, Jpair_self, smul_sub, smul_smul]
  have e : ((t ^ 2)⁻¹ * (1 / 2 * 2)) • h.symm (J (t • γ s)) = h.symm (J (γ s)) := by
    rw [J_smul, map_smul, smul_smul,
      show (t ^ 2)⁻¹ * (1 / 2 * 2) * t ^ 2 = 1 by field_simp, one_smul]
  rw [e, sub_add_cancel]

/-- A symmetric form on `N` whose diagonal vanishes on every `J(s)` is a multiple of `β`:
`Q(x, x) = Q(I, I) det x` (`Division.nullQuadratic`). -/
theorem nullForm {Q : N →L[ℝ] N →L[ℝ] ℝ} (hQ : ∀ s : S, Q (h.symm (J (γ s))) (h.symm (J (γ s))) = 0)
    (x : N) : Q x x = Q (h.symm one) (h.symm one) * beta (h x) (h x) := by
  let B : LinearMap.BilinMap ℝ (Herm2 C) ℝ :=
    (ContinuousLinearMap.toLinearMap₁₂ Q).compl₁₂ (h.symm : Herm2 C →ₗ[ℝ] N)
      (h.symm : Herm2 C →ₗ[ℝ] N)
  have hB : ∀ n m, B n m = Q (h.symm n) (h.symm m) := fun _ _ => rfl
  have key := ProjectiveFaces.Division.nullQuadratic B.toQuadraticMap (fun c => by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hB]
    simpa using hQ (γ.symm c)) (h x)
  rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinMap.toQuadraticMap_apply, hB, hB,
    LinearEquiv.symm_apply_apply] at key
  rw [key, beta_self]

/-- A symmetric form vanishing on all graph values `f(s)`, `s` near `0`, vanishes on every
`J(s)`. -/
theorem form_null_of_graph {f : S → N} {U : Set S} (hU : U ∈ 𝓝 (0 : S))
    (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 = 0) (hDf : fderiv ℝ f 0 = 0)
    (hJ : ∀ s t, fderiv ℝ (fderiv ℝ f) 0 s t = (2 : ℝ) • h.symm (Jpair (γ s) (γ t)))
    {Q : N →L[ℝ] N →L[ℝ] ℝ} (hQ : ∀ s ∈ U, Q (f s) (f s) = 0) (s : S) :
    Q (h.symm (J (γ s))) (h.symm (J (γ s))) = 0 := by
  have hlim := rayLimit γ h hf hf0 hDf hJ s
  have hc : Tendsto (fun t : ℝ => Q ((t ^ 2)⁻¹ • f (t • s)) ((t ^ 2)⁻¹ • f (t • s))) (𝓝[≠] 0)
      (𝓝 (Q (h.symm (J (γ s))) (h.symm (J (γ s))))) :=
    ((Q.continuous.clm_apply continuous_id).tendsto _).comp hlim
  have hk : Tendsto (fun t : ℝ => t • s) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • s) (𝓝 0) (𝓝 ((0 : ℝ) • s)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
  filter_upwards [hk hU] with t ht
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hQ _ ht]
  ring

end Helpers



/-- `a ↦ π_a(v)` is `C¹` where `f` is `C²`. -/
theorem piQ_contDiffOn {f : S → N} {U : Set S} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (v : ℝ × S × N) : ContDiffOn ℝ 1 (fun a => piQ f a v) U := by
  unfold piQ
  have h1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_num)
  have h2 : ContDiffOn ℝ 1 (fun a => fderiv ℝ f a) U := hf.fderiv_of_isOpen hU (by norm_num)
  exact (contDiffOn_const.sub (contDiffOn_const.smul h1)).sub
    (h2.clm_apply (contDiffOn_const.sub (contDiffOn_const.smul contDiffOn_id)))

/-- **Smooth choice of the projected quadric** (paper, proof of Lemma 6.5, first paragraph).

Coordinates: `γ : S ≃ D²`, `h : N ≃ Herm₂(D)`. The map `f` is `C²` on an open `U ∋ 0`, with
`f 0 = 0`, `Df(0) = 0` and `D²f(0)(s, t) = 2 J(s, t)`; the set `P ⊆ ℝ × S × N` contains the graph
points `(1, s, f s)`, `s ∈ U`; for every `a ∈ U` some nonzero symmetric bilinear form on `N`
vanishes on the diagonal at every projection `π_a(v)`, `v ∈ P`.

Conclusion: on an open `U' ⊆ U` containing `0` there is a `C¹` family `q a` of symmetric forms with
`q a (I, I) = 1`, vanishing at the projections of `P`, such that every symmetric form vanishing at
those projections is `Q(I, I) • q a`; and `q 0` is the polarization `β` of `det`. In particular
`det H = 0` at every point `(w, s, H)` of `P`. -/
theorem finiteQuadric [Nontrivial C] [FiniteDimensional ℝ S] [FiniteDimensional ℝ N]
    (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C) {f : S → N} {U : Set S} (hU : IsOpen U)
    (hU0 : (0 : S) ∈ U) (hf : ContDiffOn ℝ 2 f U) (hf0 : f 0 = 0) (hDf : fderiv ℝ f 0 = 0)
    (hJ : ∀ s t, fderiv ℝ (fderiv ℝ f) 0 s t = (2 : ℝ) • h.symm (Jpair (γ s) (γ t)))
    {P : Set (ℝ × S × N)} (hgraph : ∀ s ∈ U, ((1 : ℝ), s, f s) ∈ P)
    (hQ : ∀ a ∈ U, ∃ Q : N →L[ℝ] N →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧ Q ≠ 0 ∧
      ∀ v ∈ P, Q (piQ f a v) (piQ f a v) = 0) :
    ∃ U' ⊆ U, IsOpen U' ∧ (0 : S) ∈ U' ∧ ∃ q : S → N →L[ℝ] N →L[ℝ] ℝ, ContDiffOn ℝ 1 q U' ∧
      (∀ x y, q 0 x y = beta (h x) (h y)) ∧
      ∀ a ∈ U', (∀ x y, q a x y = q a y x) ∧ q a (h.symm one) (h.symm one) = 1 ∧
        (∀ v ∈ P, q a (piQ f a v) (piQ f a v) = 0) ∧
        ∀ Q : N →L[ℝ] N →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) →
          (∀ v ∈ P, Q (piQ f a v) (piQ f a v) = 0) → Q = Q (h.symm one) (h.symm one) • q a := by
  classical
  set e : N := h.symm one with he
  have hfa : ContDiffAt ℝ 2 f 0 := hf.contDiffAt (hU.mem_nhds hU0)
  -- coordinates on the space of bilinear forms
  set d := Module.finrank ℝ (N →L[ℝ] N →L[ℝ] ℝ) with hd
  let ιs : (N →L[ℝ] N →L[ℝ] ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (E := N →L[ℝ] N →L[ℝ] ℝ) (F := Fin d → ℝ)
      (Module.finrank_fin_fun ℝ).symm
  -- finitely many values `Q(J(xᵢ))` separate the forms vanishing at `I`
  let Ψ₀ : (N →L[ℝ] N →L[ℝ] ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun Q s => Q (h.symm (J (γ s))) (h.symm (J (γ s)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨k, xs, hxs⟩ := ProjectiveFaces.FiniteTests.independentTests (LinearMap.range Ψ₀)
  have hsep : ∀ Q : N →L[ℝ] N →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) → Q e e = 0 →
      (∀ i, Q (h.symm (J (γ (xs i)))) (h.symm (J (γ (xs i)))) = 0) → Q = 0 := by
    intro Q hsym h1 h2
    have h3 : Ψ₀ Q = 0 := hxs (Ψ₀ Q) ⟨Q, rfl⟩ h2
    have h4 : ∀ s, Q (h.symm (J (γ s))) (h.symm (J (γ s))) = 0 := fun s => congrFun h3 s
    refine form_eq_zero_of_diag hsym fun x => ?_
    rw [nullForm γ h h4 x, ← he, h1, zero_mul]
  -- the test system at a list of points
  let T : (Fin k → N) → (Fin d → ℝ) →L[ℝ] ℝ × (Fin k → ℝ) × (Fin d → ℝ) := fun z =>
    (((ContinuousLinearMap.apply ℝ ℝ e).comp (ContinuousLinearMap.apply ℝ (N →L[ℝ] ℝ) e)).prod
      ((ContinuousLinearMap.pi fun i => (ContinuousLinearMap.apply ℝ ℝ (z i)).comp
          (ContinuousLinearMap.apply ℝ (N →L[ℝ] ℝ) (z i))).prod
        ((ιs : (N →L[ℝ] N →L[ℝ] ℝ) →L[ℝ] (Fin d → ℝ)).comp (ContinuousLinearMap.id ℝ _ -
          (ContinuousLinearMap.flipₗᵢ ℝ N N ℝ).toContinuousLinearMap)))).comp
      (ιs.symm : (Fin d → ℝ) →L[ℝ] (N →L[ℝ] N →L[ℝ] ℝ))
  have hT : ∀ z w, T z w = (ιs.symm w e e, fun i => ιs.symm w (z i) (z i),
      ιs (ιs.symm w - (ιs.symm w).flip)) := fun _ _ => rfl
  have hTsmooth : ContDiff ℝ ⊤ T := by
    refine contDiff_clm_apply_iff.2 fun w => ?_
    simp only [hT]
    refine contDiff_const.prodMk (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_const)
    have hev : ContDiff ℝ ⊤ (fun z : Fin k → N => z i) := contDiff_apply ℝ (fun _ => N) i
    exact ((ιs.symm w).contDiff.comp hev).clm_apply hev
  -- zero of the test system
  have hTzero : ∀ z w, T z w = 0 ↔ (∀ x y, ιs.symm w x y = ιs.symm w y x) ∧
      ιs.symm w e e = 0 ∧ ∀ i, ιs.symm w (z i) (z i) = 0 := by
    intro z w
    rw [hT]
    simp only [Prod.mk_eq_zero, funext_iff, Pi.zero_apply, map_eq_zero_iff _ ιs.injective]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x y => ?_, h1, h2⟩
      have := congrArg (fun T : N →L[ℝ] N →L[ℝ] ℝ => T x y) h3
      simp only [sub_apply, ContinuousLinearMap.flip_apply] at this
      exact sub_eq_zero.mp this
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h3, by ext x y; simp [h1 x y]⟩
  -- injectivity in the limit and after scaling
  have hlimInj : Function.Injective (T fun i => h.symm (J (γ (xs i)))) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨h1, h2, h3⟩ := (hTzero _ w).1 hw
    have := hsep _ h1 h2 h3
    simpa using congrArg ιs this
  have hscale : ∀ (z : Fin k → N) (c : ℝ), Function.Injective (T fun i => c • z i) →
      Function.Injective (T z) := by
    intro z c hinj
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨h1, h2, h3⟩ := (hTzero _ w).1 hw
    exact (injective_iff_map_eq_zero _).1 hinj w ((hTzero _ w).2 ⟨h1, h2, fun i => by simp [h3 i]⟩)
  -- choose the scale `t₀`
  have hray : Tendsto (fun t : ℝ => T fun i => (t ^ 2)⁻¹ • f (t • xs i)) (𝓝[≠] 0)
      (𝓝 (T fun i => h.symm (J (γ (xs i))))) :=
    (hTsmooth.continuous.tendsto _).comp
      (tendsto_pi_nhds.2 fun i => rayLimit γ h hfa hf0 hDf hJ (xs i))
  have hk : ∀ i, Tendsto (fun t : ℝ => t • xs i) (𝓝[≠] 0) (𝓝 0) := by
    intro i
    have : Tendsto (fun t : ℝ => t • xs i) (𝓝 0) (𝓝 ((0 : ℝ) • xs i)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Function.Injective (T fun i => (t ^ 2)⁻¹ • f (t • xs i)) ∧
      ∀ i, t • xs i ∈ U :=
    (hray.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem hlimInj)).and
      (eventually_all.2 fun i => hk i (hU.mem_nhds hU0))
  obtain ⟨t₀, ht₀inj, ht₀U⟩ := hev.exists
  set v : Fin k → ℝ × S × N := fun i => ((1 : ℝ), t₀ • xs i, f (t₀ • xs i)) with hv
  have hvP : ∀ i, v i ∈ P := fun i => hgraph _ (ht₀U i)
  set L : S → (Fin d → ℝ) →L[ℝ] ℝ × (Fin k → ℝ) × (Fin d → ℝ) :=
    fun a => T fun i => piQ f a (v i) with hL
  have hL0 : Function.Injective (L 0) := by
    have : (fun i => piQ f 0 (v i)) = fun i => f (t₀ • xs i) := by
      funext i; rw [piQ_zero hf0 hDf]
    simp only [hL, this]
    exact hscale _ _ ht₀inj
  have hLc : ContDiffOn ℝ 1 L U :=
    (hTsmooth.of_le le_top).comp_contDiffOn
      (contDiffOn_pi.2 fun i => piQ_contDiffOn hU hf (v i))
  obtain ⟨U₁, hU₁U, hU₁o, hU₁0, R, hRc, hR⟩ :=
    ProjectiveFaces.FiniteTests.invertMinor hU hU0 hLc hL0
  set y₀ : ℝ × (Fin k → ℝ) × (Fin d → ℝ) := (1, 0, 0) with hy₀
  set q : S → N →L[ℝ] N →L[ℝ] ℝ := fun a => ιs.symm (R a y₀) with hq
  -- values of the system on forms vanishing on the projections
  have hLval : ∀ a, ∀ Q : N →L[ℝ] N →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) →
      (∀ w ∈ P, Q (piQ f a w) (piQ f a w) = 0) → L a (ιs Q) = Q e e • y₀ := by
    intro a Q hsym hvan
    simp only [hL, hT, ContinuousLinearEquiv.symm_apply_apply, hy₀, Prod.smul_mk, smul_zero,
      smul_eq_mul, mul_one]
    refine Prod.ext rfl (Prod.ext (funext fun i => hvan _ (hvP i)) ?_)
    simp only
    rw [show Q - Q.flip = 0 by ext x y; simp [hsym x y], map_zero]
  have hRL : ∀ a ∈ U₁, ∀ z, R a (L a z) = z := fun a ha z =>
    congrArg (fun F : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) => F z) (hR a ha).1
  -- the normalized solution at each `a`
  have hsol : ∀ a ∈ U₁, ∃ Q : N →L[ℝ] N →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧ Q e e = 1 ∧
      (∀ w ∈ P, Q (piQ f a w) (piQ f a w) = 0) ∧ q a = Q := by
    intro a ha
    obtain ⟨Qa, hsym, hne, hvan⟩ := hQ a (hU₁U ha)
    have hee : Qa e e ≠ 0 := by
      intro h0
      apply hne
      have h1 := hLval a Qa hsym hvan
      rw [h0, zero_smul] at h1
      have := (hR a ha).2 (h1.trans (map_zero (L a)).symm)
      simpa using this
    refine ⟨(Qa e e)⁻¹ • Qa, fun x y => by simp [hsym x y], by simp [hee],
      fun w hw => by simp [hvan w hw], ?_⟩
    have h1 : L a (ιs ((Qa e e)⁻¹ • Qa)) = y₀ := by
      rw [hLval a _ (fun x y => by simp [hsym x y]) (fun w hw => by simp [hvan w hw])]
      simp [hee]
    simp only [hq, ← h1, hRL a ha, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨U₁, hU₁U, hU₁o, hU₁0, q, ?_, ?_, fun a ha => ?_⟩
  · exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Fin d → ℝ)
      (F := N →L[ℝ] N →L[ℝ] ℝ) (ιs.symm : (Fin d → ℝ) →L[ℝ] (N →L[ℝ] N →L[ℝ] ℝ))).comp_contDiffOn
      (hRc.clm_apply contDiffOn_const)
  · obtain ⟨Q₀, hsym, hee, hvan, hq0⟩ := hsol 0 hU₁0
    have hgr : ∀ s ∈ U, Q₀ (f s) (f s) = 0 := by
      intro s hs
      have := hvan _ (hgraph s hs)
      rwa [piQ_zero hf0 hDf] at this
    have hnull := form_null_of_graph γ h (hU.mem_nhds hU0) hfa hf0 hDf hJ hgr
    have hdiag : ∀ x, Q₀ x x = beta (h x) (h x) := by
      intro x
      rw [nullForm γ h hnull x, ← he, hee, one_mul]
    intro x y
    rw [hq0]
    have e1 := hdiag (x + y)
    have e2 := hdiag x
    have e3 := hdiag y
    simp only [map_add, add_apply, beta_add_right] at e1
    rw [beta_symm (h x + h y), beta_symm (h x + h y), beta_add_right, beta_add_right] at e1
    have s1 := hsym x y
    have s2 := beta_symm (h x) (h y)
    linarith
  · obtain ⟨Qa, hsym, hee, hvan, hqa⟩ := hsol a ha
    rw [hqa]
    refine ⟨hsym, hee, hvan, fun Q hQs hQv => ?_⟩
    have h1 := hLval a Q hQs hQv
    have h2 := hLval a Qa hsym hvan
    rw [hee, one_smul] at h2
    rw [← h2, ← map_smul, ← map_smul] at h1
    exact ιs.injective ((hR a ha).2 h1)

end ProjectiveFaces.Quadric
