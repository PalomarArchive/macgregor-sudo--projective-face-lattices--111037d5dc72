module

public import ProjectiveFaces.TwoCentre.Main

/-!
# Non-vacuity of the patch hypotheses

The real model patch: in `ℝ⁵ ≅ ℝ² × ℝ³` the graph `M` of the quadratic map
`f(s) = (s₀², s₁², s₀s₁)` (the real `J(s)` in the coordinates `(H₁₁, H₂₂, H₂₁)`). It is a patch of
itself in the sense of `IsPatch` with `d = 1`: every nonempty relatively open part spans, the
centre `0` carries a `CentreChart`, and at every point the polarized determinant
`h₀k₁/2 + h₁k₀/2 - h₂k₂` vanishes on the normal coordinates of all points. So `patchEquiv`
applies to it.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.TwoCentre.Examples

open ProjectiveFacesTargets ProjectiveFaces.Minors ProjectiveFaces.Herm ProjectiveFaces.Scalar
  ProjectiveFaces.Graph ProjectiveFaces.TwoCentre Set Filter
open scoped _root_.Topology

/-- The bilinear map with `B(s, s) = (s₀², s₁², s₀s₁)`. -/
def Bl : U 2 →ₗ[ℝ] U 2 →ₗ[ℝ] U 3 :=
  LinearMap.mk₂ ℝ (fun s t : U 2 => ![s 0 * t 0, s 1 * t 1, (s 0 * t 1 + s 1 * t 0) / 2])
    (fun s s' t => by funext i; fin_cases i <;> simp <;> ring)
    (fun c s t => by funext i; fin_cases i <;> simp <;> ring)
    (fun s t t' => by funext i; fin_cases i <;> simp <;> ring)
    (fun c s t => by funext i; fin_cases i <;> simp <;> ring)

def B2 : U 2 →L[ℝ] U 2 →L[ℝ] U 3 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (U 2 →ₗ[ℝ] U 3) ≃ₗ[ℝ] (U 2 →L[ℝ] U 3)).toLinearMap ∘ₗ Bl)

theorem B2_apply (s t : U 2) :
    B2 s t = ![s 0 * t 0, s 1 * t 1, (s 0 * t 1 + s 1 * t 0) / 2] := rfl

theorem B2_symm (s t : U 2) : B2 s t = B2 t s := by
  rw [B2_apply, B2_apply]; funext i; fin_cases i <;> simp <;> ring

/-- The model graph. -/
def fM (s : U 2) : U 3 := B2 s s

theorem hasFDerivAt_fM (s : U 2) : HasFDerivAt fM (B2 s + B2.flip s) s := by
  have := (B2.hasFDerivAt (x := s)).clm_apply (hasFDerivAt_id s)
  show HasFDerivAt (fun y => B2 y y) _ s
  simpa using this

theorem fderiv_fM : fderiv ℝ fM = fun s => B2 s + B2.flip s :=
  funext fun s => (hasFDerivAt_fM s).fderiv

theorem secondDeriv_fM : secondDeriv fM = B2 + B2.flip := by
  unfold secondDeriv
  rw [fderiv_fM]
  exact ((B2.hasFDerivAt (x := 0)).add (B2.flip.hasFDerivAt (x := 0))).fderiv

theorem contDiff_fM : ContDiff ℝ 2 fM := B2.contDiff.clm_apply contDiff_id

/-- A chart `ℝ⁵ ≃ ℝ² × ℝ³`. -/
def eM : U 5 ≃L[ℝ] U 2 × U 3 :=
  (LinearEquiv.ofFinrankEq (U 5) (U 2 × U 3) (by simp)).toContinuousLinearEquiv

/-- The model set: the graph of `fM`. -/
def Mm : Set (U 5) := range fun s : U 2 => eM.symm (s, fM s)

theorem isGraph_Mm : IsGraphAt 2 Mm 0 eM univ fM univ := by
  refine ⟨isOpen_univ, mem_univ _, contDiff_fM.contDiffOn, by simp [fM], ?_, isOpen_univ,
    mem_univ _, ?_⟩
  · rw [fderiv_fM]; simp
  · ext x; simp [Mm]

/-- The polarized determinant on `(H₁₁, H₂₂, H₂₁)`. -/
def Ql : U 3 →ₗ[ℝ] U 3 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun h k : U 3 => (h 0 * k 1 + h 1 * k 0) / 2 - h 2 * k 2)
    (fun h h' k => by simp; ring) (fun c h k => by simp; ring)
    (fun h k k' => by simp; ring) (fun c h k => by simp; ring)

def Q3 : U 3 →L[ℝ] U 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (U 3 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (U 3 →L[ℝ] ℝ)).toLinearMap ∘ₗ Ql)

theorem Q3_apply (h k : U 3) : Q3 h k = (h 0 * k 1 + h 1 * k 0) / 2 - h 2 * k 2 := rfl

theorem nullAt_Mm {q : U 5} (hq : q ∈ Mm) : NullAt Mm Mm q := by
  obtain ⟨a, rfl⟩ := hq
  have hrec := recentre (j := 2) (by norm_num) isGraph_Mm (mem_univ a)
  have hq : graphParam 0 eM fM a = eM.symm (a, fM a) := by simp [graphParam]
  rw [hq] at hrec
  refine ⟨2, 3, _, _, _, _, IsGraphAt.mono hrec one_le_two, Q3, ?_, ?_, ?_⟩
  · intro x y; rw [Q3_apply, Q3_apply]; ring
  · intro x hx
    have h1 := hx ![0, 1, 0]
    have h2 := hx ![1, 0, 0]
    have h3 := hx ![0, 0, 1]
    simp [Q3_apply] at h1 h2 h3
    funext i; fin_cases i <;> simp <;> linarith
  · rintro _ ⟨s, rfl⟩
    have hz : ((eM.trans (shearEquiv (fderiv ℝ fM a))) (eM.symm (s, fM s) - eM.symm (a, fM a))).2
        = B2 (s - a) (s - a) := by
      rw [← map_sub, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
      change ((s, fM s) - (a, fM a)).2 - fderiv ℝ fM a ((s, fM s) - (a, fM a)).1 = _
      simp only [Prod.fst_sub, Prod.snd_sub]
      rw [fderiv_fM]
      simp only [fM, add_apply, ContinuousLinearMap.flip_apply, map_sub,
        sub_apply]
      abel
    rw [hz, Q3_apply, B2_apply]
    simp
    ring

/-- A set whose lift spans `ℝ × ℝ^N` affinely spans `ℝ^N`. -/
theorem affineSpan_eq_top_of_span_lift {N : ℕ} {T : Set (U N)}
    (h : Submodule.span ℝ (lift '' T) = ⊤) : affineSpan ℝ T = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : ((1 : ℝ), x) ∈ Submodule.span ℝ (lift '' T) := by rw [h]; trivial
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hx
  choose t ht hgt using fun i => (g i).2
  have hfst : ∑ i, c i = 1 := by
    have := congrArg Prod.fst hg
    simpa [Prod.fst_sum, ← hgt, lift] using this
  have hsnd : ∑ i, c i • t i = x := by
    have := congrArg Prod.snd hg
    simpa [Prod.snd_sum, ← hgt, lift] using this
  have hmem := affineCombination_mem_affineSpan (s := Finset.univ) (k := ℝ) hfst t
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hfst, hsnd] at hmem
  exact affineSpan_mono ℝ (by rintro _ ⟨i, rfl⟩; exact ht i) hmem

theorem span_Mm {O : Set (U 5)} (hO : IsOpen O) (hne : (O ∩ Mm).Nonempty) :
    affineSpan ℝ (O ∩ Mm) = ⊤ := by
  apply affineSpan_eq_top_of_span_lift
  by_contra htop
  obtain ⟨ψ, hψ0, hψ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 htop)
  obtain ⟨_, hxO, s₀, rfl⟩ := hne
  set param : U 2 → U 5 := fun s => eM.symm (s, fM s) with hparam
  have hpc : Continuous param := eM.symm.continuous.comp (continuous_id.prodMk contDiff_fM.continuous)
  -- vanishing on lifts of points near `s₀`
  have hvan : ∀ s, param s ∈ O → ψ (lift (param s)) = 0 := fun s hs =>
    hψ (Submodule.subset_span ⟨param s, ⟨hs, s, rfl⟩, rfl⟩)
  let ℓ1 : U 2 →ₗ[ℝ] ℝ := ψ ∘ₗ (LinearMap.inr ℝ ℝ (U 5)) ∘ₗ
    (eM.symm : (U 2 × U 3) →L[ℝ] U 5).toLinearMap ∘ₗ LinearMap.inl ℝ (U 2) (U 3)
  let ℓ2 : U 3 →ₗ[ℝ] ℝ := ψ ∘ₗ (LinearMap.inr ℝ ℝ (U 5)) ∘ₗ
    (eM.symm : (U 2 × U 3) →L[ℝ] U 5).toLinearMap ∘ₗ LinearMap.inr ℝ (U 2) (U 3)
  set c := ψ ((1 : ℝ), (0 : U 5))
  have hdec : ∀ s, ψ (lift (param s)) = c + ℓ1 s + ℓ2 (B2 s s) := by
    intro s
    have : lift (param s) = ((1 : ℝ), (0 : U 5)) + ((0 : ℝ), eM.symm (s, 0)) +
        ((0 : ℝ), eM.symm (0, fM s)) := by
      ext1
      · simp [lift]
      · simp only [lift, hparam, Prod.snd_add, zero_add]
        rw [← map_add]; simp
    rw [this, map_add, map_add]
    rfl
  -- along each direction, the quadratic and linear parts vanish
  have hdir : ∀ v : U 2, ℓ2 (B2 v v) = 0 ∧ ℓ1 v + ℓ2 (B2 s₀ v) + ℓ2 (B2 v s₀) = 0 := by
    intro v
    have hO' : IsOpen (param ⁻¹' O) := hO.preimage hpc
    have hcp : Continuous fun t : ℝ => s₀ + t • v := by fun_prop
    have hcm : Continuous fun t : ℝ => s₀ - t • v := by fun_prop
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), s₀ + t • v ∈ param ⁻¹' O ∧ s₀ - t • v ∈ param ⁻¹' O :=
      ((hcp.tendsto 0).eventually_mem (by simpa using hO'.mem_nhds hxO)).and
        ((hcm.tendsto 0).eventually_mem (by simpa using hO'.mem_nhds hxO))
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    have ht0 : t ≠ 0 := ht
    have e0 := hdec s₀
    have ep := hdec (s₀ + t • v)
    have em := hdec (s₀ - t • v)
    rw [hvan _ hxO] at e0
    rw [hvan _ h1] at ep
    rw [hvan _ h2] at em
    simp only [map_add, map_sub, map_smul, add_apply,
      sub_apply, smul_apply, smul_eq_mul] at ep em
    have hX : t ^ 2 * ℓ2 (B2 v v) = 0 := by linear_combination -(ep + em - 2 * e0) / 2
    have hX' : ℓ2 (B2 v v) = 0 := by
      rcases mul_eq_zero.1 hX with h | h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) ht0
      · exact h
    refine ⟨hX', ?_⟩
    have hY : t * (ℓ1 v + ℓ2 (B2 s₀ v) + ℓ2 (B2 v s₀)) = 0 := by
      linear_combination -(ep - em) / 2
    exact (mul_eq_zero.1 hY).resolve_left ht0
  have hb1 : B2 ![1, 0] ![1, 0] = ![1, 0, 0] := by
    rw [B2_apply]; funext i; fin_cases i <;> simp
  have hb2 : B2 ![0, 1] ![0, 1] = ![0, 1, 0] := by
    rw [B2_apply]; funext i; fin_cases i <;> simp
  have hb3 : B2 ![1, 1] ![1, 1] = ![1, 1, 1] := by
    rw [B2_apply]; funext i; fin_cases i <;> simp
  have hℓ2 : ∀ k, ℓ2 k = 0 := by
    intro k
    have hk : k = k 0 • ![1, 0, 0] + k 1 • ![0, 1, 0] +
        k 2 • (![1, 1, 1] - ![1, 0, 0] - ![0, 1, 0]) := by
      funext i; fin_cases i <;> simp
    have a1 := (hdir ![1, 0]).1
    have a2 := (hdir ![0, 1]).1
    have a3 := (hdir ![1, 1]).1
    rw [hb1] at a1; rw [hb2] at a2; rw [hb3] at a3
    rw [hk, map_add, map_add, map_smul, map_smul, map_smul, map_sub, map_sub, a1, a2, a3]
    simp
  have hℓ1 : ∀ v, ℓ1 v = 0 := by
    intro v
    have := (hdir v).2
    rwa [hℓ2, hℓ2, add_zero, add_zero] at this
  have hc : c = 0 := by
    have := hdec s₀
    rw [hvan _ hxO, hℓ1, hℓ2] at this
    linarith
  apply hψ0
  refine LinearMap.ext fun ⟨w, x⟩ => ?_
  show ψ (w, x) = 0
  have hx : ((w, x) : ℝ × U 5) = w • ((1 : ℝ), (0 : U 5)) +
      ((0 : ℝ), eM.symm ((eM x).1, 0)) + ((0 : ℝ), eM.symm (0, (eM x).2)) := by
    ext1
    · simp
    · simp only [Prod.smul_snd, smul_zero, Prod.snd_add, zero_add]
      rw [← map_add]; simp
  rw [hx, map_add, map_add, map_smul]
  change w • c + ℓ1 (eM x).1 + ℓ2 (eM x).2 = 0
  rw [hc, hℓ1, hℓ2]; simp

/-- The column map `s ↦ (s₀, s₁)` into `ℝ² ⊆ D²`. -/
def σM : U 2 →ₗ[ℝ] (Fin 2 → Coef) :=
  LinearMap.pi fun i => (LinearMap.proj i).smulRight Scalar.cone

theorem σM_apply (s : U 2) (i : Fin 2) : σM s i = s i • Scalar.cone := rfl

/-- The coordinates `(H₁₁, H₂₂, H₂₁)` of a Hermitian `2 × 2` matrix. -/
def χM : Mat 2 →ₗ[ℝ] U 3 where
  toFun X := ![(X 0 0).1.re, (X 1 1).1.re, (X 1 0).1.re]
  map_add' X Y := by funext i; fin_cases i <;> simp
  map_smul' c X := by funext i; fin_cases i <;> simp

theorem coef_one_eq {x : Coef} (hx : x ∈ coef 1) : x = x.1.re • Scalar.cone := by
  obtain ⟨h2, hi, hj, hk⟩ := mem_coef_one.1 hx
  ext <;> simp [Scalar.cone, h2, hi, hj, hk]

theorem centreChart_Mm : CentreChart Mm 0 1 := by
  refine ⟨2, 3, fM, ⟨eM, univ, univ, isGraph_Mm⟩, σM, χM, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h
    funext i
    have := congrArg (fun c => (c i).1.re) h
    simpa [σM_apply, Scalar.cone] using this
  · ext c
    constructor
    · rintro ⟨s, rfl⟩ i
      exact smul_cone_mem_coef le_rfl _
    · intro hc
      refine ⟨fun i => (c i).1.re, funext fun i => ?_⟩
      rw [σM_apply]; exact (coef_one_eq (hc i)).symm
  · intro X hX Y hY hXY
    have h0 := congrFun hXY 0
    have h1 := congrFun hXY 1
    have h2 := congrFun hXY 2
    simp [χM] at h0 h1 h2
    have hXc : ∀ i j, X i j = (X i j).1.re • Scalar.cone := fun i j => coef_one_eq (hX.1 i j)
    have hYc : ∀ i j, Y i j = (Y i j).1.re • Scalar.cone := fun i j => coef_one_eq (hY.1 i j)
    have h01 : (X 0 1).1.re = (Y 0 1).1.re := by
      rw [hX.2 1 0, hY.2 1 0]; simp [cconj, h2]
    funext i j
    rw [hXc i j, hYc i j]
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h01]
  · rw [eq_univ_iff_forall]
    intro w
    refine ⟨!![w 0 • Scalar.cone, w 2 • Scalar.cone; w 2 • Scalar.cone, w 1 • Scalar.cone], ⟨fun i j => ?_, fun i j => ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases j <;> exact smul_cone_mem_coef le_rfl _
    · fin_cases i <;> fin_cases j <;> simp [cconj, Scalar.cone]
    · funext i; fin_cases i <;> simp [χM, Scalar.cone]
  · intro s
    rw [secondDeriv_fM]
    funext i
    fin_cases i <;> simp [χM, Jmap, σM_apply, B2_apply, cmul, cconj, Scalar.cone] <;> ring

theorem isPatch_Mm : IsPatch Mm Mm 1 := by
  refine ⟨⟨univ, isOpen_univ, (univ_inter _).symm⟩, fun O hO hne => ?_, 0, ?_, centreChart_Mm, ?_⟩
  · exact span_Mm hO hne
  · exact ⟨0, by simp [fM]⟩
  · exact eventually_nhdsWithin_of_forall fun q hq => nullAt_Mm hq

/-- Non-vacuity of `patchEquiv`. -/
example : ∃ B : (ℝ × U 5) ≃ₗ[ℝ] hermSub 3 1, ∀ x ∈ Mm, (B (lift x) : Mat 3) ∈ rankOne 3 1 :=
  patchEquiv (Or.inl ⟨by norm_num, Or.inl rfl⟩) isPatch_Mm

/-- Junk-value check: the dimension conclusion of `twoCentre` has content; in `ℝ⁴` no compact
convex body satisfies its hypotheses for the real case `d = 1` (which would force `N = 5`). -/
example (K : Set (U 4)) (hK : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤)
    (hMc : IsCompact (Set.extremePoints ℝ K)) (hMconn : IsConnected (Set.extremePoints ℝ K))
    {j : WithTop ℕ∞} {m : ℕ} (hM : Embedded j (Set.extremePoints ℝ K) m)
    (hcover : ∀ x ∈ Set.extremePoints ℝ K, ∃ P : Set (U 4), x ∈ P ∧
      IsPatch (Set.extremePoints ℝ K) P 1) : False := by
  have := (twoCentre (Or.inl ⟨by norm_num, Or.inl rfl⟩) K hK hcv hfull hMc hMconn hM hcover).1
  omega

end ProjectiveFaces.TwoCentre.Examples
