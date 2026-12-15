module

public import ProjectiveFaces.Variation.Tangent

/-!
# Two zeros approaching one point (proof of Lemma 6.6, "Now let two zeros approach `p`")

Let `p` be an extreme point with a `C²` local graph `s ↦ p + A⁻¹(s, f s)` of `M = ext K`, and
`v ≠ 0`. Hypothesis (a) gives supports `f_t ∈ E` vanishing at `p` and at `p_t = p + A⁻¹(tv, f(tv))`;
compactness of `E` gives a limit `F ∈ E` along `t_n → 0⁺` (`coalesce`). Then

* `coalesce_hess`: the Hessian of `F` at `p` vanishes on `(v, v)`;
* `coalesce_tangent`: every tangent vector of `E` at `F` annihilates `A⁻¹(v, 0)`.
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter Asymptotics ProjectiveFacesTargets ProjectiveFaces.SupportBase
  ProjectiveFaces.SupportData ProjectiveFaces.Graph ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

theorem continuous_linEval₂ : Continuous fun z : (ℝ × U N) × U N => linEval z.1 z.2 := by
  unfold linEval; fun_prop

/-- **Coalescing zeros.** Supports vanishing at `p` and `p_{t_n}`, converging to `F ∈ E`. -/
theorem coalesce {m b : ℕ} {K : Set (U N)} {c : U N} (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) {p : U N} (hp : p ∈ K.extremePoints ℝ)
    {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)}
    (hg : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W) {v : U m} (hv : v ≠ 0) :
    ∃ F ∈ supportFamily K c, affEval F p = 0 ∧ ∃ (τ : ℕ → ℝ) (x : ℕ → ℝ × U N),
      (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 F) ∧
      ∀ n, x n ∈ supportFamily K c ∧ affEval (x n) p = 0 ∧
        affEval (x n) (graphParam p A f (τ n • v)) = 0 ∧
        graphParam p A f (τ n • v) ∈ K.extremePoints ℝ := by
  classical
  set M := K.extremePoints ℝ with hMdef
  set E := supportFamily K c with hEdef
  obtain ⟨O, hO, hdiag, hO'⟩ := ha
  -- the points `p_t` stay in the chart and in `O` for small `t`
  have hsv : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      tendsto_id.smul tendsto_const_nhds
    simpa using this
  have hpar : Tendsto (fun t : ℝ => graphParam p A f (t • v)) (𝓝 0) (𝓝 p) := by
    have h1 := (IsGraphAt.continuousOn_param hg).continuousAt (hg.1.mem_nhds hg.2.1)
    have h2 := h1.tendsto.comp hsv
    rwa [graphParam_zero p A hg.2.2.2.1] at h2
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ ε, ε ∈ E ∧ affEval ε p = 0 ∧
      affEval ε (graphParam p A f (t • v)) = 0 ∧ graphParam p A f (t • v) ∈ M := by
    have hΩ : ∀ᶠ t in 𝓝 (0 : ℝ), t • v ∈ Ω := hsv.eventually (hg.1.mem_nhds hg.2.1)
    have hOt : ∀ᶠ t in 𝓝 (0 : ℝ), (p, graphParam p A f (t • v)) ∈ O :=
      (tendsto_const_nhds.prodMk_nhds hpar).eventually (hO.mem_nhds (hdiag p hp))
    filter_upwards [nhdsWithin_le_nhds hΩ, nhdsWithin_le_nhds hOt, self_mem_nhdsWithin]
      with t h1 h2 h3
    have hM := (IsGraphAt.param_mem hg h1).1
    have hne : p ≠ graphParam p A f (t • v) := by
      intro heq
      have := congrArg (graphCoord p A) heq
      rw [graphCoord_param] at this
      simp only [graphCoord, sub_self, map_zero, Prod.fst_zero] at this
      exact hv ((smul_eq_zero.1 this.symm).resolve_left (ne_of_gt h3))
    obtain ⟨ε, hε, h0, h1⟩ := hO' p hp _ hM h2 hne
    exact ⟨ε, hε, h0, h1, hM⟩
  obtain ⟨t₀, ε₀, hε₀, -⟩ := hev.exists
  let X : ℝ → ℝ × U N := fun t =>
    if h : ∃ ε, ε ∈ E ∧ affEval ε p = 0 ∧ affEval ε (graphParam p A f (t • v)) = 0 ∧
      graphParam p A f (t • v) ∈ M
    then h.choose else ε₀
  have hXE : ∀ t, X t ∈ E := fun t => by
    simp only [X]; split_ifs with h
    · exact h.choose_spec.1
    · exact hε₀
  have hXP : ∀ᶠ t in 𝓝[>] (0 : ℝ), X t ∈ E ∧ affEval (X t) p = 0 ∧
      affEval (X t) (graphParam p A f (t • v)) = 0 ∧ graphParam p A f (t • v) ∈ M := by
    filter_upwards [hev] with t ht
    have hX : X t = ht.choose := dite_eq_left ht
    rw [hX]; exact ht.choose_spec
  -- a sequence `1/(n+1)`
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => Set.mem_Ioi.2 Nat.one_div_pos_of_nat
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hseq.eventually hXP)
  set σ : ℕ → ℝ := fun n => 1 / (((n + n₀ : ℕ) : ℝ) + 1) with hσ
  have hσ0 : Tendsto σ atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.1 hseq).1.comp (tendsto_add_atTop_nat n₀)
  obtain ⟨F, hF, φ, hφ, hlim⟩ := hEc.tendsto_subseq (x := fun n => X (σ n)) (fun n => hXE _)
  have hP : ∀ n, X (σ (φ n)) ∈ E ∧ affEval (X (σ (φ n))) p = 0 ∧
      affEval (X (σ (φ n))) (graphParam p A f (σ (φ n) • v)) = 0 ∧
      graphParam p A f (σ (φ n) • v) ∈ M :=
    fun n => hn₀ _ (Nat.le_add_left _ _)
  have hFp : affEval F p = 0 := by
    have h1 : Tendsto (fun n => affEval (X (σ (φ n))) p) atTop (𝓝 (affEval F p)) :=
      ((evalAt p).continuous.tendsto F).comp hlim
    have h2 : (fun n => affEval (X (σ (φ n))) p) = fun _ => 0 := funext fun n => (hP n).2.1
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  refine ⟨F, hF, hFp, σ ∘ φ, fun n => X (σ (φ n)), fun n => Nat.one_div_pos_of_nat,
    hσ0.comp hφ.tendsto_atTop, hlim, hP⟩

/-- `t⁻² f(tv) → ½ D²f(0)(v, v)` as `t → 0⁺` for a `C²` local graph. -/
theorem taylor_ray {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {M : Set X} {p : X}
    {m b : ℕ} {f : U m → U b} (hf : GraphAt 2 M p m b f) (v : U m) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • f (t • v)) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) • secondDeriv f v v)) := by
  have hT := graphTaylor le_rfl hf
  have hsv : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      tendsto_id.smul tendsto_const_nhds
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have h1 := hT.comp_tendsto hsv
  have h2 : (fun t : ℝ => ‖t • v‖ ^ 2) =O[𝓝[>] 0] fun t : ℝ => t ^ 2 := by
    refine IsBigO.of_bound (‖v‖ ^ 2) (Eventually.of_forall fun t => le_of_eq ?_)
    rw [norm_pow, norm_norm, norm_smul, norm_pow, mul_pow]; ring
  have h3 : (fun t : ℝ => f (t • v) - (1 / 2 : ℝ) • secondDeriv f (t • v) (t • v)) =o[𝓝[>] 0]
      fun t : ℝ => t ^ 2 := (h1.trans_isBigO h2)
  have h4 := (isBigO_refl (fun t : ℝ => (t ^ 2)⁻¹) (𝓝[>] 0)).smul_isLittleO h3
  have h5 : (fun t : ℝ => (t ^ 2)⁻¹ • (f (t • v) - (1 / 2 : ℝ) • secondDeriv f (t • v) (t • v)))
      =o[𝓝[>] 0] fun _ : ℝ => (1 : ℝ) := by
    refine h4.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ≠ 0 := ne_of_gt ht
    rw [smul_eq_mul]; field_simp
  have h6 := (isLittleO_one_iff ℝ).1 h5
  have h7 : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (f (t • v) - (1 / 2 : ℝ) •
      secondDeriv f (t • v) (t • v)) + (1 / 2 : ℝ) • secondDeriv f v v) (𝓝[>] 0)
      (𝓝 (0 + (1 / 2 : ℝ) • secondDeriv f v v)) := h6.add tendsto_const_nhds
  rw [zero_add] at h7
  refine h7.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  simp only [map_smul, smul_apply, smul_sub, smul_smul]
  have : (t ^ 2)⁻¹ * ((1 / 2 : ℝ) * (t * t)) = 1 / 2 := by field_simp
  rw [this]; abel

/-- **The limit has a degenerate direction.** -/
theorem coalesce_hess {m b : ℕ} {K : Set (U N)} {c : U N} {p : U N}
    {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)}
    (hg : IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W) {v : U m} {F : ℝ × U N} {τ : ℕ → ℝ}
    {x : ℕ → ℝ × U N} (hτ : ∀ n, 0 < τ n) (hτ0 : Tendsto τ atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 F))
    (hP : ∀ n, x n ∈ supportFamily K c ∧ affEval (x n) p = 0 ∧
      affEval (x n) (graphParam p A f (τ n • v)) = 0 ∧
      graphParam p A f (τ n • v) ∈ K.extremePoints ℝ) :
    normalDual A F (secondDeriv f v v) = 0 := by
  have hz : ∀ n, normalDual A (x n) (((τ n) ^ 2)⁻¹ • f (τ n • v)) = 0 := by
    intro n
    have hnn : ∀ y ∈ K.extremePoints ℝ, 0 ≤ affEval (x n) y :=
      fun y hy => (isSupport_of_mem (hP n).1).1 y (extremePoints_subset hy)
    have hcr := (crit_of_support hnn (hP n).2.1).2 m b A Ω f W (IsGraphAt.mono hg (by norm_num))
    have h := (hP n).2.2.1
    rw [affEval_graphParam A f (hP n).2.1, hcr, zero_add] at h
    rw [map_smul, h, smul_zero]
  have hτ' : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ0, Eventually.of_forall hτ⟩
  have hr : Tendsto (fun n => ((τ n) ^ 2)⁻¹ • f (τ n • v)) atTop
      (𝓝 ((1 / 2 : ℝ) • secondDeriv f v v)) := (taylor_ray ⟨A, Ω, W, hg⟩ v).comp hτ'
  have hcont : Continuous fun z : (ℝ × U N) × U b => normalDual A z.1 z.2 := by
    have he : (fun z : (ℝ × U N) × U b => normalDual A z.1 z.2) =
        fun z => linEval z.1 (A.symm (0, z.2)) := funext fun z => normalDual_apply A z.1 z.2
    rw [he]
    exact continuous_linEval₂.comp (continuous_fst.prodMk
      (A.symm.continuous.comp (continuous_const.prodMk continuous_snd)))
  have hlim := (hcont.tendsto _).comp (hx.prodMk_nhds hr)
  have hlim0 := hlim.congr (f₂ := fun _ => (0 : ℝ)) (fun n => hz n)
  have h1 := tendsto_nhds_unique hlim0 tendsto_const_nhds
  simp only at h1
  have h2 : normalDual A F ((1 / 2 : ℝ) • secondDeriv f v v) =
      (1 / 2 : ℝ) * normalDual A F (secondDeriv f v v) := LinearMap.map_smul _ _ _
  rw [h2] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · norm_num at h
  · exact h

/-- **Tangent vectors at the limit annihilate the direction of approach.** -/
theorem coalesce_tangent {m b e b' : ℕ} {K : Set (U N)} {c : U N} {p : U N}
    {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)}
    (hg : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W) (hp : p ∈ K) {v : U m} {F : ℝ × U N}
    {τ : ℕ → ℝ} {x : ℕ → ℝ × U N} (hτ : ∀ n, 0 < τ n) (hτ0 : Tendsto τ atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 F))
    (hP : ∀ n, x n ∈ supportFamily K c ∧ affEval (x n) p = 0 ∧
      affEval (x n) (graphParam p A f (τ n • v)) = 0 ∧
      graphParam p A f (τ n • v) ∈ K.extremePoints ℝ)
    {AE : (ℝ × U N) ≃L[ℝ] U e × U b'} {ΩE : Set (U e)} {γ : U e → U b'}
    {WE : Set (ℝ × U N)} (hgE : IsGraphAt 1 (supportFamily K c) F AE ΩE γ WE) (u : U e) :
    linEval (AE.symm (u, 0)) (A.symm (v, 0)) = 0 := by
  set E := supportFamily K c
  set P := graphParam F AE γ with hPdef
  -- smoothness of the chart map of `E`
  have hPc : ContDiffOn ℝ 1 P ΩE := by
    have : ContDiffOn ℝ 1 (fun s : U e => AE.symm (s, γ s)) ΩE :=
      AE.symm.contDiff.comp_contDiffOn (contDiffOn_id.prodMk hgE.2.2.1)
    exact contDiffOn_const.add this
  have hDc : ContinuousOn (fun s => fderiv ℝ P s) ΩE :=
    hPc.continuousOn_fderiv_of_isOpen hgE.1 le_rfl
  have hD0 : fderiv ℝ P 0 = (AE.symm : U e × U b' →L[ℝ] ℝ × U N).comp
      (ContinuousLinearMap.inl ℝ (U e) (U b')) := (hasFDerivAt_graphParam le_rfl hgE).fderiv
  -- the chart coordinates of `x n`
  have hW : ∀ᶠ n in atTop, x n ∈ WE := hx.eventually (hgE.2.2.2.2.2.1.mem_nhds hgE.2.2.2.2.2.2.1)
  set s : ℕ → U e := fun n => graphCoord F AE (x n) with hs
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have h := ((continuous_graphCoord F AE).tendsto F).comp hx
    rwa [show graphCoord F AE F = 0 by simp [graphCoord]] at h
  -- Fermat at `s n` for evaluation at a point of `K`
  have hferm : ∀ n, x n ∈ WE → ∀ y ∈ K, affEval (x n) y = 0 →
      affEval (fderiv ℝ P (s n) u) y = 0 := by
    intro n hWn y hy hy0
    obtain ⟨hsn, hpar⟩ := IsGraphAt.coord_mem hgE (hP n).1 hWn
    have hdiff : HasFDerivAt P (fderiv ℝ P (s n)) (s n) :=
      ((hPc.contDiffAt (hgE.1.mem_nhds hsn)).differentiableAt (by norm_num)).hasFDerivAt
    have hD := (evalAt y).hasFDerivAt.comp (s n) hdiff
    have hloc : IsLocalMin (fun s' => evalAt y (P s')) (s n) := by
      filter_upwards [hgE.1.mem_nhds hsn] with s' hs'
      have h1 : evalAt y (P (s n)) = 0 := by
        rw [evalAt_apply]; simp only [P, s]; rw [hpar]; exact hy0
      rw [h1, evalAt_apply]
      exact (isSupport_of_mem (IsGraphAt.param_mem hgE hs').1).1 y hy
    have := congrArg (fun T : U e →L[ℝ] ℝ => T u) (IsLocalMin.hasFDerivAt_eq_zero hloc hD)
    simpa using this
  -- the difference quotient of `p_t`
  have hq : ∀ᶠ n in atTop,
      linEval (fderiv ℝ P (s n) u) ((τ n)⁻¹ • (graphParam p A f (τ n • v) - p)) = 0 := by
    filter_upwards [hW] with n hWn
    have h1 := hferm n hWn p hp (hP n).2.1
    have h2 := hferm n hWn _ (extremePoints_subset (hP n).2.2.2) (hP n).2.2.1
    rw [linEval_smul, ← affEval_sub, h2, h1, sub_zero, mul_zero]
  have hlimD : Tendsto (fun n => fderiv ℝ P (s n) u) atTop (𝓝 (AE.symm (u, 0))) := by
    have h1 := ((hDc.continuousAt (hgE.1.mem_nhds hgE.2.1)).tendsto).comp hs0
    have h2 : Tendsto (fun n => fderiv ℝ P (s n) u) atTop (𝓝 (fderiv ℝ P 0 u)) :=
      ((ContinuousLinearMap.apply ℝ (ℝ × U N) u).continuous.tendsto _).comp h1
    convert h2 using 2
    simp [hD0]
  have hτ' : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ0, Eventually.of_forall hτ⟩
  have hd : HasFDerivAt f (0 : U m →L[ℝ] U b) 0 := by
    have hda := (hg.2.2.1.contDiffAt (hg.1.mem_nhds hg.2.1)).differentiableAt (by norm_num)
    rw [← hg.2.2.2.2.1]; exact hda.hasFDerivAt
  have hf0 := (tendsto_inv_smul_of_fderiv_zero hd hg.2.2.2.1
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => v) (𝓝[>] 0) (𝓝 v))).comp hτ'
  have hlimq : Tendsto (fun n => (τ n)⁻¹ • (graphParam p A f (τ n • v) - p)) atTop
      (𝓝 (A.symm (v, 0))) := by
    have h1 : Tendsto (fun n => A.symm (v, (τ n)⁻¹ • f (τ n • v))) atTop (𝓝 (A.symm (v, 0))) :=
      (A.symm.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hf0)
    refine h1.congr fun n => ?_
    have ht0 : τ n ≠ 0 := ne_of_gt (hτ n)
    simp only [graphParam, add_sub_cancel_left]
    rw [← map_smul]
    congr 1
    ext <;> simp [smul_smul, inv_mul_cancel₀ ht0]
  have hlim := (continuous_linEval₂.tendsto _).comp (hlimD.prodMk_nhds hlimq)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hq.mono fun n hn => hn.symm))

end ProjectiveFaces.Variation
