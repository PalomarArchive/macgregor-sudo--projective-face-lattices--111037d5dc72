module

public import ProjectiveFaces.Variation.KernelForm

/-!
# The kernel dimension at an exposed point (proof of Lemma 6.6, condition (i))

At an exposed point `p` with a `C²` local graph, for every `G ∈ E` vanishing at `p` with a second
zero `q`, the tangent space of `E` at `G` is
`{φ : φ(c) = φ(p) = φ(q) = 0, φ(A⁻¹(u, 0)) = 0 for u ∈ ker A_G}` (`variation` gives one
inclusion, `tangent_kernel` the other). Counting dimensions, `dim ker A_G + dim E + 2 = N`
(`kernel_count`). Every nonzero singular positive semidefinite member of the pencil is, after
normalization, the Hessian of such a `G` (interior points of `D_p` have definite Hessians), so
condition (i) of Proposition 6.3 holds with `k = N - dim E - 2` (`condI_of_exposed`).
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter Matrix ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.SupportData
  ProjectiveFaces.Graph ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

/-- `x ↦ linEval z x` as a linear map. -/
noncomputable def linFn (z : ℝ × U N) : U N →ₗ[ℝ] ℝ where
  toFun := linEval z
  map_add' := linEval_add z
  map_smul' t v := by rw [linEval_smul]; rfl

/-- The restriction `z ↦ (u ↦ linEval z (A⁻¹(u, 0)))` to a subspace `S` of `ℝ^m`. -/
noncomputable def tangentRestr {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (S : Submodule ℝ (U m)) :
    (ℝ × U N) →ₗ[ℝ] Module.Dual ℝ S where
  toFun z := linFn z ∘ₗ ((A.symm : U m × U b →L[ℝ] U N) : U m × U b →ₗ[ℝ] U N) ∘ₗ
    LinearMap.inl ℝ (U m) (U b) ∘ₗ S.subtype
  map_add' z z' := by
    ext u; simp [linFn, linEval, add_mul, Finset.sum_add_distrib]
  map_smul' t z := by
    ext u; simp [linFn, linEval, Finset.mul_sum, mul_assoc]

theorem tangentRestr_apply {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (S : Submodule ℝ (U m))
    (z : ℝ × U N) (u : S) : tangentRestr A S z u = linEval z (A.symm ((u : U m), 0)) := rfl

/-- A pair of linear maps is jointly surjective if the second is surjective and the first is
surjective on the kernel of the second. -/
theorem surj_pair {V W₁ W₂ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W₁]
    [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂] (Ψ₁ : V →ₗ[ℝ] W₁) (Ψ₂ : V →ₗ[ℝ] W₂)
    (h2 : Function.Surjective Ψ₂) (h1 : ∀ a, ∃ x, Ψ₂ x = 0 ∧ Ψ₁ x = a) :
    Function.Surjective (Ψ₁.prod Ψ₂) := by
  rintro ⟨a, l⟩
  obtain ⟨φ₀, hφ₀⟩ := h2 l
  obtain ⟨x, hx2, hx1⟩ := h1 (a - Ψ₁ φ₀)
  refine ⟨φ₀ + x, Prod.ext ?_ ?_⟩
  · simp [hx1]
  · simp [hx2, hφ₀]

/-- A functional vanishing on the kernel of the Hessian matrix is `u ↦ ν(D²f(0)(w, u))`. -/
theorem exists_of_ker {m b : ℕ} (f : U m → U b) (ν : Module.Dual ℝ (U b))
    (lam : Module.Dual ℝ (U m))
    (hlam : ∀ u, (pencilMat f ν).mulVec u = 0 → lam u = 0) :
    ∃ w : U m, ∀ u, lam u = ν (secondDeriv f w u) := by
  have hmem : lam ∈ (LinearMap.ker (pencilMat f ν).mulVecLin).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    exact hlam u (by simpa using hu)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  refine ⟨fun i => ψ (Pi.single i 1), fun u => ?_⟩
  rw [← hψ, LinearMap.dualMap_apply, Matrix.mulVecLin_apply, dual_eq_dot, dot_pencilMat₂]

section Count

variable {m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) {b : ℕ} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)}
    {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W)

include hne hKc hcv hfull hc hM hm ha hEc hE hp hg in
/-- **The kernel count.** For `G ∈ E` vanishing at `p`,
`dim ker A_G + dim E + 2 = N`. -/
theorem kernel_count {G : ℝ × U N} (hGE : G ∈ supportFamily K c) (hGp : affEval G p = 0) :
    Module.finrank ℝ (LinearMap.ker (pencilMat f (normalDual A G)).mulVecLin) + e + 2 = N := by
  classical
  obtain ⟨q, hqM, hqp, hGq⟩ := exists_other_zero hGE p
  obtain ⟨b', γ, AE, ΩE, WE, hgE⟩ := hE G hGE
  obtain ⟨hpM, h, hh, hz, -⟩ := id hp
  have hpK := extremePoints_subset hpM
  have hhp : affEval h p = 0 := by
    have : p ∈ zeros K h := by rw [hz]; rfl
    exact this.2
  have hhq := exposing_pos hh hz hqM hqp
  have hg1 : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W := IsGraphAt.mono hg (by norm_num)
  have hGnn := (isSupport_of_mem hGE).1
  have hGc : affEval G c = 1 := (isSupport_of_mem hGE).2.1
  have hGT : ∀ u, linEval G (A.symm (u, 0)) = 0 :=
    (crit_of_support (fun x hx => hGnn x (extremePoints_subset hx)) hGp).2 m b A Ω f W hg1
  have hhT : ∀ u, linEval h (A.symm (u, 0)) = 0 :=
    (crit_of_support (fun x hx => hh.1 x (extremePoints_subset hx)) hhp).2 m b A Ω f W hg1
  set Kr := LinearMap.ker (pencilMat f (normalDual A G)).mulVecLin with hKr
  have hKrmem : ∀ u : Kr, (pencilMat f (normalDual A G)).mulVec u = 0 := fun u =>
    LinearMap.mem_ker.1 u.2
  set L : Fin 3 → (ℝ × U N) →ₗ[ℝ] ℝ :=
    ![(evalAt c : (ℝ × U N) →ₗ[ℝ] ℝ), (evalAt p : (ℝ × U N) →ₗ[ℝ] ℝ),
      (evalAt q : (ℝ × U N) →ₗ[ℝ] ℝ)] with hL
  set Ψ := (LinearMap.pi L).prod (tangentRestr A Kr) with hΨ
  -- the tangent space is the kernel of `Ψ`
  have hTS : graphTangent AE = LinearMap.ker Ψ := by
    apply le_antisymm
    · rintro w hw
      obtain ⟨s, rfl⟩ := (mem_graphTangent AE w).1 hw
      rw [LinearMap.mem_ker, hΨ, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero]
      refine ⟨funext fun i => ?_, LinearMap.ext fun u => ?_⟩
      · fin_cases i
        · exact tangent_zero_of_min hgE (evalAt c) (fun y hy => by
            simp [hGc, hy.2.1]) s
        · exact tangent_zero_of_min hgE (evalAt p) (fun y hy => by
            simpa [hGp] using hy.1 p hpK) s
        · exact tangent_zero_of_min hgE (evalAt q) (fun y hy => by
            simpa [hGq] using hy.1 q (extremePoints_subset hqM)) s
      · rw [tangentRestr_apply, LinearMap.zero_apply]
        exact tangent_kernel hne hKc hcv hfull hc hM hm ha hEc hE hp hg hGE hGp hqM hqp hGq
          (hKrmem u) hgE s
    · intro φ hφ
      rw [LinearMap.mem_ker, hΨ, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero] at hφ
      obtain ⟨h3, hK⟩ := hφ
      have hφc : affEval φ c = 0 := by simpa [hL] using congrFun h3 0
      have hφp : affEval φ p = 0 := by simpa [hL] using congrFun h3 1
      have hφq : affEval φ q = 0 := by simpa [hL] using congrFun h3 2
      obtain ⟨w, hw⟩ := exists_of_ker f (normalDual A G)
        (linFn φ ∘ₗ ((A.symm : U m × U b →L[ℝ] U N) : U m × U b →ₗ[ℝ] U N) ∘ₗ
          LinearMap.inl ℝ (U m) (U b))
        (fun u hu => by
          have := LinearMap.congr_fun hK ⟨u, by simpa [hKr] using hu⟩
          simpa [tangentRestr_apply, linFn] using this)
      have hφT : ∀ u, linEval φ (A.symm (u, 0)) =
          -normalDual A G (secondDeriv f (-w) u) := by
        intro u
        have := hw u
        simp only [LinearMap.comp_apply, LinearMap.inl_apply, ContinuousLinearMap.coe_coe,
          linFn, LinearMap.coe_mk, AddHom.coe_mk] at this
        refine this.trans ?_
        rw [map_neg, neg_apply, map_neg, neg_neg]
      obtain ⟨ε, hev, hlim⟩ := variation hne hKc hcv hfull hc hM hEc hE hp hg hGE hGp hqM hqp
        hGq hφc hφp hφq hφT
      have hlim' : Tendsto (fun t => t⁻¹ • (ε t - G)) (𝓝[>] 0) (𝓝 φ) := by
        have := hlim.add_const φ
        rw [zero_add] at this
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ne_of_gt (show (0 : ℝ) < t from ht)
        rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ ht0, one_smul, sub_add_cancel]
      have h3' := tangent_of_curve hgE (hev.mono fun t ht => ht.1) hlim'
      refine (mem_graphTangent AE φ).2 ⟨(AE φ).1, ?_⟩
      rw [← h3']; simp
  -- `Ψ` is surjective
  have hsurj : Function.Surjective Ψ := by
    refine surj_pair _ _ ?_ ?_
    · intro l
      obtain ⟨l', hl'⟩ := LinearMap.exists_extend l
      refine ⟨ofCLM ((LinearMap.toContinuousLinearMap l').comp
        ((ContinuousLinearMap.fst ℝ (U m) (U b)).comp (A : U N →L[ℝ] U m × U b))) 0,
        LinearMap.ext fun u => ?_⟩
      rw [tangentRestr_apply, linEval_ofCLM, ← hl']
      simp
    · intro a
      have hker : ∀ z : ℝ × U N, (∀ u, linEval z (A.symm (u, 0)) = 0) →
          tangentRestr A Kr z = 0 := fun z hz => LinearMap.ext fun u => by
        rw [tangentRestr_apply, hz]; rfl
      set V := LinearMap.ker (tangentRestr A Kr) with hV
      have h1 : oneFun N ∈ V := hker _ fun u => by simp [oneFun, linEval]
      have h2 : G ∈ V := hker _ hGT
      have h3 : h ∈ V := hker _ hhT
      obtain ⟨x, hx⟩ := surj_three (fun i => (L i).comp V.subtype) ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
        (by simp [hL]) (by simp [hL]) (by simp [hL])
        (by simp [hL, hGc]) (by simp [hL, hGp]) (by simp [hL, hGq])
        (by simp [hL, hh.2.1]) (by simp [hL, hhp])
        (by simp [hL]; exact ne_of_gt hhq) a
      refine ⟨x, x.2, ?_⟩
      rw [← hx]; rfl
  -- count dimensions
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, ← hTS, finrank_graphTangent, finrank_coeff,
    Module.finrank_prod, Module.finrank_fin_fun, Subspace.dual_finrank_eq] at hrk
  linarith

include hne hKc hcv hfull hc hM hm ha hEc hE hp hg in
/-- **Condition (i) at an exposed point.** Every nonzero singular positive semidefinite member of
the Hessian pencil has kernel dimension `N - dim E - 2`. -/
theorem condI_of_exposed : CondI f (N - e - 2) := by
  classical
  rintro Q ⟨ν, rfl⟩ ⟨hQ0, hQpsd, v, hv0, hv⟩
  obtain ⟨hpM, h, hh, hz, hPH⟩ := id hp
  have hpK := extremePoints_subset hpM
  have hhp : affEval h p = 0 := by
    have : p ∈ zeros K h := by rw [hz]; rfl
    exact this.2
  have hg1 : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W := IsGraphAt.mono hg (by norm_num)
  set β := normalFun A p ν with hβ
  have hβcrit : Crit (K.extremePoints ℝ) p β := crit_normalFun hg1 ν
  have hβnn := nonneg_of_psd hne hKc hcv hfull hc hM hm ha hEc hE hp hg hβcrit
    (by rw [hβ, normalDual_normalFun]; exact hQpsd)
  have hβ0 : β ≠ 0 := by
    intro h0
    apply hQ0
    rw [← normalDual_normalFun A p ν, ← hβ, h0]
    ext i j; simp [pencilMat, normalDual_apply, linEval]
  have hβp : affEval β p = 0 := by rw [hβ, affEval_normalFun]; simp
  obtain ⟨hβc, hsupp, hzeq⟩ := renormalize hfull hβ0 hβnn ⟨p, hpK, hβp⟩ hc
  set G := renormAt c β with hG
  have hGeq : G = (affEval β c)⁻¹ • β := rfl
  have hGp : affEval G p = 0 := (hzeq p).2 hβp
  have hGcrit : Crit (K.extremePoints ℝ) p G := by rw [hGeq]; exact crit_smul hβcrit _
  have hGc : affEval G c = 1 := hsupp.2.1
  have hQG : pencilMat f (normalDual A G) = (affEval β c)⁻¹ • pencilMat f ν := by
    rw [hGeq, normalDual_smul', pencilMat_smul, hβ, normalDual_normalFun]
  -- `G` is on the boundary of `D_p`, since its Hessian is singular
  have hGE : G ∈ supportFamily K c := by
    rw [boundaryContacts hKc hcv hfull hc (embedded_one_of_two hM) hEc.isClosed hpM hh hz
      ⟨hsupp, hGp⟩]
    rintro ⟨V, hV, hVprop⟩
    have hhcrit : Crit (K.extremePoints ℝ) p h :=
      crit_of_support (fun x hx => hh.1 x (extremePoints_subset hx)) hhp
    set e' : ℝ → ℝ × U N := fun t => (1 + t) • G + (-t) • h with he'
    have hcont : Tendsto e' (𝓝[>] 0) (𝓝 G) := by
      have : Continuous e' := by simp only [he']; fun_prop
      have h0 := this.tendsto 0
      simp only [he', add_zero, one_smul, neg_zero, zero_smul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨t, htV, htpos⟩ := ((hcont.eventually hV).and self_mem_nhdsWithin).exists
    have htpos' : (0 : ℝ) < t := htpos
    have hmem := hVprop _ htV (crit_add (crit_smul hGcrit _) (crit_smul hhcrit _))
      (by simp only [he', affEval_add_left, affEval_smul_left, hGc, hh.2.1]; ring)
    have hpsd := psd_of_nonneg hg
      (fun x hx => hmem.1.1 x (extremePoints_subset hx)) hmem.2
    have hq := (psd_iff_quad hg _).1 hpsd v
    have hGv : normalDual A G (secondDeriv f v v) = 0 := by
      rw [← dot_pencilMat₂, hQG, smul_mulVec, hv, smul_zero, dotProduct_zero]
    have hhv : 0 < normalDual A h (secondDeriv f v v) :=
      (posDef_iff_quad hg _).1 (hPH m b A Ω f W hg) v hv0
    simp only [he', normalDual_add, normalDual_smul, hGv, mul_zero, zero_add] at hq
    nlinarith
  -- so its kernel has the stated dimension
  have hcount := kernel_count hne hKc hcv hfull hc hM hm ha hEc hE hp hg hGE hGp
  have hker : LinearMap.ker (pencilMat f (normalDual A G)).mulVecLin =
      LinearMap.ker (pencilMat f ν).mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hQG, smul_mulVec, smul_eq_zero,
      inv_eq_zero, ne_of_gt hβc, false_or]
  rw [hker] at hcount
  omega

end Count

end ProjectiveFaces.Variation
