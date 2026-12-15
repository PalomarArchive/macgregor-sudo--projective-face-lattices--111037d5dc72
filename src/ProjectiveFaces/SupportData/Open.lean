module

public import ProjectiveFaces.SupportData.Persist
public import ProjectiveFaces.Topology.OpenMaps
public import Mathlib.Algebra.Order.Star.Real

/-!
# Openness of single-zero supports and the boundary of the cone of supports at a point

Let `K ⊆ ℝ^N` be a compact convex body with full affine hull, `c` interior, `M` its extreme points
an embedded `C¹` submanifold of dimension `m`, and the family `E` closed.

* `singleZeroOpen`: if `h` is a normalized support whose only zero on `M` is `p`, then every
  `e` close to `h` that is critical along `M` at a point `q ∈ M` close to `p` and takes the value one
  at `c` is again a normalized support whose only zero is `q`. The paper's argument: the supports
  form a topological `(N-1)`-sphere (the boundary of the polar body of `K - c`), those with a single
  zero an open subset since `E` is closed, and the pairs `(q, e)` with `e` critical at `q` and
  `e(c) = 1` form an `(N-1)`-manifold; the map sending a single-zero support to its zero and itself
  is continuous and injective, hence open by invariance of domain.
* `boundaryContacts`: at a point `p` admitting a support with the single zero `p`, a support `e`
  vanishing at `p` lies in `E` (has a second zero) exactly when it is not an interior point of
  `D_p` relative to the affine space of functions critical at `p` with value one at `c`.
* `exposureOpen`, `exposureOpenDense`: for `M` of class `C²`, the set `U = exposedSet K c` is
  relatively open in `M`, and dense when `M` is compact.

Reference: invariance of domain, L. E. J. Brouwer, *Beweis der Invarianz des n-dimensionalen
Gebiets*, Math. Ann. 71 (1912) 305–313.
-/

@[expose] public section

namespace ProjectiveFaces.SupportData

open Set Filter ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.Graph
open scoped _root_.Topology

variable {N : ℕ}

/-- **Openness of single-zero supports** (equal-dimensional openness). -/
theorem singleZeroOpen {m : ℕ} {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤) {c : U N} (hc : c ∈ interior K)
    (hM : Embedded 1 (K.extremePoints ℝ) m) (hE : IsClosed (supportFamily K c))
    {p : U N} {h : ℝ × U N} (hh : IsSupport K c h) (hz : zeros K h = {p}) :
    ∃ V ∈ 𝓝 p, ∃ V' ∈ 𝓝 h, ∀ q ∈ K.extremePoints ℝ ∩ V, ∀ e ∈ V',
      Crit (K.extremePoints ℝ) q e → affEval e c = 1 → IsSupport K c e ∧ zeros K e = {q} := by
  classical
  set M := K.extremePoints ℝ with hMdef
  have hpz : p ∈ zeros K h := by rw [hz]; rfl
  have hpM : p ∈ M := hpz.1
  have hKne : K.Nonempty := ⟨p, extremePoints_subset hpM⟩
  obtain ⟨b, f, A, Ω, W, hg⟩ := hM p hpM
  have hW : IsOpen W := hg.2.2.2.2.2.1
  have hpW : p ∈ W := hg.2.2.2.2.2.2.1
  -- the support `h` as `g_ℓ`
  obtain ⟨hsig, hgh⟩ := gfun_of_support hh
  set ℓh : U N := -h.2
  have hhE : h ∉ supportFamily K c := by
    rw [fullFamily]; rintro ⟨-, hnt⟩
    rw [hz] at hnt; exact not_nontrivial_singleton hnt
  have hℓhD : ℓh ∈ Dom K c := by
    refine ⟨by rw [hsig]; exact one_pos, ?_⟩
    rw [nsup, hsig, inv_one, one_smul, hgh]; exact hhE
  have hzh : zpt K c ℓh = p := by
    have hs := zpt_spec hKc hKne c ℓh
    rw [hgh] at hs
    exact zero_eq_of_zeros hKc hcv hh.1 hz hs.1 hs.2
  -- the domain
  set O := Dom K c ∩ zpt K c ⁻¹' W with hOdef
  have hzc : ContinuousOn (zpt K c) (Dom K c) := continuousOn_zpt hKc hcv hKne c
  have hOopen : IsOpen O := hzc.isOpen_inter_preimage (isOpen_Dom hKc hE) hW
  have hℓhO : ℓh ∈ O := ⟨hℓhD, by simp only [mem_preimage, hzh]; exact hpW⟩
  have hOD : ∀ ℓ ∈ O, zpt K c ℓ ∈ M ∧ zeros K (gfun K c ℓ) = {zpt K c ℓ} ∧
      ∀ y ∈ K, affEval (gfun K c ℓ) y = 0 → y = zpt K c ℓ := fun ℓ hℓ =>
    zpt_unique hKc hcv hKne hℓ.1
  have hcritO : ∀ ℓ ∈ O, Crit M (zpt K c ℓ) (gfun K c ℓ) := fun ℓ hℓ =>
    crit_of_support (fun x hx => gfun_nonneg hKc c ℓ (extremePoints_subset hx))
      (zpt_spec hKc hKne c ℓ).2
  -- the map to chart coordinates
  set Ψ : U N → U m × U b := fun ℓ => (graphCoord p A (zpt K c ℓ), betaV A (gfun K c ℓ))
  have hΨc : ContinuousOn Ψ O :=
    ((continuous_graphCoord p A).comp_continuousOn (hzc.mono inter_subset_left)).prodMk
      ((continuous_betaV A).comp (continuous_gfun hKc c)).continuousOn
  have hcoord : ∀ {x y : U N}, x ∈ M → x ∈ W → y ∈ M → y ∈ W →
      graphCoord p A x = graphCoord p A y → x = y := by
    intro x y hx hxW hy hyW hxy
    rw [← (IsGraphAt.coord_mem hg hx hxW).2, ← (IsGraphAt.coord_mem hg hy hyW).2, hxy]
  have hΨi : InjOn Ψ O := by
    intro ℓ₁ h₁ ℓ₂ h₂ h12
    have hzz : zpt K c ℓ₁ = zpt K c ℓ₂ :=
      hcoord (hOD ℓ₁ h₁).1 h₁.2 (hOD ℓ₂ h₂).1 h₂.2
        (show graphCoord p A (zpt K c ℓ₁) = graphCoord p A (zpt K c ℓ₂) by
          have := congrArg Prod.fst h12; exact this)
    have hc2 := hcritO ℓ₂ h₂
    rw [← hzz] at hc2
    have hgg := crit_unique hg (hOD ℓ₁ h₁).1 h₁.2 (hcritO ℓ₁ h₁) hc2 (congrArg Prod.snd h12)
    have := congrArg Prod.snd hgg
    simpa [gfun] using this
  obtain ⟨hopen, -⟩ := ProjectiveFaces.Topology.openInEqualDim A.toLinearEquiv.finrank_eq
    hOopen hΨc hΨi
  -- pull back along the continuous coordinates of pairs
  set κ : U N × (ℝ × U N) → U m × U b := fun z => (graphCoord p A z.1, betaV A z.2)
  have hκ : Continuous κ :=
    ((continuous_graphCoord p A).comp continuous_fst).prodMk
      ((continuous_betaV A).comp continuous_snd)
  have hκph : κ (p, h) ∈ Ψ '' O := ⟨ℓh, hℓhO, by simp only [Ψ, κ, hzh, hgh]⟩
  have hnhds : κ ⁻¹' (Ψ '' O) ∈ 𝓝 (p, h) :=
    hκ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hκph)
  obtain ⟨V₁, hV₁, V', hV', hprod⟩ := mem_nhds_prod_iff.1 hnhds
  refine ⟨V₁ ∩ W, inter_mem hV₁ (hW.mem_nhds hpW), V', hV', ?_⟩
  rintro q ⟨hqM, hqV₁, hqW⟩ e he hcrit hc1
  obtain ⟨ℓ, hℓO, hΨκ⟩ := hprod (mk_mem_prod hqV₁ he)
  obtain ⟨hzM, -, huniq⟩ := hOD ℓ hℓO
  have hzq : zpt K c ℓ = q := hcoord hzM hℓO.2 hqM hqW
    (show graphCoord p A (zpt K c ℓ) = graphCoord p A q by
      have := congrArg Prod.fst hΨκ; exact this)
  have hcg := hcritO ℓ hℓO
  rw [hzq] at hcg
  have heg : e = gfun K c ℓ := crit_unique hg hqM hqW hcrit hcg (congrArg Prod.snd hΨκ).symm
  subst heg
  refine ⟨⟨fun x hx => gfun_nonneg hKc c ℓ hx, hc1, q, extremePoints_subset hqM, hcrit.1⟩, ?_⟩
  ext y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rw [mem_singleton_iff, ← hzq]; exact huniq y (extremePoints_subset hy.1) hy.2
  · rw [mem_singleton_iff] at hy; subst hy; exact ⟨hqM, hcrit.1⟩

/-- **Boundary of the cone of supports at a point.** -/
theorem boundaryContacts {m : ℕ} {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤) {c : U N} (hc : c ∈ interior K)
    (hM : Embedded 1 (K.extremePoints ℝ) m) (hE : IsClosed (supportFamily K c))
    {p : U N} (hp : p ∈ K.extremePoints ℝ) {h : ℝ × U N} (hh : IsSupport K c h)
    (hz : zeros K h = {p}) {e : ℝ × U N} (he : e ∈ supportAt K c p) :
    e ∈ supportFamily K c ↔ ¬ ∃ V ∈ 𝓝 e, ∀ e' ∈ V, Crit (K.extremePoints ℝ) p e' →
      affEval e' c = 1 → e' ∈ supportAt K c p := by
  constructor
  · intro hE' ⟨V, hV, hVsub⟩
    rw [fullFamily] at hE'
    obtain ⟨q, hq, hqp⟩ : ∃ q ∈ zeros K e, q ≠ p := by
      obtain ⟨a, ha, b, hb, hab⟩ := hE'.2
      by_cases hap : a = p
      · exact ⟨b, hb, fun hbp => hab (hap.trans hbp.symm)⟩
      · exact ⟨a, ha, hap⟩
    have hcont : Continuous fun t : ℝ => e + t • (e - h) := by fun_prop
    have hmem : (fun t : ℝ => e + t • (e - h)) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hmem
    have ht : (r / 2 : ℝ) ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    set t := r / 2
    have hMK : ∀ x ∈ K.extremePoints ℝ, x ∈ K := fun x hx => extremePoints_subset hx
    have hce : Crit (K.extremePoints ℝ) p e :=
      crit_of_support (fun x hx => he.1.1 x (hMK x hx)) he.2
    have hch : Crit (K.extremePoints ℝ) p h :=
      crit_of_support (fun x hx => hh.1 x (hMK x hx))
        (by have : p ∈ zeros K h := hz ▸ rfl; exact this.2)
    have hcrit : Crit (K.extremePoints ℝ) p (e + t • (e - h)) := by
      refine crit_add hce (crit_smul ?_ t)
      have := crit_add hce (crit_smul hch (-1))
      simpa [sub_eq_add_neg] using this
    have hval : affEval (e + t • (e - h)) c = 1 := by
      rw [affEval_add_left, affEval_smul_left, affEval_sub_left, he.1.2.1, hh.2.1]; ring
    have hsup := hVsub _ (hball ht) hcrit hval
    have hq0 : affEval e q = 0 := hq.2
    have hhq : 0 < affEval h q := by
      rcases (hh.1 q (hMK q hq.1)).lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        have : q ∈ zeros K h := ⟨hq.1, h1.symm⟩
        rw [hz] at this; exact hqp this
    have := hsup.1.1 q (hMK q hq.1)
    rw [affEval_add_left, affEval_smul_left, affEval_sub_left, hq0] at this
    have htpos : 0 < t := by positivity
    nlinarith
  · intro hnot
    by_contra hnE
    apply hnot
    have hzE : zeros K e = {p} := by
      have hpz : p ∈ zeros K e := ⟨hp, he.2⟩
      rw [fullFamily] at hnE
      simp only [mem_ofPred_eq, not_and] at hnE
      have hns := hnE he.1
      ext y
      refine ⟨fun hy => ?_, fun hy => (mem_singleton_iff.1 hy) ▸ hpz⟩
      by_contra hyp
      exact hns ⟨y, hy, p, hpz, hyp⟩
    obtain ⟨V, hV, V', hV', hopen⟩ :=
      singleZeroOpen hKc hcv hfull hc hM hE he.1 hzE
    refine ⟨V', hV', fun e' he' hcrit hval => ?_⟩
    exact ⟨(hopen p ⟨hp, mem_of_mem_nhds hV⟩ e' he' hcrit hval).1, hcrit.1⟩

/-- **Openness of exposed points.** The set `U` is relatively open in the extreme points. -/
theorem exposureOpen {m : ℕ} {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤) {c : U N} (hc : c ∈ interior K)
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hE : IsClosed (supportFamily K c)) :
    ∃ O : Set (U N), IsOpen O ∧ O ∩ K.extremePoints ℝ = exposedSet K c := by
  classical
  set M := K.extremePoints ℝ with hMdef
  have hM1 : Embedded 1 M m := fun x hx => by
    obtain ⟨b, f, hf⟩ := hM x hx
    exact ⟨b, f, GraphAt.mono hf (by norm_num)⟩
  have hloc : ∀ p ∈ exposedSet K c, ∃ T ∈ 𝓝 p, T ∩ M ⊆ exposedSet K c := by
    rintro p ⟨hpM, h, hh, hz, hPH⟩
    obtain ⟨b, f, A, Ω, W, hg⟩ := hM p hpM
    obtain ⟨V, hV, V', hV', hSZ⟩ := singleZeroOpen hKc hcv hfull hc hM1 hE hh hz
    obtain ⟨hΩ, h0Ω, hfC, hf0, hDf0, hW, hpW, -⟩ := id hg
    have hp0 : affEval h p = 0 := (show p ∈ zeros K h by rw [hz]; rfl).2
    have hcrit_h : ∀ u, linEval h (A.symm (u, 0)) = 0 := fun u =>
      (crit_of_support (fun x hx => hh.1 x (extremePoints_subset hx)) hp0).2 m b A Ω f W
        (IsGraphAt.mono hg (by norm_num)) u
    set ν := normalDual A h with hνdef
    set νc : U b →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ν with hνc
    set q : U m → U N := graphParam p A f with hqdef
    set La : U m → U N →L[ℝ] ℝ := fun a =>
      νc.comp ((ContinuousLinearMap.snd ℝ (U m) (U b) -
        (fderiv ℝ f a).comp (ContinuousLinearMap.fst ℝ (U m) (U b))).comp
          (A : U N →L[ℝ] U m × U b)) with hLadef
    have hLa : ∀ a x, La a x = ν ((A x).2 - fderiv ℝ f a (A x).1) := fun a x => by
      simp [La, νc]
    set raw : U m → ℝ × U N := fun a => ofCLM (La a) (q a) with hrawdef
    set r : U m → ℝ := fun a => affEval (raw a) c with hrdef
    set ea : U m → ℝ × U N := fun a => (r a)⁻¹ • raw a with headef
    -- the value at `a = 0`
    have hq0 : q 0 = p := graphParam_zero p A hf0
    have hdec : ∀ v, linEval h v = ν ((A v).2) := by
      intro v
      have hv : v = A.symm ((A v).1, 0) + A.symm (0, (A v).2) := by rw [← map_add]; simp
      conv_lhs => rw [hv]
      rw [linEval_add, hcrit_h, zero_add]; simp [ν]
    have hraw0 : raw 0 = h := by
      refine affEval_ext fun x => ?_
      have h1 : affEval h x = linEval h (x - p) := by
        have := affEval_sub h x p; rw [hp0] at this; linarith
      simp only [raw, affEval_ofCLM, hq0, hLa, hDf0, zero_apply, sub_zero]
      rw [h1, hdec]
    have hr0 : r 0 = 1 := by simp only [r, hraw0, hh.2.1]
    have hea0 : ea 0 = h := by simp only [ea, hr0, hraw0, inv_one, one_smul]
    -- continuity at `a = 0`
    have hDfc : ContinuousAt (fderiv ℝ f) 0 :=
      (hfC.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).continuousAt (hΩ.mem_nhds h0Ω)
    have hqc : ContinuousAt q 0 := (IsGraphAt.continuousOn_param hg).continuousAt (hΩ.mem_nhds h0Ω)
    have hLc : ContinuousAt La 0 := by
      have : Continuous fun L : U m →L[ℝ] U b => νc.comp ((ContinuousLinearMap.snd ℝ (U m) (U b) -
          L.comp (ContinuousLinearMap.fst ℝ (U m) (U b))).comp (A : U N →L[ℝ] U m × U b)) := by
        fun_prop
      exact this.continuousAt.comp hDfc
    have hrawc : ContinuousAt raw 0 :=
      (hLc.clm_apply hqc).neg.prodMk (continuousAt_pi.2 fun i => hLc.clm_apply continuousAt_const)
    have hrc : ContinuousAt r 0 := by
      have h1 : ContinuousAt (fun a => ((raw a, c) : (ℝ × U N) × U N)) 0 :=
        hrawc.prodMk continuousAt_const
      have h2 : ContinuousAt (fun z : (ℝ × U N) × U N => affEval z.1 z.2)
          ((raw 0, c) : (ℝ × U N) × U N) := continuous_affEval.continuousAt
      exact ContinuousAt.comp (f := fun a => ((raw a, c) : (ℝ × U N) × U N)) (x := 0) h2 h1
    have heac : ContinuousAt ea 0 := (hrc.inv₀ (by rw [hr0]; norm_num)).smul hrawc
    -- the Hessians `ν ∘ D²f(a)`
    set Q : U m → Matrix (Fin m) (Fin m) ℝ :=
      fun a i j => ν (fderiv ℝ (fderiv ℝ f) a (Pi.single i 1) (Pi.single j 1)) with hQdef
    have hD2c : ContinuousAt (fderiv ℝ (fderiv ℝ f)) 0 :=
      ((hfC.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hΩ
        le_rfl).continuousAt (hΩ.mem_nhds h0Ω)
    have hQc : ∀ i j, ContinuousAt (fun a => Q a i j) 0 := fun i j =>
      νc.continuous.continuousAt.comp
        ((hD2c.clm_apply continuousAt_const).clm_apply continuousAt_const)
    have hQsym : ∀ᶠ a in 𝓝 (0 : U m), (Q a).IsHermitian := by
      filter_upwards [hΩ.mem_nhds h0Ω] with a ha
      have hs : IsSymmSndFDerivAt ℝ f a :=
        (IsGraphAt.contDiffAt hg ha).isSymmSndFDerivAt (by simp)
      refine Matrix.IsHermitian.ext fun i j => ?_
      simp only [Q, star_trivial]
      rw [hs]
    have hQ0 : (Q 0).PosDef := hPH m b A Ω f W hg
    have hQpd := posDef_eventually hQc hQsym hQ0
    have hΩev : ∀ᶠ a in 𝓝 (0 : U m), a ∈ Ω := hΩ.mem_nhds h0Ω
    have hqev : ∀ᶠ a in 𝓝 (0 : U m), q a ∈ V := hqc.preimage_mem_nhds (by rw [hq0]; exact hV)
    have heev : ∀ᶠ a in 𝓝 (0 : U m), ea a ∈ V' :=
      heac.preimage_mem_nhds (by rw [hea0]; exact hV')
    have hrev : ∀ᶠ a in 𝓝 (0 : U m), 0 < r a :=
      hrc.eventually (lt_mem_nhds (by rw [hr0]; norm_num))
    have hev : ∀ᶠ a in 𝓝 (0 : U m),
        a ∈ Ω ∧ q a ∈ V ∧ ea a ∈ V' ∧ 0 < r a ∧ (Q a).PosDef :=
      hΩev.and (hqev.and (heev.and (hrev.and hQpd)))
    -- every such `a` gives an exposed point
    have hgood : ∀ a, (a ∈ Ω ∧ q a ∈ V ∧ ea a ∈ V' ∧ 0 < r a ∧ (Q a).PosDef) →
        q a ∈ exposedSet K c := by
      rintro a ⟨ha, hqV, heV, hrpos, hQa⟩
      have hqM : q a ∈ M := (IsGraphAt.param_mem hg ha).1
      have hr2 := recentre (by norm_num) hg ha
      have hr1 := IsGraphAt.mono hr2 (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
      have hrawq : affEval (raw a) (q a) = 0 := by simp [raw, affEval_ofCLM]
      have hrawlin : ∀ u, linEval (raw a)
          ((A.trans (shearEquiv (fderiv ℝ f a))).symm (u, 0)) = 0 := by
        intro u; rw [recentre_symm_apply, linEval_ofCLM, hLa]; simp
      have hce : Crit M (q a) (ea a) := crit_smul (crit_of_chart hr1 hrawq hrawlin) _
      have hec : affEval (ea a) c = 1 := by
        simp only [ea, affEval_smul_left]; exact inv_mul_cancel₀ hrpos.ne'
      obtain ⟨hsup, hzq⟩ := hSZ (q a) ⟨hqM, hqV⟩ (ea a) heV hce hec
      refine ⟨hqM, ea a, hsup, hzq, posHess_of_chart hr2 hce ?_⟩
      have hnd : normalDual (A.trans (shearEquiv (fderiv ℝ f a))) (ea a) = (r a)⁻¹ • ν := by
        refine LinearMap.ext fun k => ?_
        rw [normalDual_apply, recentre_symm_apply, LinearMap.smul_apply, smul_eq_mul]
        simp only [ea, linEval_smul_left]
        congr 1
        rw [show raw a = ofCLM (La a) (q a) from rfl, linEval_ofCLM, hLa]
        simp
      have hpm : pencilMat (fun s => f (a + s) - f a - fderiv ℝ f a s) ((r a)⁻¹ • ν) =
          (r a)⁻¹ • Q a := by
        ext i j
        simp only [pencilMat, secondDeriv_recentre hΩ hfC ha, Q, LinearMap.smul_apply,
          smul_eq_mul]
        rfl
      rw [hnd, hpm]; exact hQa.smul (inv_pos.2 hrpos)
    refine ⟨W ∩ graphCoord p A ⁻¹' {a | a ∈ Ω ∧ q a ∈ V ∧ ea a ∈ V' ∧ 0 < r a ∧ (Q a).PosDef},
      inter_mem (hW.mem_nhds hpW) ((continuous_graphCoord p A).continuousAt.preimage_mem_nhds
        (by rw [show graphCoord p A p = 0 by simp [graphCoord]]; exact hev)), ?_⟩
    rintro x ⟨⟨hxW, hxB⟩, hxM⟩
    obtain ⟨-, hx⟩ := IsGraphAt.coord_mem hg hxM hxW
    rw [← hx]; exact hgood _ hxB
  choose! T hT hTsub using hloc
  refine ⟨⋃ p ∈ exposedSet K c, interior (T p), isOpen_biUnion fun p _ => isOpen_interior, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxM⟩
    simp only [mem_iUnion] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    exact hTsub p hp ⟨interior_subset hxp, hxM⟩
  · intro hx
    exact ⟨mem_biUnion hx (mem_interior_iff_mem_nhds.2 (hT x hx)), hx.1⟩

/-- **The exposed points form a dense open subset of the extreme points.** -/
theorem exposureOpenDense {m : ℕ} {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤) (hN : 0 < N) {c : U N} (hc : c ∈ interior K)
    (hMc : IsCompact (K.extremePoints ℝ)) (hM : Embedded 2 (K.extremePoints ℝ) m)
    (hE : IsClosed (supportFamily K c)) :
    (∃ O : Set (U N), IsOpen O ∧ O ∩ K.extremePoints ℝ = exposedSet K c) ∧
      ∀ O : Set (U N), IsOpen O → (O ∩ K.extremePoints ℝ).Nonempty →
        (O ∩ exposedSet K c).Nonempty :=
  ⟨exposureOpen hKc hcv hfull hc hM hE, fun _ hO hne =>
    exposureDense hKc hcv hfull hN hc hMc hO hne⟩

end ProjectiveFaces.SupportData
