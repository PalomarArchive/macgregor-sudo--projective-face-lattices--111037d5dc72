module

public import ProjectiveFaces.Variation.Count

/-!
# Functionals critical at a moving point of a local graph

Let `M` be, near `p`, the `C²` graph `s ↦ p_s = p + A⁻¹(s, f s)`. For `a` in the domain of the
graph and a functional `β` on the normal coordinates, `bend p A f a β` is the affine function
`x ↦ β(n - Df(a) τ)`, where `(τ, n) = A (x - p_a)`. It vanishes at `p_a`, its linear part kills the
tangent space `A⁻¹(u, Df(a) u)` at `p_a`, so it is critical along `M` at `p_a` (`crit_bend`), and its
normal part in the chart `A` is `β` (`normalDual_bend`).

`bend_expand` is the first-order expansion used in the proof of Lemma 6.6: along `a = t v`, the
critical functionals with normal part `ν_g + t ν_φ` equal `g + t φ + o(t)` when `g` is critical at
`p` and the tangential part of `φ` is `-A_g(v, ·)`.
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter Asymptotics ProjectiveFacesTargets ProjectiveFaces.SupportBase
  ProjectiveFaces.SupportData ProjectiveFaces.Graph ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

/-- Convergence of affine functions (as coefficient vectors) can be tested pointwise. -/
theorem tendsto_of_affEval {α : Type*} {l : Filter α} {w : α → ℝ × U N} {w0 : ℝ × U N}
    (h : ∀ x, Tendsto (fun a => affEval (w a) x) l (𝓝 (affEval w0 x))) :
    Tendsto w l (𝓝 w0) := by
  have h1 : ∀ e : ℝ × U N, affEval e 0 = e.1 := by intro e; simp [affEval]
  have h2 : ∀ (e : ℝ × U N) i, affEval e (Pi.single i 1) - affEval e 0 = e.2 i := by
    intro e i; simp [affEval, Pi.single_apply]
  refine (Prod.tendsto_iff _ _).2 ⟨?_, tendsto_pi_nhds.2 fun i => ?_⟩
  · have := h 0; simp only [h1] at this; exact this
  · have := (h (Pi.single i 1)).sub (h 0); simp only [h2] at this; exact this

theorem shear_apply {m b : ℕ} (L : U m →L[ℝ] U b) (z : U m × U b) :
    shearEquiv L z = (z.1, z.2 - L z.1) := rfl

/-- The functional `x ↦ β(n - Df(a) τ)` with `(τ, n) = A (x - p_a)`. -/
noncomputable def bend {m b : ℕ} (p : U N) (A : U N ≃L[ℝ] U m × U b) (f : U m → U b) (a : U m)
    (β : Module.Dual ℝ (U b)) : ℝ × U N :=
  ofCLM ((LinearMap.toContinuousLinearMap β).comp
    ((ContinuousLinearMap.snd ℝ (U m) (U b)).comp
      ((A.trans (shearEquiv (fderiv ℝ f a)) : U N ≃L[ℝ] U m × U b) : U N →L[ℝ] U m × U b)))
    (graphParam p A f a)

section
variable {m b : ℕ} {p : U N} {A : U N ≃L[ℝ] U m × U b} {f : U m → U b}

theorem linEval_bend (a : U m) (β : Module.Dual ℝ (U b)) (y : U N) :
    linEval (bend p A f a β) y = β ((A y).2 - fderiv ℝ f a (A y).1) := by
  simp [bend, linEval_ofCLM, shear_apply]

theorem affEval_bend (a : U m) (β : Module.Dual ℝ (U b)) (x : U N) :
    affEval (bend p A f a β) x = β ((A (x - graphParam p A f a)).2 -
      fderiv ℝ f a (A (x - graphParam p A f a)).1) := by
  simp [bend, affEval_ofCLM, shear_apply]

theorem normalDual_bend (a : U m) (β : Module.Dual ℝ (U b)) :
    normalDual A (bend p A f a β) = β :=
  LinearMap.ext fun k => by simp [normalDual_apply, linEval_bend]

/-- `bend` is critical along `M` at `p_a`. -/
theorem crit_bend {M : Set (U N)} {Ω : Set (U m)} {W : Set (U N)}
    (hg : IsGraphAt 2 M p A Ω f W) {a : U m} (ha : a ∈ Ω) (β : Module.Dual ℝ (U b)) :
    Crit M (graphParam p A f a) (bend p A f a β) :=
  crit_of_chart (IsGraphAt.mono (recentre (by norm_num) hg ha) (by norm_num))
    (by simp [affEval_bend]) (fun u => by
      rw [recentre_symm_apply, linEval_bend]; simp)

theorem split_vec (A : U N ≃L[ℝ] U m × U b) (y : U N) :
    y = A.symm ((A y).1, 0) + A.symm (0, (A y).2) := by
  rw [← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

/-- A functional critical at `p` (in the chart) is determined by its normal part. -/
theorem affEval_of_crit {g : ℝ × U N} (hgp : affEval g p = 0)
    (hgT : ∀ u, linEval g (A.symm (u, 0)) = 0) (x : U N) :
    affEval g x = normalDual A g (A (x - p)).2 := by
  have hs := split_vec A (x - p)
  have := affEval_sub g x p
  rw [hgp, sub_zero, hs, linEval_add, hgT, zero_add] at this
  rw [this, normalDual_apply]

theorem bend_zero {Ω : Set (U m)} {M : Set (U N)} {W : Set (U N)}
    (hg : IsGraphAt 2 M p A Ω f W) {g : ℝ × U N} (hgp : affEval g p = 0)
    (hgT : ∀ u, linEval g (A.symm (u, 0)) = 0) : bend p A f 0 (normalDual A g) = g := by
  refine affEval_ext fun x => ?_
  rw [affEval_bend, affEval_of_crit hgp hgT x, graphParam_zero p A hg.2.2.2.1, hg.2.2.2.2.1]
  simp

/-- Derivative data of a `C²` graph function at `0`. -/
theorem hasFDerivAt_fderiv_zero {Ω : Set (U m)} {M : Set (U N)} {W : Set (U N)}
    (hg : IsGraphAt 2 M p A Ω f W) : HasFDerivAt (fderiv ℝ f) (secondDeriv f) 0 := by
  have hcd : ContDiffAt ℝ 2 f 0 := hg.2.2.1.contDiffAt (hg.1.mem_nhds hg.2.1)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hcd.fderiv_right (by norm_num)
  exact (h1.differentiableAt (by norm_num)).hasFDerivAt

theorem hasFDerivAt_zero {Ω : Set (U m)} {M : Set (U N)} {W : Set (U N)}
    (hg : IsGraphAt 2 M p A Ω f W) : HasFDerivAt f (0 : U m →L[ℝ] U b) 0 := by
  have hcd : ContDiffAt ℝ 2 f 0 := hg.2.2.1.contDiffAt (hg.1.mem_nhds hg.2.1)
  rw [← hg.2.2.2.2.1]
  exact (hcd.differentiableAt (by norm_num)).hasFDerivAt

/-- `t⁻¹ Df(t v) → D²f(0)(v, ·)` as `t → 0⁺`. -/
theorem tendsto_slope_fderiv {Ω : Set (U m)} {M : Set (U N)} {W : Set (U N)}
    (hg : IsGraphAt 2 M p A Ω f W) (v : U m) :
    Tendsto (fun t : ℝ => t⁻¹ • fderiv ℝ f (t • v)) (𝓝[>] 0) (𝓝 (secondDeriv f v)) := by
  have h1 : HasFDerivAt (fderiv ℝ f) (secondDeriv f) ((0 : ℝ) • v) := by
    rw [zero_smul]; exact hasFDerivAt_fderiv_zero hg
  have h2 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h3 := (h1.comp_hasDerivAt (0 : ℝ) h2).tendsto_slope_zero_right
  simpa [Function.comp_def, hg.2.2.2.2.1] using h3

theorem tendsto_fderiv_ray {Ω : Set (U m)} {M : Set (U N)} {W : Set (U N)}
    (hg : IsGraphAt 2 M p A Ω f W) (v : U m) :
    Tendsto (fun t : ℝ => fderiv ℝ f (t • v)) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_smul_zero (tendsto_slope_fderiv hg v)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]

theorem tendsto_slope_f {Ω : Set (U m)} {M : Set (U N)} {W : Set (U N)}
    (hg : IsGraphAt 2 M p A Ω f W) (v : U m) :
    Tendsto (fun t : ℝ => t⁻¹ • f (t • v)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_inv_smul_of_fderiv_zero (hasFDerivAt_zero hg) hg.2.2.2.1 tendsto_const_nhds

theorem tendsto_f_ray {Ω : Set (U m)} {M : Set (U N)} {W : Set (U N)}
    (hg : IsGraphAt 2 M p A Ω f W) (v : U m) :
    Tendsto (fun t : ℝ => f (t • v)) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_smul_zero (tendsto_slope_f hg v)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]

theorem tendsto_graphParam_ray {Ω : Set (U m)} {M : Set (U N)} {W : Set (U N)}
    (hg : IsGraphAt 2 M p A Ω f W) (v : U m) :
    Tendsto (fun t : ℝ => graphParam p A f (t • v)) (𝓝[>] 0) (𝓝 p) := by
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_smul_zero (w := fun _ : ℝ => v) tendsto_const_nhds
  have h := (A.symm.continuous.tendsto _).comp (ht.prodMk_nhds (tendsto_f_ray hg v))
  have := (tendsto_const_nhds (x := p)).add h
  simpa [graphParam, Function.comp_def, Prod.mk_zero_zero] using this

theorem A_sub_ray (A : U N ≃L[ℝ] U m × U b) (f : U m → U b) (x p : U N) (a : U m) :
    A (x - graphParam p A f a) = ((A (x - p)).1 - a, (A (x - p)).2 - f a) := by
  have : x - graphParam p A f a = (x - p) - (graphParam p A f a - p) := by abel
  rw [this, map_sub, A_graphParam]; rfl

/-- Along `a = t v`, `bend` with a fixed normal part converges. -/
theorem tendsto_bend {Ω : Set (U m)} {M : Set (U N)} {W : Set (U N)}
    (hg : IsGraphAt 2 M p A Ω f W) (v : U m) (β : Module.Dual ℝ (U b)) :
    Tendsto (fun t : ℝ => bend p A f (t • v) β) (𝓝[>] 0) (𝓝 (bend p A f 0 β)) := by
  refine tendsto_of_affEval fun x => ?_
  have hβ : Continuous β := LinearMap.continuous_of_finiteDimensional β
  have hD := tendsto_fderiv_ray hg v
  have hap : ∀ y : U m, Continuous fun L : U m →L[ℝ] U b => L y := fun y =>
    (ContinuousLinearMap.apply ℝ (U b) y).continuous
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h0 : affEval (bend p A f 0 β) x = β (A (x - p)).2 := by
    rw [affEval_bend, graphParam_zero p A hg.2.2.2.1, hg.2.2.2.2.1]; simp
  have hw : Tendsto (fun t : ℝ => ((A (x - p)).2 - f (t • v)) -
      (fderiv ℝ f (t • v) (A (x - p)).1 - t • fderiv ℝ f (t • v) v)) (𝓝[>] 0)
      (𝓝 (A (x - p)).2) := by
    have := ((tendsto_const_nhds (x := (A (x - p)).2)).sub (tendsto_f_ray hg v)).sub
      ((((hap (A (x - p)).1).tendsto _).comp hD).sub (ht.smul (((hap v).tendsto _).comp hD)))
    simpa [Function.comp_def] using this
  rw [h0]
  refine ((hβ.tendsto _).comp hw).congr fun t => ?_
  rw [Function.comp_apply, affEval_bend, A_sub_ray]
  simp only [map_sub, map_smul]

/-- **First-order expansion.** If `g` is critical at `p` and `φ(p) = 0` with tangential part
`-A_g(v, ·)`, then the functional critical at `p_{tv}` with normal part `ν_g + t ν_φ` is
`g + t φ + o(t)`. -/
theorem bend_expand {Ω : Set (U m)} {M : Set (U N)} {W : Set (U N)}
    (hg : IsGraphAt 2 M p A Ω f W) {g φ : ℝ × U N} (hgp : affEval g p = 0)
    (hgT : ∀ u, linEval g (A.symm (u, 0)) = 0) (hφp : affEval φ p = 0) {v : U m}
    (hφT : ∀ u, linEval φ (A.symm (u, 0)) = -normalDual A g (secondDeriv f v u)) :
    Tendsto (fun t : ℝ => t⁻¹ • (bend p A f (t • v) (normalDual A g + t • normalDual A φ) -
      g - t • φ)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_affEval fun x => ?_
  set νg := normalDual A g
  set νφ := normalDual A φ
  set s := (A (x - p)).1
  set k := (A (x - p)).2
  have hgx : affEval g x = νg k := affEval_of_crit hgp hgT x
  have hφx : affEval φ x = -νg (secondDeriv f v s) + νφ k := by
    have hs : x - p = A.symm (s, 0) + A.symm (0, k) := split_vec A (x - p)
    have := affEval_sub φ x p
    rw [hφp, sub_zero, hs, linEval_add, hφT, ← normalDual_apply] at this
    exact this
  have hA : ∀ t : ℝ, A (x - graphParam p A f (t • v)) = (s - t • v, k - f (t • v)) := by
    intro t
    have : x - graphParam p A f (t • v) = (x - p) - (graphParam p A f (t • v) - p) := by abel
    rw [this, map_sub, A_graphParam]; rfl
  set w1 : ℝ → U b := fun t => -(t⁻¹ • f (t • v)) - (t⁻¹ • fderiv ℝ f (t • v)) s +
    fderiv ℝ f (t • v) v + secondDeriv f v s
  set w2 : ℝ → U b := fun t => -f (t • v) - fderiv ℝ f (t • v) s +
    t • fderiv ℝ f (t • v) v
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), νg (w1 t) + νφ (w2 t) =
      affEval (t⁻¹ • (bend p A f (t • v) (νg + t • νφ) - g - t • φ)) x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    rw [affEval_smul_left, affEval_sub_left, affEval_sub_left, affEval_smul_left, affEval_bend,
      hA, hgx, hφx]
    simp only [w1, w2, map_sub, map_add, map_neg, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hβg : Continuous νg := LinearMap.continuous_of_finiteDimensional νg
  have hβφ : Continuous νφ := LinearMap.continuous_of_finiteDimensional νφ
  have hS := tendsto_slope_fderiv hg v
  have hD := tendsto_fderiv_ray hg v
  have hap : ∀ y : U m, Continuous fun L : U m →L[ℝ] U b => L y := fun y =>
    (ContinuousLinearMap.apply ℝ (U b) y).continuous
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto w1 (𝓝[>] 0) (𝓝 0) := by
    have := ((((tendsto_slope_f hg v).neg).sub (((hap s).tendsto _).comp hS)).add
      (((hap v).tendsto _).comp hD)).add (tendsto_const_nhds (x := secondDeriv f v s))
    simpa [w1, Function.comp_def] using this
  have h2 : Tendsto w2 (𝓝[>] 0) (𝓝 0) := by
    have := (((tendsto_f_ray hg v).neg).sub (((hap s).tendsto _).comp hD)).add
      (ht.smul (((hap v).tendsto _).comp hD))
    simpa [w2, Function.comp_def] using this
  have := ((hβg.tendsto _).comp h1).add ((hβφ.tendsto _).comp h2)
  simp only [Function.comp_def, map_zero, add_zero] at this
  have h0 : affEval (0 : ℝ × U N) x = 0 := by simp [affEval]
  rw [h0]
  exact this.congr' heq

end

end ProjectiveFaces.Variation
