module

public import ProjectiveFaces.Connection.Curve
public import ProjectiveFaces.Symbol.System

/-!
# Transport fixes the span of the plane and the sheared normal

Setting as in `Connection.Curve`, and in addition the second fundamental form has model type at
every point of `Ω`: `B(s)(a, b) = h(J(γ a, γ b))` for linear isomorphisms `γ : V ≃ C²` and
`h : Herm₂(C) ≃ W` depending on `s` (`Symbol.IsModelType`), `C` a nontrivial real composition
algebra.

`stableSpan` (paper, Lemma 7.6, second paragraph of the proof): along a geodesic `σ` of the sheared
connection with initial velocity `x = v(0)`, the chord `X(σ(t)) − X(σ(0))` of the graph
`X(s) = (s, f(s))` lies, modulo the initial tangent space, in the line `ℝ B(x, x)`:

`f(σ t) − f(σ 0) − Df(σ 0)(σ t − σ 0) ∈ ℝ · B(σ 0)(x, x)` for every `t ∈ [0, 1]`.

Proof, following the paper. With `n = B(v, v)`, the plane `Σₙ` of Lemma 6.4 is carried along by
parallel transport: transport a basis `zᵢ` of `Σ_{n(0)}`; transport preserves `B`
(`ParallelCurve.bilin_eq_smul`), so `B(zᵢ, zᵢ) ∈ ℝ≥0 n` and `B(v, zᵢ) = cᵢ n` at all times, the
`zᵢ(t)` are independent and span `Σ_{n(t)}`. The tangent lifts `ι zᵢ` and the sheared normal
`ȷ n` then satisfy a linear system: `(ι zᵢ)' = ȷ B(v, zᵢ) = cᵢ ȷ n` and
`(ȷ n)' = ι(Sₙ v)`, where `Sₙ v ∈ Σₙ` by the curvature identity (`gauss_plane`). Instead of the
span itself we follow, for a linear form `ψ` on `W` vanishing on `n(0)`, the scalars
`uᵢ = ψ̃(ι zᵢ)` and `w = ψ̃(ȷ n)`, where `ψ̃(y, m) = ψ(m − Df(σ 0) y)` kills the initial tangent
space; they satisfy a linear differential inequality and vanish at `0`, hence everywhere
(Grönwall). The ambient velocity is `ι v = Σ aᵢ ι zᵢ`, so `ψ̃` of the chord is constant, hence
zero; as `ψ` was arbitrary the projected chord lies in `ℝ n(0)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Connection

open ProjectiveFaces.Parallel ProjectiveFaces.Symbol ProjectiveFaces.SpinBasic Set Module
  Filter Topology
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The linear form `y ↦ ψ(Df(σ t) y − Df(σ 0) y)`: `ψ` applied to the class of the tangent lift
`ι(σ t) y` modulo the tangent space at `σ 0`. -/
def chordForm (f : V → W) (σ : ℝ → V) (ψ : W →L[ℝ] ℝ) (t : ℝ) : V →L[ℝ] ℝ :=
  ψ.comp (fderiv ℝ f (σ t) - fderiv ℝ f (σ 0))

@[simp] theorem chordForm_apply (f : V → W) (σ : ℝ → V) (ψ : W →L[ℝ] ℝ) (t : ℝ) (y : V) :
    chordForm f σ ψ t y = ψ (fderiv ℝ f (σ t) y - fderiv ℝ f (σ 0) y) := by
  simp [chordForm]

namespace ParallelCurve

variable {f : V → W} {Ω : Set V} {G : V → W →L[ℝ] V} {σ v : ℝ → V}
  (H : ParallelCurve f Ω G σ v)

include H

theorem d_chordForm (ψ : W →L[ℝ] ℝ) {y : ℝ → V} {y' : V} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : HasDerivWithinAt y y' (Icc 0 1) t) :
    HasDerivWithinAt (fun t => chordForm f σ ψ t (y t))
      (ψ (fderiv ℝ (fderiv ℝ f) (σ t) (v t) (y t)) + chordForm f σ ψ t y') (Icc 0 1) t := by
  have h1 := ((hasDerivWithinAt_const t (Icc (0 : ℝ) 1) ψ).clm_comp
    ((H.dDf ht).sub_const (fderiv ℝ f (σ 0)))).clm_apply hy
  refine h1.congr_deriv ?_
  simp [chordForm]

theorem contS : ContinuousOn (fun t => shapeOp f G (σ t)
    (fderiv ℝ (fderiv ℝ f) (σ t) (v t) (v t)) (v t)) (Icc 0 1) := by
  have hn : ContinuousOn (fun t => fderiv ℝ (fderiv ℝ f) (σ t) (v t) (v t)) (Icc 0 1) :=
    (H.contB.clm_apply H.contv).clm_apply H.contv
  exact ((H.contDG.clm_apply H.contv).clm_apply hn).sub
    (H.contG.clm_apply ((H.contB.clm_apply H.contv).clm_apply (H.contG.clm_apply hn)))

/-- **Transport fixes the span** (paper, Lemma 7.6, proof): along a geodesic the chord of the
graph, modulo the initial tangent space, stays on the line through `B(x, x)`, `x` the initial
velocity. -/
theorem chord_mem {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
    [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (htype : ∀ s ∈ Ω, IsModelType C (fderiv ℝ (fderiv ℝ f) s)) :
    ∀ t ∈ Icc (0 : ℝ) 1, f (σ t) - f (σ 0) - fderiv ℝ f (σ 0) (σ t - σ 0) ∈
      ℝ ∙ fderiv ℝ (fderiv ℝ f) (σ 0) (v 0) (v 0) := by
  intro t₁ ht₁
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  by_cases hv0 : v 0 = 0
  · -- the constant geodesic
    have hvz : ∀ t ∈ Icc (0 : ℝ) 1, v t = 0 := H.par_unique H.v_par H.par_zero hI0 hv0
    have hσc := JoinODE.eqOn_zero_of_norm_deriv_le (z := fun t => σ t - σ 0)
      (z' := fun _ => (0 : V)) (K := 0)
      (fun t ht => by simpa [hvz t ht] using (H.deriv t ht).sub_const (σ 0))
      (fun t _ => by simp) hI0 (by simp)
    have : σ t₁ = σ 0 := sub_eq_zero.1 (hσc t₁ ht₁)
    rw [this]
    simp
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  set B := fderiv ℝ (fderiv ℝ f) with hBdef
  set n : ℝ → W := fun t => B (σ t) (v t) (v t) with hndef
  -- model coordinates at the start
  obtain ⟨γ₀, h₀, hB₀⟩ := htype (σ 0) (H.mem 0 hI0)
  have hγv0 : γ₀ (v 0) ≠ 0 := fun h => hv0 (γ₀.injective (by rw [h, map_zero]))
  obtain ⟨hd₀, ht₀⟩ := det_J_tr_J hγv0
  have : FiniteDimensional ℝ (C × C) := γ₀.finiteDimensional
  set n₀ := J (γ₀ (v 0)) with hn₀
  set k := finrank ℝ (plane n₀)
  let b := Module.finBasis ℝ (plane n₀)
  set e : Fin k → C × C := fun i => (b i : C × C) with he_def
  have he : ∀ i, e i ∈ plane n₀ := fun i => (b i).2
  have hvPl : γ₀ (v 0) ∈ plane n₀ := (mem_plane_iff hd₀ ht₀ _).2 ⟨1, zero_le_one, by simp [n₀]⟩
  have hBn0 : B (σ 0) (v 0) (v 0) = h₀ n₀ := by rw [hB₀, Jpair_self]
  -- transported basis
  have hex := fun i => H.par_exists (γ₀.symm (e i))
  choose z hz0 hzpar using hex
  have hF1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, B (σ t) (z i t) (z i t) =
      (nsq (e i) / tr n₀) • n t := by
    intro i
    refine H.bilin_eq_smul (hzpar i) (hzpar i) ?_
    rw [hz0, hB₀, LinearEquiv.apply_symm_apply, Jpair_self, J_of_mem_plane hd₀ ht₀ (he i),
      map_smul, hBn0]
  have hF2 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, B (σ t) (v t) (z i t) =
      (ip2 (γ₀ (v 0)) (e i) / tr n₀) • n t := by
    intro i
    refine H.bilin_eq_smul H.v_par (hzpar i) ?_
    rw [hz0, hB₀, LinearEquiv.apply_symm_apply, Jpair_of_mem_plane hd₀ ht₀ hvPl (he i),
      map_smul, hBn0]
  -- the velocity in the transported basis
  obtain ⟨a, ha⟩ : ∃ a : Fin k → ℝ, ∑ i, a i • e i = γ₀ (v 0) := by
    refine ⟨fun i => b.repr ⟨γ₀ (v 0), hvPl⟩ i, ?_⟩
    calc ∑ i, b.repr ⟨γ₀ (v 0), hvPl⟩ i • e i
        = ((∑ i, b.repr ⟨γ₀ (v 0), hvPl⟩ i • b i : plane n₀) : C × C) := by
          rw [Submodule.coe_sum]; simp only [Submodule.coe_smul, he_def]
      _ = γ₀ (v 0) := by rw [b.sum_repr]
  have hvsum : ∀ t ∈ Icc (0 : ℝ) 1, v t = ∑ i, a i • z i t := by
    refine H.par_unique H.v_par (H.par_sum Finset.univ a hzpar) hI0 ?_
    simp only [hz0]
    rw [← γ₀.symm_apply_apply (v 0), ← ha]
    simp [map_sum, map_smul]
  -- independence
  have hli : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ (fun i => z i t) := by
    intro t ht
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero := H.par_unique (H.par_sum Finset.univ c hzpar) H.par_zero ht (by simpa using hc)
    have h0' := hzero 0 hI0
    simp only [hz0] at h0'
    have hsum : ∑ i, c i • b i = 0 := by
      apply Subtype.ext
      apply γ₀.symm.injective
      simpa [Submodule.coe_sum, map_sum, map_smul, he_def] using h0'
    exact Fintype.linearIndependent_iff.1 b.linearIndependent c hsum
  have hvt : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0 := fun t ht hvt0 =>
    hv0 (H.par_unique H.v_par H.par_zero ht hvt0 0 hI0)
  -- the shape operator lies in the span of the transported basis
  set S : ℝ → V := fun t => shapeOp f G (σ t) (n t) (v t) with hSdef
  have hSspan : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ Submodule.span ℝ (Set.range fun i => z i t) := by
    intro t ht
    obtain ⟨γ, h, hB⟩ := htype (σ t) (H.mem t ht)
    have hγv : γ (v t) ≠ 0 := fun h' => hvt t ht (γ.injective (by rw [h', map_zero]))
    obtain ⟨hd, htr⟩ := det_J_tr_J hγv
    have hle : Submodule.span ℝ (Set.range fun i => z i t) ≤
        Submodule.map (γ.symm : (C × C) →ₗ[ℝ] V) (plane (J (γ (v t)))) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨γ (z i t), ?_, γ.symm_apply_apply _⟩
      rw [SetLike.mem_coe, mem_plane_iff hd htr]
      refine ⟨nsq (e i) / tr n₀, div_nonneg (nsq_nonneg _) ht₀.le, ?_⟩
      have h1 := hF1 i t ht
      rw [hB, hndef] at h1
      simp only at h1
      rw [hB, ← map_smul, Jpair_self, Jpair_self] at h1
      exact h.injective h1
    have hrank : finrank ℝ (Submodule.span ℝ (Set.range fun i => z i t)) =
        finrank ℝ (Submodule.map (γ.symm : (C × C) →ₗ[ℝ] V) (plane (J (γ (v t))))) := by
      rw [finrank_span_eq_card (hli t ht), Fintype.card_fin, LinearEquiv.finrank_map_eq,
        finrank_plane hd htr, ← finrank_plane hd₀ ht₀]
    rw [Submodule.eq_of_le_of_finrank_eq hle hrank]
    exact ⟨γ (S t), gauss_plane H.isOpen H.smooth H.smoothG H.par (H.mem t ht) (v t) γ h hB,
      γ.symm_apply_apply _⟩
  choose! d hd using fun t ht => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hSspan t ht)
  -- uniform bounds
  obtain ⟨μ, hμ, hμb⟩ := frame_lower_bound (fun i t ht => (hzpar i t ht).continuousWithinAt) hli
  obtain ⟨Smax, hSmax⟩ := isCompact_Icc.exists_bound_of_continuousOn H.contS
  have hdb : ∀ t ∈ Icc (0 : ℝ) 1, ‖d t‖ ≤ Smax / μ := by
    intro t ht
    rw [le_div_iff₀ hμ]
    have h1 := hμb t ht (d t)
    rw [hd t ht] at h1
    have h2 := hSmax t ht
    linarith
  -- the separating functional
  by_contra hnot
  obtain ⟨ψl, hψX, hψle⟩ := Submodule.exists_le_ker_of_notMem hnot
  set ψ : W →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ψl with hψdef
  have hψ : ∀ w, ψ w = ψl w := fun w => rfl
  have hψn : ψ (n 0) = 0 := hψle (Submodule.mem_span_singleton_self _)
  set c : Fin k → ℝ := fun i => ip2 (γ₀ (v 0)) (e i) / tr n₀
  set u : Fin k → ℝ → ℝ := fun i t => chordForm f σ ψ t (z i t)
  set w : ℝ → ℝ := fun t => ψ (n t) + chordForm f σ ψ t (G (σ t) (n t))
  have hu : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (u i) (c i * w t) (Icc 0 1) t := by
    intro i t ht
    refine (H.d_chordForm ψ ht (hzpar i t ht)).congr_deriv ?_
    rw [ParallelCurve.tanOp_apply, hF2 i t ht]
    simp only [map_smul, smul_eq_mul, w]
    ring
  have hw : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt w (∑ i, d t i * u i t) (Icc 0 1) t := by
    intro t ht
    have hq := (H.dG ht).clm_apply (H.n_par ht)
    have h1 := (ψ.hasFDerivAt.comp_hasDerivWithinAt t (H.n_par ht)).add
      (H.d_chordForm ψ ht hq)
    refine h1.congr_deriv ?_
    have hS : fderiv ℝ G (σ t) (v t) (n t) + G (σ t) (norOp f G σ v t (n t)) = S t := by
      simp [hSdef, shapeOp, norOp_apply, sub_eq_add_neg]
    rw [hS, ← hd t ht]
    simp only [norOp_apply, map_neg, map_sum, map_smul, smul_eq_mul, u]
    ring
  -- Grönwall for the pair `(u, w)`
  set K : ℝ := ‖c‖ + k * (Smax / μ)
  have hY := JoinODE.eqOn_zero_of_norm_deriv_le
    (z := fun t => ((fun i => u i t), w t))
    (z' := fun t => ((fun i => c i * w t), ∑ i, d t i * u i t)) (K := K)
    (fun t ht => (hasDerivWithinAt_pi.2 fun i => hu i t ht).prodMk (hw t ht))
    (fun t ht => by
      have hSm : 0 ≤ Smax / μ := (norm_nonneg _).trans (hdb t ht)
      have hK1 : ‖c‖ ≤ K := le_add_of_nonneg_right (by positivity)
      have hK2 : k * (Smax / μ) ≤ K := le_add_of_nonneg_left (norm_nonneg _)
      set Y : (Fin k → ℝ) × ℝ := ((fun i => u i t), w t)
      have hwY : ‖w t‖ ≤ ‖Y‖ := norm_snd_le Y
      have huY : ‖(fun i => u i t)‖ ≤ ‖Y‖ := norm_fst_le Y
      rw [norm_prod_le_iff]
      constructor
      · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        rw [norm_mul]
        calc ‖c i‖ * ‖w t‖ ≤ ‖c‖ * ‖Y‖ :=
              mul_le_mul (norm_le_pi_norm c i) hwY (norm_nonneg _) (norm_nonneg _)
          _ ≤ K * ‖Y‖ := mul_le_mul_of_nonneg_right hK1 (norm_nonneg _)
      · calc ‖∑ i, d t i * u i t‖ ≤ ∑ i, ‖d t i * u i t‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin k, (Smax / μ) * ‖Y‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_mul]
              exact mul_le_mul ((norm_le_pi_norm (d t) i).trans (hdb t ht))
                ((norm_le_pi_norm (fun i => u i t) i).trans huY) (norm_nonneg _) hSm
          _ = k * (Smax / μ) * ‖Y‖ := by simp [mul_assoc]
          _ ≤ K * ‖Y‖ := mul_le_mul_of_nonneg_right hK2 (norm_nonneg _))
    hI0 (by
      ext i
      · simp [u]
      · simp [w, hψn])
  have hu0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, u i t = 0 := fun t ht i =>
    congrFun (congrArg Prod.fst (hY t ht)) i
  -- the chord
  have hχ := JoinODE.eqOn_zero_of_norm_deriv_le
    (z := fun t => ψ (f (σ t) - f (σ 0) - fderiv ℝ f (σ 0) (σ t - σ 0)))
    (z' := fun t => chordForm f σ ψ t (v t)) (K := 0)
    (fun t ht => by
      have h1 := ψ.hasFDerivAt.comp_hasDerivWithinAt t
        (((H.df ht).sub_const (f (σ 0))).sub
          ((fderiv ℝ f (σ 0)).hasFDerivAt.comp_hasDerivWithinAt t ((H.deriv t ht).sub_const (σ 0))))
      refine h1.congr_deriv ?_
      simp)
    (fun t ht => by
      rw [hvsum t ht, map_sum]
      simp only [map_smul, smul_eq_mul]
      have : ∀ i, chordForm f σ ψ t (z i t) = 0 := fun i => hu0 t ht i
      simp [this])
    hI0 (by simp)
  exact hψX (by rw [← hψ]; exact hχ t₁ ht₁)

end ParallelCurve

/-- **Lemma 7.6, transport step** (paper, proof of Lemma 7.6). Let `f : V → W` be smooth on an open
set `Ω` with Hessian `B(s) = D²f(s)` of model type `C` at every point, and let the smooth
`G : Ω → L(W, V)` satisfy `D³f + Λ_B(G) = 0` (Lemma 7.5, `Parallel.uniqueShear`). Let
`σ : [0, 1] → Ω` be a geodesic of the connection `∇ₓY = ∂ₓY − G B(x, Y)`: `σ' = v` and
`v' = G(σ) B(σ)(v, v)`. Then for every `t ∈ [0, 1]` the chord of the graph from `σ 0` to `σ t`,
modulo the tangent space at `σ 0`, is a multiple of `B(σ 0)(x, x)` with `x = v 0`:
`f(σ t) − f(σ 0) − Df(σ 0)(σ t − σ 0) ∈ ℝ · B(σ 0)(v 0, v 0)`. -/
theorem stableSpan {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
    [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {f : V → W} {Ω : Set V} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (htype : ∀ s ∈ Ω, IsModelType C (fderiv ℝ (fderiv ℝ f) s))
    {G : V → W →L[ℝ] V} (hG : ContDiffOn ℝ ∞ G Ω)
    (hpar : ∀ s ∈ Ω, ∀ x y z : V, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) s x y z +
      shearB (fderiv ℝ (fderiv ℝ f) s) (G s) x y z = 0)
    {σ v : ℝ → V} (hσΩ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt σ (v t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt v (G (σ t) (fderiv ℝ (fderiv ℝ f) (σ t) (v t) (v t))) (Icc 0 1) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, f (σ t) - f (σ 0) - fderiv ℝ f (σ 0) (σ t - σ 0) ∈
      ℝ ∙ fderiv ℝ (fderiv ℝ f) (σ 0) (v 0) (v 0) :=
  ParallelCurve.chord_mem ⟨hΩ, hf, hG, hpar, hσΩ, hσ, hv⟩ htype

end ProjectiveFaces.Connection
