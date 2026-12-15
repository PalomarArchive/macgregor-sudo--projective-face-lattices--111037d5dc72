module

public import ProjectiveFaces.SupportData.Domain
public import ProjectiveFaces.Graph.Calculus
public import ProjectiveFaces.Graph.Chart
public import ProjectiveFaces.Jet.Pencil

/-!
# Positive definite Hessians persist to nearby points

Ingredients for the openness of the set of exposed points.

* `posHess_of_chart`: for a functional critical at `q`, a positive definite Hessian in one `C²`
  local graph at `q` gives a positive definite Hessian in every `C²` local graph at `q` (the
  Hessians in two charts are congruent).
* `secondDeriv_recentre`: the second derivative at `0` of the recentred graph function
  `s ↦ f(a + s) - f(a) - Df(a) s` is `D²f(a)`.
* `posDef_eventually`: a family of symmetric matrices with entries continuous at `x₀` that is
  positive definite at `x₀` stays positive definite near `x₀`.
* `ofCLM L x₀`: the coefficients of the affine function `x ↦ L(x - x₀)`.
-/

@[expose] public section

namespace ProjectiveFaces.SupportData

open Set Filter ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.Graph
  ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

/-! ### Affine functions from continuous linear forms -/

theorem clm_eq_sum (L : U N →L[ℝ] ℝ) (x : U N) : L x = ∑ i, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The coefficients of the affine function `x ↦ L(x - x₀)`. -/
noncomputable def ofCLM (L : U N →L[ℝ] ℝ) (x₀ : U N) : ℝ × U N :=
  (-L x₀, fun i => L (Pi.single i 1))

theorem linEval_ofCLM (L : U N →L[ℝ] ℝ) (x₀ v : U N) : linEval (ofCLM L x₀) v = L v := by
  rw [clm_eq_sum L v]; rfl

theorem linEval_smul_left (t : ℝ) (e : ℝ × U N) (v : U N) :
    linEval (t • e) v = t * linEval e v := by
  simp only [linEval, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem affEval_ofCLM (L : U N →L[ℝ] ℝ) (x₀ x : U N) : affEval (ofCLM L x₀) x = L (x - x₀) := by
  rw [affEval_eq, linEval_ofCLM, map_sub]; simp [ofCLM]; ring

/-! ### Chart independence of a positive definite Hessian -/

/-- **A positive definite Hessian in one chart is positive definite in every chart.** -/
theorem posHess_of_chart {M : Set (U N)} {q : U N} {m b : ℕ} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 M q A Ω f W)
    {e : ℝ × U N} (hc : Crit M q e) (hpd : (pencilMat f (normalDual A e)).PosDef) :
    PosHessAt M q e := by
  intro m' b' A' Ω' f' W' hg'
  obtain ⟨rfl, rfl⟩ := graphDimEq ⟨A, Ω, W, hg⟩ ⟨A', Ω', W', hg'⟩
  obtain ⟨P, S, ψ, -, -, -, -, -, hk, hH⟩ := graphChangeIsGraph le_rfl hg hg'
  rw [pencilMat_change hH]
  have hS : normalDual A' e ∘ₗ (S : U b →ₗ[ℝ] U b) = normalDual A e := by
    refine LinearMap.ext fun k => ?_
    obtain ⟨s, hs⟩ := hk k
    have hsplit : A'.symm (s, S k) = A'.symm (s, 0) + A'.symm (0, S k) := by
      rw [← map_add]; simp
    have h0 := hc.2 _ _ A' Ω' f' W' (IsGraphAt.mono hg' (by norm_num)) s
    simp only [LinearMap.comp_apply, normalDual_apply, hs, hsplit, linEval_add, h0, zero_add]
    rfl
  rw [hS]
  refine hpd.conjTranspose_mul_mul_same fun v w hvw => ?_
  simp only [chartMat_mulVec] at hvw
  exact P.symm.injective hvw

/-! ### The recentred graph function -/

theorem secondDeriv_recentre {m b : ℕ} {Ω : Set (U m)} {f : U m → U b} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) {a : U m} (ha : a ∈ Ω) :
    secondDeriv (fun s => f (a + s) - f a - fderiv ℝ f a s) = fderiv ℝ (fderiv ℝ f) a := by
  have hnear : ∀ᶠ s in 𝓝 (0 : U m), a + s ∈ Ω :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using hΩ.mem_nhds ha)
  have hev : fderiv ℝ (fun s => f (a + s) - f a - fderiv ℝ f a s) =ᶠ[𝓝 0]
      fun s => fderiv ℝ f (a + s) - fderiv ℝ f a := by
    filter_upwards [hnear] with s hs
    have hd : DifferentiableAt ℝ f (a + s) :=
      (hf.contDiffAt (hΩ.mem_nhds hs)).differentiableAt (by norm_num)
    have h1 : HasFDerivAt (fun s => f (a + s)) (fderiv ℝ f (a + s)) s := by
      have := hd.hasFDerivAt.comp s ((hasFDerivAt_id s).const_add a)
      simpa using this
    exact ((h1.sub_const (f a)).sub (fderiv ℝ f a).hasFDerivAt).fderiv
  have hB := hasFDerivAt_fderiv_of_contDiffAt (hf.contDiffAt (hΩ.mem_nhds ha))
  have h2 : HasFDerivAt (fun s => fderiv ℝ f (a + s) - fderiv ℝ f a)
      (fderiv ℝ (fderiv ℝ f) a) 0 := by
    have := (by simpa using hB : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) a) (a + 0)).comp
      (0 : U m) ((hasFDerivAt_id (0 : U m)).const_add a)
    simpa using this.sub_const (fderiv ℝ f a)
  rw [secondDeriv, hev.fderiv_eq, h2.fderiv]

/-! ### Openness of positive definiteness -/

/-- A family of symmetric matrices with entries continuous at `x₀`, positive definite at `x₀`, is
positive definite near `x₀`. -/
theorem posDef_eventually {X : Type*} [TopologicalSpace X] {n : ℕ} {x₀ : X}
    {Q : X → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i j, ContinuousAt (fun x => Q x i j) x₀)
    (hsym : ∀ᶠ x in 𝓝 x₀, (Q x).IsHermitian) (hpd : (Q x₀).PosDef) :
    ∀ᶠ x in 𝓝 x₀, (Q x).PosDef := by
  set S := Metric.sphere (0 : U n) 1
  have hS : IsCompact S := isCompact_sphere _ _
  set F : X → U n → ℝ := fun x v => star v ⬝ᵥ (Q x).mulVec v
  have hF : F = fun (x : X) (v : U n) => ∑ i, v i * ∑ j, Q x i j * v j := by
    funext x v; simp [F, dotProduct, Matrix.mulVec]
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ S, 0 < F x v := by
    refine hS.eventually_forall_of_forall_eventually fun v hv => ?_
    have hv0 : v ≠ 0 := by
      intro h; rw [h] at hv; simp [S] at hv
    have hpos : 0 < F x₀ v := (Matrix.posDef_iff_dotProduct_mulVec.1 hpd).2 hv0
    have hcont : ContinuousAt (fun z : X × U n => F z.1 z.2) (x₀, v) := by
      have hin : ∀ i, ContinuousAt (fun z : X × U n => ∑ j, Q z.1 i j * z.2 j) (x₀, v) := by
        intro i
        refine tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ => ?_
        exact (ContinuousAt.comp (g := fun x => Q x i j) (x := (x₀, v)) (hQ i j) continuousAt_fst).mul
          ((continuous_apply j).comp continuous_snd).continuousAt
      have hall : ContinuousAt (fun z : X × U n => ∑ i, z.2 i * ∑ j, Q z.1 i j * z.2 j)
          (x₀, v) :=
        tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
          ((continuous_apply i).comp continuous_snd).continuousAt.mul (hin i)
      rw [hF]; exact hall
    exact hcont.eventually (lt_mem_nhds hpos)
  filter_upwards [hev, hsym] with x hx hxs
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hxs, fun v hv => ?_⟩
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : ‖v‖⁻¹ • v ∈ S := by
    simp [S, norm_smul, hn.ne']
  have h := hx _ hmem
  simp only [F, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, star_trivial] at h
  rw [star_trivial]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (by positivity)) (by positivity)

end ProjectiveFaces.SupportData
