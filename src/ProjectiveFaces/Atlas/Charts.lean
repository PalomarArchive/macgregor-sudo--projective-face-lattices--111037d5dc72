module

public import ProjectiveFaces.AnalyticContinuation
public import ProjectiveFaces.Atlas.GraphParam
public import ProjectiveFaces.Graph

/-!
# The pivot atlas of the trace-one idempotents

For an allowed pair `(n, d)` the trace-one idempotents `Jₙ(D)` form a compact connected embedded
real-analytic (in particular `C^∞`) submanifold of dimension `(n - 1) d` of the matrices, covered
by the `n` pivot charts `{P : Re P_{kk} > 0}`, the `k`-th parametrized by `D^{n-1}` through
`ξξ*/tr(ξξ*)` with `ξ_k = 1`. The inverse of the `k`-th parametrization is the restriction of
`x ↦ (x_{jk}/Re x_{kk})_{j ≠ k}`, smooth on the open set `{Re x_{kk} > 0}`.

Matrices carry the entrywise sup norm (`open scoped Matrix.Norms.Elementwise`).

Reference: the paper's Lemma 2.7(iii) and its proof.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Atlas

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors ProjectiveFaces.AnalyticContinuation Set

open scoped Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false

variable {n d : ℕ}

/-- A linear projection of the coefficients onto `coefSub d`, the identity on `coefSub d`. -/
def coefProj (d : ℕ) : Coef →ₗ[ℝ] coefSub d :=
  Submodule.projectionOnto (coefSub d) _ (Classical.choose_spec (Submodule.exists_isCompl (coefSub d)))

theorem coefProj_self (x : coefSub d) : coefProj d x = x :=
  Submodule.projectionOnto_apply_left _ x

/-- The continuous version of `coefProj`. -/
def coefProjCLM (d : ℕ) : Coef →L[ℝ] coefSub d := LinearMap.toContinuousLinearMap (coefProj d)

theorem coefProjCLM_apply (x : Coef) : coefProjCLM d x = coefProj d x := rfl

/-- The entry `(i, j)` as a continuous linear map. -/
def entryCLM (i j : Fin n) : Mat n →L[ℝ] Coef :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ Coef i j)

theorem entryCLM_apply (i j : Fin n) (x : Mat n) : entryCLM i j x = x i j := rfl

/-- The real part of the entry `(i, j)` as a continuous linear functional. -/
def reEntryCLM (i j : Fin n) : Mat n →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap reL).comp (entryCLM i j)

theorem reEntryCLM_apply (i j : Fin n) (x : Mat n) : reEntryCLM i j x = (x i j).1.re := rfl

/-- The open set `{Re x_{kk} > 0}` of matrices. -/
def pivotOpen (n : ℕ) (k : Fin n) : Set (Mat n) := {x | 0 < (x k k).1.re}

theorem isOpen_pivotOpen (k : Fin n) : IsOpen (pivotOpen n k) :=
  isOpen_lt continuous_const (reEntryCLM k k).continuous

/-- The inverse of the `k`-th pivot parametrization, `x ↦ (x_{jk}/Re x_{kk})_{j ≠ k}`, projected
onto `D`. -/
def pivotInv (k : Fin n) (x : Mat n) : Param n d k :=
  fun j => coefProj d (((x k k).1.re)⁻¹ • x j k)

theorem pivotInv_pivotParam (k : Fin n) (s : Param n d k) : pivotInv k (pivotParam k s) = s := by
  funext j
  simp only [pivotInv]
  rw [re_pivotParam_self, pivotParam_col, smul_smul, inv_inv, mul_inv_cancel₀ (htr_dyad_pos k s).ne', one_smul, pivotVec_ne k s j.2]
  exact coefProj_self (s j)

theorem chart_eq (k : Fin n) : chart n d k = Idem n d ∩ pivotOpen n k := rfl

theorem analyticAt_pivotInv (k : Fin n) {x : Mat n} (hx : x ∈ pivotOpen n k) :
    AnalyticAt ℝ (pivotInv (d := d) k) x := by
  refine analyticAt_pi_iff.2 fun j => ?_
  have hr : AnalyticAt ℝ (fun y : Mat n => ((y k k).1.re)⁻¹) x :=
    ((reEntryCLM k k).analyticAt x).inv (ne_of_gt hx)
  have he : AnalyticAt ℝ (fun y : Mat n => y j k) x := (entryCLM (j : Fin n) k).analyticAt x
  have := (coefProjCLM d).analyticAt _ |>.comp (hr.smul he)
  exact this

theorem contDiffOn_pivotInv (k : Fin n) (j : WithTop ℕ∞) :
    ContDiffOn ℝ j (pivotInv (d := d) k) (pivotOpen n k) :=
  AnalyticOnNhd.contDiffOn (fun _ hx => analyticAt_pivotInv k hx)
    (isOpen_pivotOpen k).uniqueDiffOn

theorem contDiff_pivotParam (k : Fin n) (j : WithTop ℕ∞) : ContDiff ℝ j (pivotParam (d := d) k) := by
  rw [← contDiffOn_univ]
  exact AnalyticOnNhd.contDiffOn (analyticOnNhd_pivotParam k) isOpen_univ.uniqueDiffOn

theorem finrank_param (h : Allowed n d) (k : Fin n) :
    Module.finrank ℝ (Param n d k) = (n - 1) * d := by
  have hfin : Module.finrank ℝ (coefSub d) = d := (subalgebra (dsub_of_allowed h)).1
  have : FiniteDimensional ℝ (coefSub d) := by
    apply Module.finite_of_finrank_pos; have := one_le_of_allowed h; omega
  rw [Module.finrank_pi_fintype]
  simp [hfin]

theorem isEmbedding_pivotParam (k : Fin n) : Topology.IsEmbedding (pivotParam (d := d) k) := by
  let φ' : Param n d k → pivotOpen n k := fun s =>
    ⟨pivotParam k s, by
      show 0 < (pivotParam k s k k).1.re; rw [re_pivotParam_self]; exact inv_pos.2 (htr_dyad_pos k s)⟩
  have hψ : Continuous fun x : pivotOpen n k => pivotInv (d := d) k x :=
    (contDiffOn_pivotInv (d := d) k 0).continuousOn.comp_continuous continuous_subtype_val
      (fun x => x.2)
  have hφ' : Continuous φ' := (continuous_pivotParam k).subtype_mk _
  have h1 : Topology.IsEmbedding φ' :=
    Function.LeftInverse.isEmbedding (f := fun x : pivotOpen n k => pivotInv (d := d) k x)
      (fun s => pivotInv_pivotParam k s) hψ hφ'
  exact Topology.IsEmbedding.subtypeVal.comp h1

/-- **Pivot atlas** (Lemma 2.7(iii)). For an allowed pair `(n, d)` the trace-one idempotents form
a compact connected set, a `C^j` embedded submanifold of dimension `(n - 1) d` for every `j`
(in particular `C^∞`), covered by the `n` charts `{P ∈ Jₙ(D) : Re P_{kk} > 0}`. The `k`-th chart
is the image of `D^{n-1}` under the parametrization `s ↦ ξξ*/tr(ξξ*)`, `ξ_k = 1`,
`ξ_j = s_j`, which is a smooth topological embedding with smooth inverse
`x ↦ (x_{jk}/Re x_{kk})_{j ≠ k}` on the open set `{Re x_{kk} > 0}`. -/
theorem pivotAtlas (h : Allowed n d) :
    IsCompact (Idem n d) ∧ IsConnected (Idem n d) ∧
    (∀ j : WithTop ℕ∞, Embedded j (Idem n d) ((n - 1) * d)) ∧
    Idem n d = ⋃ k, chart n d k ∧
    ∀ k : Fin n, Module.finrank ℝ (Param n d k) = (n - 1) * d ∧
      range (pivotParam (d := d) k) = chart n d k ∧
      Topology.IsEmbedding (pivotParam (d := d) k) ∧
      (∀ j : WithTop ℕ∞, ContDiff ℝ j (pivotParam (d := d) k)) ∧
      (∀ j : WithTop ℕ∞, ContDiffOn ℝ j (pivotInv (d := d) k) {x | 0 < (x k k).1.re}) ∧
      ∀ s : Param n d k, pivotInv k (pivotParam k s) = s := by
  have hd : 1 ≤ d := one_le_of_allowed h
  have hn : 0 < n := pos_of_allowed h
  have hcover : Idem n d = ⋃ k, chart n d k := by
    ext P; simp only [mem_iUnion]
    exact ⟨fun hP => chart_cover P hP, fun ⟨k, hk⟩ => hk.1⟩
  refine ⟨(rankConeClosed h).2.2, ?_, ?_, hcover, fun k => ⟨finrank_param h k,
    range_pivotParam h k, isEmbedding_pivotParam k, contDiff_pivotParam k,
    contDiffOn_pivotInv k, pivotInv_pivotParam k⟩⟩
  · -- connected: the charts are connected and share a point
    have : Idem n d = ⋃ k, range (pivotParam (d := d) k) := by
      rw [hcover]; simp_rw [range_pivotParam h]
    rw [this]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨?_, isPreconnected_iUnion ?_ fun k => (isConnected_range
      (continuous_pivotParam k)).isPreconnected⟩
    · obtain ⟨k⟩ := ‹Nonempty (Fin n)›
      exact ⟨_, mem_iUnion.2 ⟨k, mem_range_self (onesParam hd k)⟩⟩
    · let k₀ : Fin n := ⟨0, hn⟩
      refine ⟨pivotParam k₀ (onesParam hd k₀), mem_iInter.2 fun k => ⟨onesParam hd k, ?_⟩⟩
      exact pivotParam_ones hd k k₀
  · -- embedded
    have hall : Embedded ⊤ (Idem n d) ((n - 1) * d) := by
      intro P hP
      obtain ⟨k, hk⟩ := chart_cover P hP
      rw [← range_pivotParam h] at hk
      obtain ⟨s, rfl⟩ := hk
      refine graphOfParam (j := ⊤) le_top (finrank_param h k) isOpen_univ (isOpen_pivotOpen k)
        (contDiff_pivotParam k ⊤).contDiffOn (contDiffOn_pivotInv k ⊤) ?_
        (fun s _ => pivotInv_pivotParam k s) ?_ (mem_univ s)
      · intro s _; exact (pivotParam_mem_chart h k s).2
      · rw [image_univ, range_pivotParam h]; rfl
    intro j P hP
    obtain ⟨b, f, hf⟩ := hall P hP
    exact ⟨b, f, ProjectiveFaces.Graph.GraphAt.mono hf le_top⟩

end ProjectiveFaces.Atlas
