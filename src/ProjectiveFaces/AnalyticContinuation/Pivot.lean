module

public import ProjectiveFaces.Minors
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

/-!
# Pivot charts of the trace-one idempotents

For an allowed pair `(n, d)` and an index `k`, the `k`-th pivot chart parametrizes the trace-one
idempotents `P` with `Re P_{kk} > 0` by columns `ξ` over `D` with `ξ_k = 1`:
`s ↦ ξξ*/tr(ξξ*)`, where `ξ_j = s_j` for `j ≠ k`. The parameter space `D^{n-1}` is
`{j // j ≠ k} → coefSub d`.

Matrices carry the entrywise sup norm of `Matrix.Norms.Elementwise` (open it with
`open scoped Matrix.Norms.Elementwise`); its topology is the product topology.

Main results: `range_pivotParam` (the image of the `k`-th parametrization is exactly the chart
domain `{P ∈ Jₙ(D) : Re P_{kk} > 0}`), `chart_cover` (the charts cover `Jₙ(D)`) and
`analyticAt_pivotParam` (each parametrization is real analytic).

Reference: the paper's Lemma 2.7(ii)–(iii) and their proofs.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.AnalyticContinuation

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors

open scoped Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false

variable {n d : ℕ}

/-- The parameter space `D^{n-1}` of the `k`-th pivot chart: columns over `D` indexed by the
indices different from `k`. -/
abbrev Param (n d : ℕ) (k : Fin n) := {j : Fin n // j ≠ k} → coefSub d

/-- The column `ξ` with `ξ_k = 1` and `ξ_j = s_j` for `j ≠ k`. -/
def pivotVec (k : Fin n) (s : Param n d k) : Fin n → Coef :=
  fun j => if h : j = k then cone else (s ⟨j, h⟩ : Coef)

/-- The `k`-th pivot parametrization `s ↦ ξξ*/tr(ξξ*)` with `ξ = pivotVec k s`. -/
def pivotParam (k : Fin n) (s : Param n d k) : Mat n :=
  (htr (dyad (pivotVec k s)))⁻¹ • dyad (pivotVec k s)

/-- The `k`-th chart domain: the trace-one idempotents with positive `(k,k)` entry. -/
def chart (n d : ℕ) (k : Fin n) : Set (Mat n) := {P | P ∈ Idem n d ∧ 0 < (P k k).1.re}

/-! ### Elementary facts -/

theorem pivotVec_self (k : Fin n) (s : Param n d k) : pivotVec k s k = cone := by
  simp [pivotVec]

theorem pivotVec_ne (k : Fin n) (s : Param n d k) {j : Fin n} (hj : j ≠ k) :
    pivotVec k s j = (s ⟨j, hj⟩ : Coef) := by
  simp [pivotVec, hj]

theorem pivotVec_mem (hd : 1 ≤ d) (k : Fin n) (s : Param n d k) (j : Fin n) :
    pivotVec k s j ∈ coef d := by
  by_cases hj : j = k
  · subst hj; rw [pivotVec_self]
    simpa using smul_cone_mem_coef hd 1
  · rw [pivotVec_ne k s hj]; exact (s ⟨j, hj⟩).2

theorem one_le_htr_dyad (k : Fin n) (s : Param n d k) : 1 ≤ htr (dyad (pivotVec k s)) := by
  rw [htr_dyad]
  have := Finset.single_le_sum (f := fun i => csq (pivotVec k s i)) (fun i _ => csq_nonneg _)
    (Finset.mem_univ k)
  simpa [pivotVec_self, csq_cone] using this

theorem htr_dyad_pos (k : Fin n) (s : Param n d k) : 0 < htr (dyad (pivotVec k s)) :=
  lt_of_lt_of_le one_pos (one_le_htr_dyad k s)

theorem pivotParam_mem (h : Allowed n d) (k : Fin n) (s : Param n d k) :
    pivotParam k s ∈ Idem n d :=
  (pivotDyad h _).2 ⟨pivotVec k s, k, pivotVec_mem (one_le_of_allowed h) k s,
    pivotVec_self k s, rfl⟩

theorem pivotParam_col (k : Fin n) (s : Param n d k) (j : Fin n) :
    pivotParam k s j k = (htr (dyad (pivotVec k s)))⁻¹ • pivotVec k s j := by
  simp [pivotParam, dyad, pivotVec_self, cconj_one, cmul_one_right]

theorem re_pivotParam_self (k : Fin n) (s : Param n d k) :
    (pivotParam k s k k).1.re = (htr (dyad (pivotVec k s)))⁻¹ := by
  rw [pivotParam_col, pivotVec_self, re_smul_cone]

theorem pivotParam_mem_chart (h : Allowed n d) (k : Fin n) (s : Param n d k) :
    pivotParam k s ∈ chart n d k :=
  ⟨pivotParam_mem h k s, by rw [re_pivotParam_self]; exact inv_pos.2 (htr_dyad_pos k s)⟩

/-- **Pivot charts** (Lemma 2.7(iii)): the image of the `k`-th parametrization is exactly the set
of trace-one idempotents with positive `(k,k)` entry. -/
theorem range_pivotParam (h : Allowed n d) (k : Fin n) :
    Set.range (pivotParam (d := d) k) = chart n d k := by
  ext P
  constructor
  · rintro ⟨s, rfl⟩; exact pivotParam_mem_chart h k s
  · rintro ⟨hP, hk⟩
    have hm := minors_of_idem h hP
    have hH := hP.1
    set c := (P k k).1.re with hc
    have hk' : c ≠ 0 := hk.ne'
    let s : Param n d k := fun j => ⟨c⁻¹ • P j k, (coefSub d).smul_mem _ (hH.1 j k)⟩
    have hξ : pivotVec k s = fun i => c⁻¹ • P i k := by
      funext i
      by_cases hi : i = k
      · subst hi; rw [pivotVec_self, herm_diag hH i, ← hc, smul_smul, inv_mul_cancel₀ hk',
          one_smul]
      · rw [pivotVec_ne k s hi]
    have hdy : dyad (pivotVec k s) = c⁻¹ • P := by
      rw [hξ]
      funext i j
      simp only [dyad, Matrix.smul_apply, cconj_smul, cmul_smul_left, cmul_smul_right]
      rw [← hH.2 j k, ← hm.2 i j k, ← hc, smul_smul, smul_smul]
      congr 1; field_simp
    refine ⟨s, ?_⟩
    simp only [pivotParam]
    rw [hdy, htr_smul, hP.2.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hk', one_smul]

/-- A trace-one idempotent has some diagonal entry with positive real part. -/
theorem exists_pos_diag {P : Mat n} (hP : P ∈ Idem n d) : ∃ k, 0 < (P k k).1.re := by
  by_contra hc
  push Not at hc
  have : htr P ≤ 0 := Finset.sum_nonpos fun k _ => hc k
  rw [hP.2.2] at this; exact absurd this (by norm_num)

/-- The charts cover the trace-one idempotents. -/
theorem chart_cover (P : Mat n) (hP : P ∈ Idem n d) : ∃ k, P ∈ chart n d k :=
  (exists_pos_diag hP).imp fun _ hk => ⟨hP, hk⟩

/-- The parameter all of whose entries equal `1`. -/
def onesParam (hd : 1 ≤ d) (k : Fin n) : Param n d k :=
  fun _ => ⟨cone, by simpa using smul_cone_mem_coef hd 1⟩

theorem pivotVec_ones (hd : 1 ≤ d) (k : Fin n) : pivotVec k (onesParam hd k) = fun _ => cone := by
  funext j; by_cases hj : j = k
  · subst hj; exact pivotVec_self _ _
  · rw [pivotVec_ne k _ hj]; rfl

/-- All charts contain the same point `ξξ*/n` with every `ξ_j = 1`. -/
theorem pivotParam_ones (hd : 1 ≤ d) (k k' : Fin n) :
    pivotParam k (onesParam hd k) = pivotParam k' (onesParam hd k') := by
  simp only [pivotParam, pivotVec_ones]

/-! ### Analyticity -/

/-- The Cayley–Dickson product as a continuous bilinear map. -/
def cmulCLM : Coef →L[ℝ] Coef →L[ℝ] Coef :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ cmulL)

theorem cmulCLM_apply (x y : Coef) : cmulCLM x y = cmul x y := by
  simp [cmulCLM]

/-- The conjugation as a continuous linear map. -/
def cconjCLM : Coef →L[ℝ] Coef := LinearMap.toContinuousLinearMap cconjL

theorem cconjCLM_apply (x : Coef) : cconjCLM x = cconj x := by
  simp [cconjCLM]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem analyticAt_cmul {f g : E → Coef} {x : E} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun s => cmul (f s) (g s)) x :=
  by
  have h := AnalyticAt.comp (g := fun p : Coef × Coef => cmulCLM p.1 p.2)
    (f := fun s => (f s, g s)) (cmulCLM.analyticAt_bilinear (f x, g x)) (hf.prod hg)
  simpa only [Function.comp_def, cmulCLM_apply] using h

theorem analyticAt_cconj {f : E → Coef} {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun s => cconj (f s)) x :=
  by
  have h := (cconjCLM.analyticAt (f x)).comp hf
  simpa only [Function.comp_def, cconjCLM_apply] using h

/-- A matrix-valued map is analytic when all its entries are. -/
theorem analyticAt_mat {f : E → Mat n} {x : E} (h : ∀ i j, AnalyticAt ℝ (fun s => f s i j) x) :
    AnalyticAt ℝ f x := by
  have : AnalyticAt ℝ (fun s => fun i => fun j => f s i j) x :=
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j
  exact this

/-- The trace as a continuous linear functional. -/
def htrCLM (n : ℕ) : Mat n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (htrL n)

theorem htrCLM_apply (A : Mat n) : htrCLM n A = htr A := rfl

theorem analyticAt_pivotVec (k : Fin n) (s : Param n d k) (j : Fin n) :
    AnalyticAt ℝ (fun t : Param n d k => pivotVec k t j) s := by
  by_cases hj : j = k
  · subst hj; simp only [pivotVec_self]; exact analyticAt_const
  · simp only [pivotVec_ne k _ hj]
    exact ((coefSub d).subtypeL.comp (ContinuousLinearMap.proj ⟨j, hj⟩)).analyticAt s

theorem analyticAt_dyad (k : Fin n) (s : Param n d k) :
    AnalyticAt ℝ (fun t : Param n d k => dyad (pivotVec k t)) s :=
  analyticAt_mat fun i j =>
    analyticAt_cmul (analyticAt_pivotVec k s i) (analyticAt_cconj (analyticAt_pivotVec k s j))

/-- Each pivot parametrization is real analytic. -/
theorem analyticAt_pivotParam (k : Fin n) (s : Param n d k) :
    AnalyticAt ℝ (pivotParam (d := d) k) s := by
  have ht : AnalyticAt ℝ (fun t : Param n d k => htr (dyad (pivotVec k t))) s :=
    by
      have e : (fun t : Param n d k => htr (dyad (pivotVec k t))) =
          (htrCLM n) ∘ fun t => dyad (pivotVec k t) := rfl
      rw [e]; exact ((htrCLM n).analyticAt _).comp (analyticAt_dyad k s)
  exact (ht.inv (htr_dyad_pos k s).ne').smul (analyticAt_dyad k s)

theorem analyticOnNhd_pivotParam (k : Fin n) :
    AnalyticOnNhd ℝ (pivotParam (d := d) k) Set.univ :=
  fun s _ => analyticAt_pivotParam k s

theorem continuous_pivotParam (k : Fin n) : Continuous (pivotParam (d := d) k) :=
  continuous_iff_continuousAt.2 fun s => (analyticAt_pivotParam k s).continuousAt

end ProjectiveFaces.AnalyticContinuation
