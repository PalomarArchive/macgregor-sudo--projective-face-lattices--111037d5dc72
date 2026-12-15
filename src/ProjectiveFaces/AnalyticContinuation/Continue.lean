module

public import ProjectiveFaces.AnalyticContinuation.Pivot
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Identities on a nonempty open set and their propagation across pivots

* `localAnalytic`: a real analytic map on a real normed space vanishing on a nonempty open set
  vanishes everywhere (identity theorem).
* `localPolynomial`: a real polynomial in finitely many variables vanishing on a nonempty open set
  is the zero polynomial.
* `pivotContinue`: an analytic map on the matrices vanishing on a nonempty relatively open subset
  of the trace-one idempotents vanishes on all of them. The proof passes from one pivot chart to
  every other through their common point `ξξ*/n` with all `ξ_j = 1`.

Reference: the paper's Lemma 2.7(iii), proof; for the identity theorem, e.g. S. G. Krantz and
H. R. Parks, *A primer of real analytic functions*, 2nd ed., Corollary 1.2.7.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.AnalyticContinuation

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors

open scoped Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false

/-- **Identity theorem on a whole space.** A real analytic map on a real normed space that
vanishes on a nonempty open set vanishes everywhere. -/
theorem localAnalytic {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} (hF : AnalyticOnNhd ℝ F Set.univ)
    {O : Set E} (hO : IsOpen O) (hne : O.Nonempty) (h0 : ∀ x ∈ O, F x = 0) : ∀ x, F x = 0 := by
  obtain ⟨z, hz⟩ := hne
  have hev : F =ᶠ[nhds z] 0 :=
    Filter.eventually_of_mem (hO.mem_nhds hz) fun x hx => h0 x hx
  intro x
  exact hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero convex_univ.isPreconnected
    (Set.mem_univ z) hev (Set.mem_univ x)

/-- **A real polynomial vanishing on a nonempty open set is zero** (Lemma 2.7(iii), proof). -/
theorem localPolynomial {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) {O : Set (σ → ℝ)}
    (hO : IsOpen O) (hne : O.Nonempty) (h0 : ∀ x ∈ O, MvPolynomial.eval x p = 0) : p = 0 := by
  have h := localAnalytic (AnalyticOnNhd.eval_mvPolynomial p) hO hne h0
  exact MvPolynomial.funext fun x => by simpa using h x

variable {n d : ℕ}

/-- An analytic map vanishing near one parameter of a pivot chart vanishes on the whole chart. -/
theorem chart_zero_of_open {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Mat n → G} (hF : AnalyticOnNhd ℝ F Set.univ) (k : Fin n) {O : Set (Param n d k)}
    (hO : IsOpen O) (hne : O.Nonempty) (h0 : ∀ s ∈ O, F (pivotParam k s) = 0) :
    ∀ s : Param n d k, F (pivotParam k s) = 0 :=
  localAnalytic (F := F ∘ pivotParam k)
    (fun s _ => (hF _ (Set.mem_univ _)).comp (analyticAt_pivotParam k s)) hO hne h0

/-- **Propagation across pivots** (Lemma 2.7(iii), proof). Let `F` be real analytic on the
matrices. If `F` vanishes on the trace-one idempotents lying in an open set `W` that meets them,
then `F` vanishes on all trace-one idempotents. -/
theorem pivotContinue (h : Allowed n d) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Mat n → G} (hF : AnalyticOnNhd ℝ F Set.univ) {W : Set (Mat n)} (hW : IsOpen W)
    (hne : (Idem n d ∩ W).Nonempty) (h0 : ∀ P ∈ Idem n d ∩ W, F P = 0) :
    ∀ P ∈ Idem n d, F P = 0 := by
  have hd : 1 ≤ d := one_le_of_allowed h
  obtain ⟨P₀, hP₀, hP₀W⟩ := hne
  obtain ⟨k₀, hk₀⟩ := chart_cover P₀ hP₀
  rw [← range_pivotParam h] at hk₀
  obtain ⟨s₀, rfl⟩ := hk₀
  -- the first chart
  have hfirst : ∀ s, F (pivotParam k₀ s) = 0 :=
    chart_zero_of_open hF k₀ (hW.preimage (continuous_pivotParam k₀)) ⟨s₀, hP₀W⟩
      fun s hs => h0 _ ⟨pivotParam_mem h k₀ s, hs⟩
  have hchart₀ : ∀ P ∈ chart n d k₀, F P = 0 := by
    intro P hP; rw [← range_pivotParam h] at hP; obtain ⟨s, rfl⟩ := hP; exact hfirst s
  -- every other chart, through the common point
  have hall : ∀ k (s : Param n d k), F (pivotParam k s) = 0 := by
    intro k
    have hcont : Continuous fun s : Param n d k => (pivotParam k s k₀ k₀).1.re :=
      (continuous_re_entry k₀ k₀).comp (continuous_pivotParam k)
    refine chart_zero_of_open hF k (isOpen_lt (continuous_const (y := (0 : ℝ))) hcont)
      ⟨onesParam hd k, ?_⟩ fun s hs => hchart₀ _ ⟨pivotParam_mem h k s, hs⟩
    show 0 < (pivotParam k (onesParam hd k) k₀ k₀).1.re
    rw [pivotParam_ones hd k k₀]
    exact (pivotParam_mem_chart h k₀ _).2
  intro P hP
  obtain ⟨k, hk⟩ := chart_cover P hP
  rw [← range_pivotParam h] at hk
  obtain ⟨s, rfl⟩ := hk
  exact hall k s

end ProjectiveFaces.AnalyticContinuation
