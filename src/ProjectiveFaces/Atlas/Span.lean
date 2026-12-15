module

public import ProjectiveFaces.Atlas.Charts

/-!
# Open pieces of the trace-one idempotents span, and rank one propagates

* `openSpan`: the trace-one idempotents lying in an open set that meets them span `Herm_n(D)`.
* `minorsContinue`: a linear map of `Herm_n(D)` taking the trace-one idempotents of such an open
  set into the real multiples `Rₙ(D)` of trace-one idempotents takes all of `Rₙ(D)` into itself.

Both follow from `pivotContinue`: a linear functional, and each minor identity of the image under
the linear map, is real analytic on the matrices.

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

/-- Every Hermitian matrix of an allowed model lies in the span of the trace-one idempotents. -/
theorem herm_le_span_idem (h : Allowed n d) : hermSub n d ≤ Submodule.span ℝ (Idem n d) := by
  intro A hA
  obtain ⟨t, P, hP, -, -, -, rfl⟩ := spectral h hA
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (hP i))

/-- **Open pieces span** (Lemma 2.7(iii)). The trace-one idempotents lying in an open set that
meets them span the Hermitian matrices. -/
theorem openSpan (h : Allowed n d) {W : Set (Mat n)} (hW : IsOpen W)
    (hne : (Idem n d ∩ W).Nonempty) : Submodule.span ℝ (Idem n d ∩ W) = hermSub n d := by
  apply le_antisymm
  · exact Submodule.span_le.2 fun P hP => hP.1.1
  · refine (herm_le_span_idem h).trans (Submodule.span_le.2 fun P hP => ?_)
    by_contra hPS
    obtain ⟨f, hfP, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hPS inferInstance
    let F : Mat n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
    have h0 : ∀ Q ∈ Idem n d ∩ W, F Q = 0 := by
      intro Q hQ
      have : f Q ∈ (Submodule.span ℝ (Idem n d ∩ W)).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span hQ)
      rw [hfS] at this; exact this
    exact hfP (pivotContinue h (F.analyticOnNhd _) hW hne h0 P hP)

theorem csq_eq_re_cmul (y : Coef) : csq y = (cmul y (cconj y)).1.re := by
  rw [(cmul_cconj_self y).1, re_smul_cone]

/-- **Rank one propagates** (Lemma 2.7(iii)). A linear map of `Herm_n(D)` that takes the
trace-one idempotents lying in an open set meeting them into `Rₙ(D)` takes `Rₙ(D)` into itself. -/
theorem minorsContinue (h : Allowed n d) (L : hermSub n d →ₗ[ℝ] hermSub n d)
    {W : Set (Mat n)} (hW : IsOpen W) (hne : (Idem n d ∩ W).Nonempty)
    (hL : ∀ A : hermSub n d, (A : Mat n) ∈ Idem n d ∩ W → (L A : Mat n) ∈ rankOne n d) :
    ∀ A : hermSub n d, (A : Mat n) ∈ rankOne n d → (L A : Mat n) ∈ rankOne n d := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((hermSub n d).subtype ∘ₗ L)
  have hgL : ∀ A : hermSub n d, g A = L A := fun A => LinearMap.congr_fun hg A
  let G : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap g
  have hent : ∀ i j x, AnalyticAt ℝ (fun y : Mat n => G y i j) x :=
    fun i j x => ((entryCLM i j).comp G).analyticAt x
  have hre : ∀ i j x, AnalyticAt ℝ (fun y : Mat n => (G y i j).1.re) x :=
    fun i j x => ((reEntryCLM i j).comp G).analyticAt x
  -- the two families of minor identities, as analytic maps
  have hzero1 : ∀ i j, ∀ P ∈ Idem n d,
      (g P i i).1.re * (g P j j).1.re - csq (g P i j) = 0 := by
    intro i j
    refine pivotContinue h (F := fun y : Mat n => (G y i i).1.re * (G y j j).1.re -
      csq (G y i j)) (fun x _ => ?_) hW hne ?_
    · simp_rw [csq_eq_re_cmul]
      exact ((hre i i x).mul (hre j j x)).sub
        ((LinearMap.toContinuousLinearMap reL).analyticAt _ |>.comp
          (analyticAt_cmul (hent i j x) (analyticAt_cconj (hent i j x))))
    · intro P hP
      have hm := (minorIff_all h (L ⟨P, hP.1.1⟩).2).1 (hL ⟨P, hP.1.1⟩ hP)
      show (g P i i).1.re * (g P j j).1.re - csq (g P i j) = 0
      have : g P = L ⟨P, hP.1.1⟩ := hgL ⟨P, hP.1.1⟩
      rw [this, hm.1 i j, sub_self]
  have hzero2 : ∀ i j k, ∀ P ∈ Idem n d,
      (g P k k).1.re • g P i j - cmul (g P i k) (g P k j) = 0 := by
    intro i j k
    refine pivotContinue h (F := fun y : Mat n => (G y k k).1.re • G y i j -
      cmul (G y i k) (G y k j)) (fun x _ => ?_) hW hne ?_
    · exact ((hre k k x).smul (hent i j x)).sub (analyticAt_cmul (hent i k x) (hent k j x))
    · intro P hP
      have hm := (minorIff_all h (L ⟨P, hP.1.1⟩).2).1 (hL ⟨P, hP.1.1⟩ hP)
      show (g P k k).1.re • g P i j - cmul (g P i k) (g P k j) = 0
      have : g P = L ⟨P, hP.1.1⟩ := hgL ⟨P, hP.1.1⟩
      rw [this, hm.2 i j k, sub_self]
  intro A hA
  obtain ⟨t, P, hP, hAP⟩ := hA
  have hmP : MinorEqs (g P) :=
    ⟨fun i j => sub_eq_zero.1 (hzero1 i j P hP), fun i j k => sub_eq_zero.1 (hzero2 i j k P hP)⟩
  have hLA : (L A : Mat n) = t • g P := by
    rw [← hgL A, hAP, map_smul]
  rw [minorIff_all h (L A).2, hLA]
  exact minors_smul hmP t

end ProjectiveFaces.Atlas
