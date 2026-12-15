module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Linear differential systems preserve invariant subspaces

A solution of a linear differential equation `x' = A(t) x` on a compact interval, with `A`
continuous, that meets a subspace invariant under every `A(t)` at one time lies in that subspace at
all times. A moving family of vectors whose derivatives are combinations of the family, with
continuous coefficients, spans the same subspace at all times.

Both facts are consequences of uniqueness for linear systems, proved here by Grönwall's
inequality (T. H. Gronwall, *Note on the derivatives with respect to a parameter of the solutions
of a system of differential equations*, Ann. of Math. 20 (1919), 292–296), in the form
`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right` of Mathlib.
-/

@[expose] public section

open Set

namespace ProjectiveFaces.JoinODE

/-- Forward uniqueness for a differential inequality on `[t₀, b]`. -/
private theorem eqOn_zero_fwd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z z' : ℝ → F} {K a b t₀ : ℝ}
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (z' t) (Icc a b) t)
    (hK : ∀ t ∈ Icc a b, ‖z' t‖ ≤ K * ‖z t‖) (ht₀ : t₀ ∈ Icc a b) (h0 : z t₀ = 0) :
    ∀ t ∈ Icc t₀ b, z t = 0 := by
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := z') (K := K) ?_ ?_ h0 ?_
  · intro t ht
    exact (hz t ⟨ht₀.1.trans ht.1, ht.2⟩).continuousWithinAt.mono (Icc_subset_Icc_left ht₀.1)
  · intro t ht
    exact (hz t ⟨ht₀.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left (ht₀.1.trans ht.1)))
  · intro t ht
    exact hK t ⟨ht₀.1.trans ht.1, ht.2.le⟩

/-- Two-sided uniqueness for a differential inequality: a function on `[a, b]` with
`‖z'(t)‖ ≤ K ‖z(t)‖` that vanishes at one time `t₀ ∈ [a, b]` vanishes on all of `[a, b]`. -/
theorem eqOn_zero_of_norm_deriv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z z' : ℝ → F} {K a b t₀ : ℝ}
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (z' t) (Icc a b) t)
    (hK : ∀ t ∈ Icc a b, ‖z' t‖ ≤ K * ‖z t‖) (ht₀ : t₀ ∈ Icc a b) (h0 : z t₀ = 0) :
    ∀ t ∈ Icc a b, z t = 0 := by
  intro t ht
  rcases le_total t₀ t with h | h
  · exact eqOn_zero_fwd hz hK ht₀ h0 t ⟨h, ht.2⟩
  · -- reflect time
    have hw : ∀ s ∈ Icc (-b) (-a), HasDerivWithinAt (fun s => z (-s)) (-z' (-s)) (Icc (-b) (-a)) s := by
      intro s hs
      have hs' : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hmaps : MapsTo (Neg.neg : ℝ → ℝ) (Icc (-b) (-a)) (Icc a b) :=
        fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have := (hz (-s) hs').scomp s
        ((hasDerivAt_neg s).hasDerivWithinAt (s := Icc (-b) (-a))) hmaps
      simpa [Function.comp_def] using this
    have hwK : ∀ s ∈ Icc (-b) (-a), ‖-z' (-s)‖ ≤ K * ‖z (-s)‖ := by
      intro s hs
      rw [norm_neg]
      exact hK (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have := eqOn_zero_fwd hw hwK (t₀ := -t₀) ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
      (by simpa using h0) (-t) ⟨by linarith, by linarith [ht.1]⟩
    simpa using this

/-- In a finite-dimensional space every subspace `S` is the kernel of a continuous linear
idempotent `Q` (a projection along `S` onto a complement). -/
private theorem exists_proj_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E) :
    ∃ Q : E →L[ℝ] E, (∀ y, Q y = 0 ↔ y ∈ S) ∧ ∀ y, y - Q y ∈ S := by
  obtain ⟨T, hT⟩ := S.exists_isCompl
  let q : E →ₗ[ℝ] E := T.subtype ∘ₗ T.projectionOnto S hT.symm
  have hq : ∀ y, q y = 0 ↔ y ∈ S := by
    intro y
    simp only [q, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      ZeroMemClass.coe_eq_zero]
    exact Submodule.projectionOnto_apply_eq_zero_iff hT.symm
  refine ⟨LinearMap.toContinuousLinearMap q, hq, fun y => ?_⟩
  rw [← hq]
  have hqq : q (q y) = q y := by
    simp only [q, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [Submodule.projectionOnto_apply_left]
  simp [map_sub, hqq]

/-- **Invariant subspaces of linear systems.** Let `A : ℝ → E →L[ℝ] E` be continuous on `[a, b]`
and let `S` be a subspace of the finite-dimensional space `E` with `A(t) S ⊆ S` for every
`t ∈ [a, b]`. A solution of `x' = A(t) x` on `[a, b]` with `x(t₀) ∈ S` for one `t₀ ∈ [a, b]`
satisfies `x(t) ∈ S` for every `t ∈ [a, b]`. -/
theorem mem_of_linear_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : ℝ → E →L[ℝ] E} {x : ℝ → E} {a b t₀ : ℝ} (S : Submodule ℝ E)
    (hA : ContinuousOn A (Icc a b)) (hS : ∀ t ∈ Icc a b, ∀ y ∈ S, A t y ∈ S)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (A t (x t)) (Icc a b) t)
    (ht₀ : t₀ ∈ Icc a b) (h0 : x t₀ ∈ S) :
    ∀ t ∈ Icc a b, x t ∈ S := by
  obtain ⟨Q, hQ, hQS⟩ := exists_proj_ker S
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hz : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => Q (x t)) (Q (A t (x t))) (Icc a b) t :=
    fun t ht => Q.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  have hK : ∀ t ∈ Icc a b, ‖Q (A t (x t))‖ ≤ (‖Q‖ * C) * ‖Q (x t)‖ := by
    intro t ht
    have h1 : Q (A t (x t)) = Q (A t (Q (x t))) := by
      have : A t (x t) = A t (x t - Q (x t)) + A t (Q (x t)) := by
        rw [← map_add, sub_add_cancel]
      rw [this, map_add, (hQ _).2 (hS t ht _ (hQS _)), zero_add]
    rw [h1]
    calc ‖Q (A t (Q (x t)))‖ ≤ ‖Q‖ * ‖A t (Q (x t))‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (‖A t‖ * ‖Q (x t)‖) := by gcongr; exact (A t).le_opNorm _
      _ ≤ ‖Q‖ * (C * ‖Q (x t)‖) := by gcongr; exact hC t ht
      _ = (‖Q‖ * C) * ‖Q (x t)‖ := by ring
  intro t ht
  exact (hQ _).1 (eqOn_zero_of_norm_deriv_le hz hK ht₀ ((hQ _).2 h0) t ht)

/-- **Moving frames of a linear system span a fixed subspace.** Let `v i : ℝ → E`, `i ∈ ι` finite,
satisfy `v i' = ∑ j, c i j t • v j` on `[a, b]` with coefficients `c i j` continuous on `[a, b]`.
Then for every `t ∈ [a, b]` each `v i t` lies in the span of the vectors `v j t₀`. -/
theorem mem_span_of_linear_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {v : ι → ℝ → E} {c : ι → ι → ℝ → ℝ}
    {a b t₀ : ℝ} (hc : ∀ i j, ContinuousOn (c i j) (Icc a b))
    (hv : ∀ i, ∀ t ∈ Icc a b, HasDerivWithinAt (v i) (∑ j, c i j t • v j t) (Icc a b) t)
    (ht₀ : t₀ ∈ Icc a b) :
    ∀ t ∈ Icc a b, ∀ i, v i t ∈ Submodule.span ℝ (range fun j => v j t₀) := by
  set S := Submodule.span ℝ (range fun j => v j t₀)
  obtain ⟨Q, hQ, -⟩ := exists_proj_ker S
  have hcont : ContinuousOn (fun t => fun i j => c i j t) (Icc a b) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hc i j
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C := max C₀ 0
  have hcC : ∀ t ∈ Icc a b, ∀ i j, |c i j t| ≤ C := by
    intro t ht i j
    calc |c i j t| = ‖(fun i j => c i j t) i j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(fun i j => c i j t) i‖ := norm_le_pi_norm (f := (fun i j => c i j t) i) j
      _ ≤ ‖(fun i j => c i j t)‖ := norm_le_pi_norm (f := fun i j => c i j t) i
      _ ≤ C := (hC₀ t ht).trans (le_max_left _ _)
  have hz : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t i => Q (v i t))
      (fun i => ∑ j, c i j t • Q (v j t)) (Icc a b) t := by
    intro t ht
    refine hasDerivWithinAt_pi.2 fun i => ?_
    have := Q.hasFDerivAt.comp_hasDerivWithinAt t (hv i t ht)
    simpa [map_sum, map_smul, Function.comp_def] using this
  have hK : ∀ t ∈ Icc a b, ‖(fun i => ∑ j, c i j t • Q (v j t))‖ ≤
      (Fintype.card ι * C) * ‖(fun i => Q (v i t))‖ := by
    intro t ht
    have hC0 : 0 ≤ C := le_max_right _ _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    calc ‖∑ j, c i j t • Q (v j t)‖ ≤ ∑ j, ‖c i j t • Q (v j t)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : ι, C * ‖(fun i => Q (v i t))‖ := by
        gcongr with j
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hcC t ht i j) (norm_le_pi_norm (fun i => Q (v i t)) j)
          (norm_nonneg _) hC0
      _ = (Fintype.card ι * C) * ‖(fun i => Q (v i t))‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h0 : (fun i => Q (v i t₀)) = 0 := by
    funext i
    exact (hQ _).2 (Submodule.subset_span ⟨i, rfl⟩)
  intro t ht i
  have := eqOn_zero_of_norm_deriv_le hz hK ht₀ h0 t ht
  exact (hQ _).1 (congrFun this i)

/-- Under the hypotheses of `mem_span_of_linear_frame`, the span of the moving family is the same
at any two times of `[a, b]`. -/
theorem span_eq_of_linear_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {v : ι → ℝ → E} {c : ι → ι → ℝ → ℝ}
    {a b : ℝ} (hc : ∀ i j, ContinuousOn (c i j) (Icc a b))
    (hv : ∀ i, ∀ t ∈ Icc a b, HasDerivWithinAt (v i) (∑ j, c i j t • v j t) (Icc a b) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Submodule.span ℝ (range fun j => v j s) = Submodule.span ℝ (range fun j => v j t) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact mem_span_of_linear_frame hc hv ht s hs j
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact mem_span_of_linear_frame hc hv hs t ht j

end ProjectiveFaces.JoinODE
