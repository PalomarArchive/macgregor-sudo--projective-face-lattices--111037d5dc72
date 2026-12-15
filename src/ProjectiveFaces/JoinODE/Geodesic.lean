module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Joining nearby points by solutions of a geodesic equation

Let `E` be a finite-dimensional real normed space, `U ⊆ E` open and
`Γ : E → E →L[ℝ] E →L[ℝ] E` of class `C^k`, `k ≥ 1`, on `U`. The second-order equation
`γ'' = Γ(γ)(γ', γ')` is the geodesic equation of an affine connection written in a chart (with the
sign convention of the chart). Near every point of `U`, any two points are joined by a solution on
`[0, 1]` which stays in a prescribed neighbourhood.

The proof is a shooting argument. The first-order system for position and velocity satisfies the
hypotheses of the Picard–Lindelöf theorem on a small ball, uniformly for small initial data, so each
starting point and small initial velocity has a solution on `[0, 1]`. Grönwall's inequality shows
that the endpoint map `v ↦ γ_{a,v}(1)` differs from `v ↦ a + v` by a map with Lipschitz constant
`3/8` on a small ball, and the contraction mapping principle (Banach) solves `γ_{a,v}(1) = b`.
This is the classical existence of convex (normal) neighbourhoods, J. H. C. Whitehead,
*Convex regions in the geometry of paths*, Quart. J. Math. 3 (1932), 33–42; see also
S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry* I, Chapter III, Section 8
(Theorem 8.7, convex normal neighbourhoods). The
argument here does not differentiate the solution in its initial data.
-/

@[expose] public section

open Set Metric Filter Topology

namespace ProjectiveFaces.JoinODE

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first-order system `x' = w/2`, `w' = Γ(x)(w, w)/2` for position `x` and doubled velocity
`w = 2γ'`; the doubling makes the vector field small on a ball of radius `A` around `(p, 0)`. -/
noncomputable def geoField (Γ : E → E →L[ℝ] E →L[ℝ] E) (y : E × E) : E × E :=
  ((1 / 2 : ℝ) • y.2, (1 / 2 : ℝ) • Γ y.1 y.2 y.2)

omit [NormedSpace ℝ E] in
/-- Membership in a closed ball about `(p, 0)` for the maximum norm on `E × E`. -/
theorem mem_closedBall_prod_zero {p : E} {r : ℝ} {y : E × E} :
    y ∈ closedBall (p, (0 : E)) r ↔ ‖y.1 - p‖ ≤ r ∧ ‖y.2‖ ≤ r := by
  rw [mem_closedBall, dist_eq_norm, norm_prod_le_iff]
  simp

/-- The first component of a differentiable curve in `E × E`. -/
theorem hasDerivWithinAt_fst' {f : ℝ → E × E} {f' : E × E} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun t => (f t).1) f'.1 s t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h

/-- The second component of a differentiable curve in `E × E`. -/
theorem hasDerivWithinAt_snd' {f : ℝ → E × E} {f' : E × E} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun t => (f t).2) f'.2 s t :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h

/-- A derivative within `[a, b]` at `t ∈ [a, b)` is also a right derivative. -/
theorem hasDerivWithinAt_Ici_of_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {a b t : ℝ} (h : HasDerivWithinAt f f' (Icc a b) t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E} {A M η : ℝ}

/-- A solution of the first-order system on `[0, 1]` staying in the closed ball of radius `A`
about `(p, 0)`. -/
def IsTraj (Γ : E → E →L[ℝ] E →L[ℝ] E) (p : E) (A : ℝ) (α : ℝ → E × E) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1,
    α t ∈ closedBall (p, (0 : E)) A ∧ HasDerivWithinAt α (geoField Γ (α t)) (Icc 0 1) t

/-- The vector field is bounded by `A/2` on the ball of radius `A` when `‖Γ‖ A ≤ 1` there. -/
theorem geoField_norm_le (hM : ∀ x ∈ closedBall p A, ‖Γ x‖ ≤ M) (hM0 : 0 ≤ M)
    (hMA : M * A ≤ 1) {y : E × E} (hy : y ∈ closedBall (p, (0 : E)) A) :
    ‖geoField Γ y‖ ≤ A / 2 := by
  obtain ⟨h1, h2⟩ := mem_closedBall_prod_zero.1 hy
  have hA : 0 ≤ A := (norm_nonneg _).trans h2
  have hx : y.1 ∈ closedBall p A := by rwa [mem_closedBall, dist_eq_norm]
  rw [norm_prod_le_iff]
  constructor
  · simp only [geoField, norm_smul]
    norm_num
    linarith
  · simp only [geoField, norm_smul]
    have hΓ := (Γ y.1).le_opNorm₂ y.2 y.2
    have hb : ‖Γ y.1 y.2 y.2‖ ≤ A := by
      calc ‖Γ y.1 y.2 y.2‖ ≤ ‖Γ y.1‖ * ‖y.2‖ * ‖y.2‖ := hΓ
        _ ≤ M * A * A := by gcongr; exact hM _ hx
        _ ≤ 1 * A := by gcongr
        _ = A := one_mul A
    norm_num
    linarith

/-- The vector field is `1`-Lipschitz on the ball when the quadratic part is `η`-Lipschitz with
`η ≤ 1`. -/
theorem geoField_lipschitz
    (hη : ∀ y ∈ closedBall (p, (0 : E)) A, ∀ y' ∈ closedBall (p, (0 : E)) A,
      ‖Γ y.1 y.2 y.2 - Γ y'.1 y'.2 y'.2‖ ≤ η * ‖y - y'‖) (hη1 : η ≤ 1) :
    LipschitzOnWith 1 (geoField Γ) (closedBall (p, (0 : E)) A) := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_prod_le_iff]
  have hn : 0 ≤ ‖y - y'‖ := norm_nonneg _
  constructor
  · simp only [geoField, Prod.fst_sub, ← smul_sub, norm_smul]
    have : ‖y.2 - y'.2‖ ≤ ‖y - y'‖ := norm_snd_le (y - y')
    norm_num
    linarith
  · simp only [geoField, Prod.snd_sub, ← smul_sub, norm_smul]
    have := hη y hy y' hy'
    norm_num
    nlinarith

/-- The Picard–Lindelöf hypotheses on `[0, 1]` for initial data within `A/2` of `(p, 0)`. -/
theorem isPicardLindelof_geoField (hA : 0 < A)
    (hb : ∀ y ∈ closedBall (p, (0 : E)) A, ‖geoField Γ y‖ ≤ A / 2)
    (hl : LipschitzOnWith 1 (geoField Γ) (closedBall (p, (0 : E)) A)) :
    IsPicardLindelof (fun _ => geoField Γ) (tmin := 0) (tmax := 1) ⟨0, by simp⟩ (p, (0 : E))
      ⟨A, hA.le⟩ ⟨A / 2, by positivity⟩ ⟨A / 2, by positivity⟩ 1 := by
  refine IsPicardLindelof.of_time_independent (fun y hy => hb y hy) hl ?_
  show A / 2 * max (1 - 0) (0 - 0) ≤ A - A / 2
  norm_num
  linarith

/- The next proof adapts `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`.
Adapted from Mathlib, https://github.com/leanprover-community/mathlib4, commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, file `Mathlib/Analysis/ODE/ExistUnique.lean`,
declaration `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`, copyright (c) 2026
Winston Yin, released under the Apache License 2.0 (license identifier Apache-2.0; see the file
LICENSE of that repository). Modifications: the conclusion also records that the solution stays in
the closed ball of the Picard–Lindelöf hypotheses (Mathlib's
`ODE.FunSpace.compProj_mem_closedBall`), and the statement is restated for this file.
With thanks to the author and the Mathlib community.
"If I have seen further it is by standing on the sholders of Giants." — Isaac Newton, letter to
Robert Hooke, 1676. -/
/-- Picard–Lindelöf existence, recording that the solution stays in the closed ball on which the
hypotheses hold. -/
theorem exists_traj_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → F → F} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : F} {a r L K : NNReal}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → F, α t₀ = x ∧ ∀ t ∈ Icc tmin tmax,
      α t ∈ closedBall x₀ a ∧ HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀],
    fun t ht ↦ ⟨α.compProj_mem_closedBall hf.mul_max_le, ?_⟩⟩
  apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ ht' ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Grönwall: two solutions of the system separate at most exponentially. -/
theorem traj_dist (hl : LipschitzOnWith 1 (geoField Γ) (closedBall (p, (0 : E)) A))
    {α β : ℝ → E × E} (hα : IsTraj Γ p A α) (hβ : IsTraj Γ p A β) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖α t - β t‖ ≤ ‖α 0 - β 0‖ * Real.exp t := by
  intro t ht
  have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => geoField Γ)
    (s := fun _ => closedBall (p, (0 : E)) A) (K := 1) (fun _ _ => hl)
    (fun t ht => (hα t ht).2.continuousWithinAt)
    (fun t ht => hasDerivWithinAt_Ici_of_Icc (hα t (Ico_subset_Icc_self ht)).2 ht)
    (fun t ht => (hα t (Ico_subset_Icc_self ht)).1)
    (fun t ht => (hβ t ht).2.continuousWithinAt)
    (fun t ht => hasDerivWithinAt_Ici_of_Icc (hβ t (Ico_subset_Icc_self ht)).2 ht)
    (fun t ht => (hβ t (Ico_subset_Icc_self ht)).1) (le_of_eq (dist_eq_norm _ _)) t ht
  simpa [dist_eq_norm] using this

/-- The key estimate of the shooting argument: for two solutions from the same point, the endpoint
map minus its linear part has Lipschitz constant `3η/4` in the doubled initial velocity. -/
theorem shoot_lip (hl : LipschitzOnWith 1 (geoField Γ) (closedBall (p, (0 : E)) A))
    (hη : ∀ y ∈ closedBall (p, (0 : E)) A, ∀ y' ∈ closedBall (p, (0 : E)) A,
      ‖Γ y.1 y.2 y.2 - Γ y'.1 y'.2 y'.2‖ ≤ η * ‖y - y'‖) (hη0 : 0 ≤ η)
    {α β : ℝ → E × E} (hα : IsTraj Γ p A α) (hβ : IsTraj Γ p A β) (h1 : (α 0).1 = (β 0).1) :
    ‖((α 1).1 - (1 / 2 : ℝ) • (α 0).2) - ((β 1).1 - (1 / 2 : ℝ) • (β 0).2)‖ ≤
      (3 / 4 * η) * ‖(α 0).2 - (β 0).2‖ := by
  set D := ‖(α 0).2 - (β 0).2‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, ‖α t - β t‖ ≤ 3 * D := by
    intro t ht
    have h0 : ‖α 0 - β 0‖ ≤ D := by
      rw [norm_prod_le_iff]
      refine ⟨?_, le_rfl⟩
      simpa [h1] using hD0
    have hexp : Real.exp t ≤ 3 := by
      calc Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht.2
        _ ≤ 3 := Real.exp_one_lt_three.le
    calc ‖α t - β t‖ ≤ ‖α 0 - β 0‖ * Real.exp t := traj_dist hl hα hβ t ht
      _ ≤ D * 3 := mul_le_mul h0 hexp (Real.exp_pos _).le hD0
      _ = 3 * D := mul_comm _ _
  -- the velocity defect
  set e : ℝ → E := fun t => (α t).2 - (β t).2 - ((α 0).2 - (β 0).2) with he
  have he' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt e
      ((1 / 2 : ℝ) • Γ (α t).1 (α t).2 (α t).2 - (1 / 2 : ℝ) • Γ (β t).1 (β t).2 (β t).2)
      (Icc 0 1) t := fun t ht =>
    ((hasDerivWithinAt_snd' (hα t ht).2).sub (hasDerivWithinAt_snd' (hβ t ht).2)).sub_const _
  have heb : ∀ t ∈ Icc (0 : ℝ) 1, ‖e t‖ ≤ 3 / 2 * η * D := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' he' (C := 3 / 2 * η * D) (by
      intro t ht
      have ht' := Ico_subset_Icc_self ht
      rw [← smul_sub, norm_smul]
      have h := hη _ (hα t ht').1 _ (hβ t ht').1
      have h2 := hdist t ht'
      norm_num
      nlinarith)
    intro t ht
    have h := this t ht
    simp only [he, sub_self, sub_zero] at h
    calc ‖e t‖ ≤ 3 / 2 * η * D * t := h
      _ ≤ 3 / 2 * η * D * 1 := by gcongr; exact ht.2
      _ = 3 / 2 * η * D := mul_one _
  -- the position defect
  set h : ℝ → E := fun t => (α t).1 - (β t).1 - t • ((1 / 2 : ℝ) • ((α 0).2 - (β 0).2)) with hh
  have hh' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt h ((1 / 2 : ℝ) • e t) (Icc 0 1) t := by
    intro t ht
    have h3 := ((hasDerivWithinAt_fst' (hα t ht).2).sub (hasDerivWithinAt_fst' (hβ t ht).2)).sub
      (((hasDerivAt_id t).smul_const ((1 / 2 : ℝ) • ((α 0).2 - (β 0).2))).hasDerivWithinAt
        (s := Icc 0 1))
    convert h3 using 1
    · funext s
      rfl
    · show (1 / 2 : ℝ) • ((α t).2 - (β t).2 - ((α 0).2 - (β 0).2)) = _
      simp only [geoField, one_smul, smul_sub]
  have := norm_image_sub_le_of_norm_deriv_le_segment' hh' (C := 3 / 4 * η * D) (by
    intro t ht
    rw [norm_smul]
    have := heb t (Ico_subset_Icc_self ht)
    norm_num
    linarith) 1 h01
  have hval : h 1 - h 0 =
      ((α 1).1 - (1 / 2 : ℝ) • (α 0).2) - ((β 1).1 - (1 / 2 : ℝ) • (β 0).2) := by
    simp only [hh, one_smul, zero_smul, sub_zero, h1, sub_self, smul_sub]
    abel
  rw [hval] at this
  simpa using this

/-- The quantitative shooting theorem behind `smallEndpoints`. On the closed ball of radius `A`
about `p`, suppose `‖Γ‖ ≤ M` with `M A ≤ 1`, and the quadratic part `(x, w) ↦ Γ(x)(w, w)` is
`η`-Lipschitz on the ball of radius `A` about `(p, 0)` with `η ≤ 1/4`. Then any `a` with
`‖a - p‖ ≤ A/2` and `b` with `‖b - a‖ ≤ A/8` are joined by a solution on `[0, 1]` staying in the
closed ball of radius `A` about `p`. -/
theorem exists_geodesic_of_bounds [CompleteSpace E] (hA : 0 < A)
    (hM : ∀ x ∈ closedBall p A, ‖Γ x‖ ≤ M) (hM0 : 0 ≤ M) (hMA : M * A ≤ 1)
    (hη : ∀ y ∈ closedBall (p, (0 : E)) A, ∀ y' ∈ closedBall (p, (0 : E)) A,
      ‖Γ y.1 y.2 y.2 - Γ y'.1 y'.2 y'.2‖ ≤ η * ‖y - y'‖) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 4)
    {a b : E} (ha : ‖a - p‖ ≤ A / 2) (hab : ‖b - a‖ ≤ A / 8) :
    ∃ γ v : ℝ → E,
        γ 0 = a ∧ γ 1 = b ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall p A) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (v t) (Icc 0 1) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (Γ (γ t) (v t) (v t)) (Icc 0 1) t) ∧
        (a = b → ∀ t ∈ Icc (0 : ℝ) 1, γ t = a ∧ v t = 0) ∧
        (a ≠ b → v 0 ≠ 0) := by
  have hl := geoField_lipschitz hη (by linarith)
  have hPL := isPicardLindelof_geoField hA (fun y hy => geoField_norm_le hM hM0 hMA hy) hl
  have hex : ∀ y : E × E, ∃ α : ℝ → E × E,
      y ∈ closedBall (p, (0 : E)) (A / 2) → α 0 = y ∧ IsTraj Γ p A α := by
    intro y
    by_cases hy : y ∈ closedBall (p, (0 : E)) (A / 2)
    · obtain ⟨α, h0, h⟩ := exists_traj_mem hPL hy
      exact ⟨α, fun _ => ⟨h0, h⟩⟩
    · exact ⟨fun _ => y, fun h => absurd h hy⟩
  choose α hα using hex
  have hy : ∀ v : E, ‖v‖ ≤ A / 4 → ((a, (2 : ℝ) • v) : E × E) ∈ closedBall (p, (0 : E)) (A / 2) := by
    intro v hv
    rw [mem_closedBall_prod_zero]
    refine ⟨ha, ?_⟩
    simp only [norm_smul, Real.norm_ofNat]
    linarith
  -- the constant solution at `a`
  set c : ℝ → E × E := fun _ => ((a, 0) : E × E) with hc_def
  have hc : IsTraj Γ p A c := by
    intro t _
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_prod_zero]
      exact ⟨by linarith, by rw [norm_zero]; linarith⟩
    · have : geoField Γ (c t) = 0 := by simp [hc_def, geoField]
      rw [this]
      exact hasDerivWithinAt_const _ _ _
  set R : E → E := fun v => (α (a, (2 : ℝ) • v) 1).1 - a - v with hR
  have hRlip : ∀ v w : E, ‖v‖ ≤ A / 4 → ‖w‖ ≤ A / 4 → ‖R v - R w‖ ≤ 3 / 8 * ‖v - w‖ := by
    intro v w hv hw
    have key := shoot_lip hl hη hη0 (hα _ (hy v hv)).2 (hα _ (hy w hw)).2
      (by rw [(hα _ (hy v hv)).1, (hα _ (hy w hw)).1])
    rw [(hα _ (hy v hv)).1, (hα _ (hy w hw)).1] at key
    have e1 : R v - R w = ((α (a, (2 : ℝ) • v) 1).1 - (1 / 2 : ℝ) • ((a, (2 : ℝ) • v) : E × E).2)
        - ((α (a, (2 : ℝ) • w) 1).1 - (1 / 2 : ℝ) • ((a, (2 : ℝ) • w) : E × E).2) := by
      simp only [hR, smul_smul]
      norm_num
      abel
    have e2 : ‖((a, (2 : ℝ) • v) : E × E).2 - ((a, (2 : ℝ) • w) : E × E).2‖ = 2 * ‖v - w‖ := by
      simp only [← smul_sub, norm_smul, Real.norm_ofNat]
    rw [e1]
    rw [e2] at key
    nlinarith [norm_nonneg (v - w)]
  have hR0 : ∀ v : E, ‖v‖ ≤ A / 4 → ‖R v‖ ≤ 3 / 8 * ‖v‖ := by
    intro v hv
    have key := shoot_lip hl hη hη0 (hα _ (hy v hv)).2 hc
      (by rw [(hα _ (hy v hv)).1])
    rw [(hα _ (hy v hv)).1] at key
    have e1 : R v = ((α (a, (2 : ℝ) • v) 1).1 - (1 / 2 : ℝ) • ((a, (2 : ℝ) • v) : E × E).2)
        - ((c 1).1 - (1 / 2 : ℝ) • (c 0).2) := by
      simp only [hR, hc_def, smul_smul]
      norm_num
      abel
    have e2 : ‖((a, (2 : ℝ) • v) : E × E).2 - (c 0).2‖ = 2 * ‖v‖ := by
      simp only [hc_def, sub_zero, norm_smul, Real.norm_ofNat]
    rw [e1]
    rw [e2] at key
    nlinarith [norm_nonneg v]
  -- the contraction on the closed ball of radius `A/4`
  have hA4 : 0 ≤ A / 4 := by positivity
  have hmaps : ∀ v ∈ closedBall (0 : E) (A / 4), (b - a) - R v ∈ closedBall (0 : E) (A / 4) := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv ⊢
    calc ‖(b - a) - R v‖ ≤ ‖b - a‖ + ‖R v‖ := norm_sub_le _ _
      _ ≤ A / 8 + 3 / 8 * (A / 4) := add_le_add hab ((hR0 v hv).trans (by gcongr))
      _ ≤ A / 4 := by linarith
  have : CompleteSpace (closedBall (0 : E) (A / 4)) := isClosed_closedBall.completeSpace_coe
  have : Nonempty (closedBall (0 : E) (A / 4)) := ⟨⟨0, mem_closedBall_self hA4⟩⟩
  let T : closedBall (0 : E) (A / 4) → closedBall (0 : E) (A / 4) :=
    fun v => ⟨(b - a) - R v, hmaps v v.2⟩
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hv := mem_closedBall_zero_iff.1 v.2
    have hw := mem_closedBall_zero_iff.1 w.2
    have := hRlip w v hw hv
    have e : (b - a - R v) - (b - a - R w) = R w - R v := by abel
    simp only [T]
    rw [e, norm_sub_rev (w : E) v] at *
    push_cast
    nlinarith [norm_nonneg ((v : E) - w)]
  obtain ⟨⟨v₀, hv₀m⟩, hfixp⟩ : ∃ v, T v = v := ⟨_, hT.fixedPoint_isFixedPt⟩
  have hfix : (b - a) - R v₀ = v₀ := congrArg Subtype.val hfixp
  have hv₀ : ‖v₀‖ ≤ A / 4 := mem_closedBall_zero_iff.1 hv₀m
  obtain ⟨htr0, htr⟩ := hα _ (hy v₀ hv₀)
  set tr := α (a, (2 : ℝ) • v₀) with htr_def
  refine ⟨fun t => (tr t).1, fun t => (1 / 2 : ℝ) • (tr t).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [htr0]
  · -- `γ 1 = b`
    have e : (tr 1).1 - b = -((b - a - R v₀) - v₀) := by simp only [hR, ← htr_def]; abel
    rw [hfix, sub_self, neg_zero] at e
    exact sub_eq_zero.1 e
  · intro t ht
    rw [mem_closedBall, dist_eq_norm]
    exact (mem_closedBall_prod_zero.1 (htr t ht).1).1
  · intro t ht
    exact hasDerivWithinAt_fst' (htr t ht).2
  · intro t ht
    have := (hasDerivWithinAt_snd' (htr t ht).2).const_smul (1 / 2 : ℝ)
    convert this using 1
    simp only [geoField, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul]
  · intro hab' t ht
    subst hab'
    have hv0 : v₀ = 0 := by
      have e : v₀ = -R v₀ := by rw [sub_self, zero_sub] at hfix; exact hfix.symm
      have h1 : ‖v₀‖ ≤ 3 / 8 * ‖v₀‖ := by
        calc ‖v₀‖ = ‖-R v₀‖ := by rw [← e]
          _ = ‖R v₀‖ := norm_neg _
          _ ≤ 3 / 8 * ‖v₀‖ := hR0 v₀ hv₀
      exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v₀])
    have hd := traj_dist hl htr hc t ht
    rw [htr0, hv0] at hd
    simp only [hc_def, smul_zero, sub_self, norm_zero, zero_mul, norm_le_zero_iff,
      sub_eq_zero] at hd
    show (tr t).1 = a ∧ (1 / 2 : ℝ) • (tr t).2 = 0
    rw [hd]
    simp
  · intro hab' h0
    apply hab'
    have hv0 : v₀ = 0 := by
      have := congrArg (fun y : E × E => (1 / 2 : ℝ) • y.2) htr0
      have h0' : (1 / 2 : ℝ) • (tr 0).2 = 0 := h0
      simp only at this
      rw [h0', smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
      exact this.symm
    have := hR0 0 (by simp; positivity)
    rw [norm_zero, mul_zero, norm_le_zero_iff] at this
    rw [hv0, this, sub_zero] at hfix
    exact (sub_eq_zero.1 hfix).symm

end Core

/-- **Two-point existence for the geodesic equation of a connection in a chart.**
Let `Γ : E → E →L[ℝ] E →L[ℝ] E` be of class `C^k` (`k ≥ 1`) on an open set `U` of a
finite-dimensional real normed space `E`, let `p ∈ U` and let `V` be a neighbourhood of `p`.
There is an open neighbourhood `U' ⊆ U` of `p` such that any two points `a, b ∈ U'` are joined by
a curve `γ` with velocity `v` on `[0, 1]`: `γ(0) = a`, `γ(1) = b`, `γ'(t) = v(t)` and
`v'(t) = Γ(γ(t))(v(t), v(t))` (one-sided at the ends), with `γ(t) ∈ U ∩ V` for all `t ∈ [0, 1]`.
When `a = b` the curve is constant with zero velocity; when `a ≠ b` the initial velocity is
nonzero. (Whitehead 1932; Kobayashi–Nomizu I, Chapter III, Theorem 8.7.)
Only `C¹` regularity of `Γ` is used. -/
theorem smallEndpoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {k : WithTop ℕ∞} (hk : 1 ≤ k) (hΓ : ContDiffOn ℝ k Γ U) {p : E} (hp : p ∈ U)
    {V : Set E} (hV : V ∈ 𝓝 p) :
    ∃ U' : Set E, IsOpen U' ∧ p ∈ U' ∧ U' ⊆ U ∧
      ∀ a ∈ U', ∀ b ∈ U', ∃ γ v : ℝ → E,
        γ 0 = a ∧ γ 1 = b ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U ∩ V) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (v t) (Icc 0 1) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (Γ (γ t) (v t) (v t)) (Icc 0 1) t) ∧
        (a = b → ∀ t ∈ Icc (0 : ℝ) 1, γ t = a ∧ v t = 0) ∧
        (a ≠ b → v 0 ≠ 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hΓp : ContDiffAt ℝ 1 Γ p := (hΓ.contDiffAt (hU.mem_nhds hp)).of_le hk
  obtain ⟨Λ, s, hs, hΛ⟩ := hΓp.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (hU.mem_nhds hp) hV) hs)
  set M : ℝ := ‖Γ p‖ + 1 with hM_def
  have hM0 : 0 ≤ M := by positivity
  have hΛ0 : (0 : ℝ) ≤ Λ := Λ.2
  set A : ℝ := min (ρ / 2) (1 / (16 * (Λ + 2 * M + 1))) with hA_def
  have hden : 0 < 16 * ((Λ : ℝ) + 2 * M + 1) := by positivity
  have hA0 : 0 < A := lt_min (by positivity) (by positivity)
  have hAρ : A < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hAΛ : ((Λ : ℝ) + 2 * M + 1) * A ≤ 1 / 16 := by
    have : A ≤ 1 / (16 * (Λ + 2 * M + 1)) := min_le_right _ _
    rw [le_div_iff₀ hden] at this
    linarith
  have hA1 : A ≤ 1 := by nlinarith
  have hball : closedBall p A ⊆ (U ∩ V) ∩ s := (closedBall_subset_ball hAρ).trans hρs
  have hM : ∀ x ∈ closedBall p A, ‖Γ x‖ ≤ M := by
    intro x hx
    have h1 : ‖Γ x - Γ p‖ ≤ Λ * ‖x - p‖ :=
      hΛ.norm_sub_le (hball hx).2 (hball (mem_closedBall_self hA0.le)).2
    have h2 : ‖x - p‖ ≤ A := by rwa [mem_closedBall, dist_eq_norm] at hx
    have h3 : ‖Γ x‖ - ‖Γ p‖ ≤ ‖Γ x - Γ p‖ := norm_sub_norm_le (Γ x) (Γ p)
    calc ‖Γ x‖ ≤ ‖Γ x - Γ p‖ + ‖Γ p‖ := by linarith
      _ ≤ Λ * A + ‖Γ p‖ := by gcongr; exact h1.trans (by gcongr)
      _ ≤ M := by rw [hM_def]; nlinarith
  have hMA : M * A ≤ 1 := by nlinarith
  set η : ℝ := ((Λ : ℝ) + 2 * M) * A with hη_def
  have hη : ∀ y ∈ closedBall (p, (0 : E)) A, ∀ y' ∈ closedBall (p, (0 : E)) A,
      ‖Γ y.1 y.2 y.2 - Γ y'.1 y'.2 y'.2‖ ≤ η * ‖y - y'‖ := by
    intro y hy y' hy'
    obtain ⟨hy1, hy2⟩ := mem_closedBall_prod_zero.1 hy
    obtain ⟨hy1', hy2'⟩ := mem_closedBall_prod_zero.1 hy'
    have hx : y.1 ∈ closedBall p A := by rwa [mem_closedBall, dist_eq_norm]
    have hx' : y'.1 ∈ closedBall p A := by rwa [mem_closedBall, dist_eq_norm]
    have hdx : ‖y.1 - y'.1‖ ≤ ‖y - y'‖ := norm_fst_le (y - y')
    have hdw : ‖y.2 - y'.2‖ ≤ ‖y - y'‖ := norm_snd_le (y - y')
    have hn := norm_nonneg (y - y')
    have split : Γ y.1 y.2 y.2 - Γ y'.1 y'.2 y'.2 =
        (Γ y.1 - Γ y'.1) y.2 y.2 + Γ y'.1 (y.2 - y'.2) y.2 + Γ y'.1 y'.2 (y.2 - y'.2) := by
      simp only [map_sub, sub_apply]
      abel
    have t1 : ‖(Γ y.1 - Γ y'.1) y.2 y.2‖ ≤ Λ * A * ‖y - y'‖ := by
      calc ‖(Γ y.1 - Γ y'.1) y.2 y.2‖ ≤ ‖Γ y.1 - Γ y'.1‖ * ‖y.2‖ * ‖y.2‖ :=
            (Γ y.1 - Γ y'.1).le_opNorm₂ _ _
        _ ≤ (Λ * ‖y - y'‖) * A * A := by
            gcongr
            exact (hΛ.norm_sub_le (hball hx).2 (hball hx').2).trans (by gcongr)
        _ ≤ (Λ * ‖y - y'‖) * A * 1 := by gcongr
        _ = Λ * A * ‖y - y'‖ := by ring
    have t2 : ‖Γ y'.1 (y.2 - y'.2) y.2‖ ≤ M * A * ‖y - y'‖ := by
      calc ‖Γ y'.1 (y.2 - y'.2) y.2‖ ≤ ‖Γ y'.1‖ * ‖y.2 - y'.2‖ * ‖y.2‖ := (Γ y'.1).le_opNorm₂ _ _
        _ ≤ M * ‖y - y'‖ * A := by gcongr; exact hM _ hx'
        _ = M * A * ‖y - y'‖ := by ring
    have t3 : ‖Γ y'.1 y'.2 (y.2 - y'.2)‖ ≤ M * A * ‖y - y'‖ := by
      calc ‖Γ y'.1 y'.2 (y.2 - y'.2)‖ ≤ ‖Γ y'.1‖ * ‖y'.2‖ * ‖y.2 - y'.2‖ := (Γ y'.1).le_opNorm₂ _ _
        _ ≤ M * A * ‖y - y'‖ := by gcongr; exact hM _ hx'
    rw [split]
    calc _ ≤ ‖(Γ y.1 - Γ y'.1) y.2 y.2 + Γ y'.1 (y.2 - y'.2) y.2‖ +
          ‖Γ y'.1 y'.2 (y.2 - y'.2)‖ := norm_add_le _ _
      _ ≤ ‖(Γ y.1 - Γ y'.1) y.2 y.2‖ + ‖Γ y'.1 (y.2 - y'.2) y.2‖ +
          ‖Γ y'.1 y'.2 (y.2 - y'.2)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ Λ * A * ‖y - y'‖ + M * A * ‖y - y'‖ + M * A * ‖y - y'‖ := by gcongr
      _ = η * ‖y - y'‖ := by rw [hη_def]; ring
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 4 := by rw [hη_def]; nlinarith
  refine ⟨ball p (A / 16), isOpen_ball, mem_ball_self (by positivity), ?_, ?_⟩
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans
      (hball.trans (inter_subset_left.trans inter_subset_left))
  intro a ha b hb
  rw [mem_ball, dist_eq_norm] at ha hb
  have hab : ‖b - a‖ ≤ A / 8 := by
    have := norm_sub_le_norm_sub_add_norm_sub b p a
    rw [norm_sub_rev p a] at this
    linarith
  obtain ⟨γ, v, h0, h1, hmem, hd1, hd2, heq, hne⟩ :=
    exists_geodesic_of_bounds hA0 hM hM0 hMA hη hη0 hη1 (by linarith) hab
  exact ⟨γ, v, h0, h1, fun t ht => (hball (hmem t ht)).1, hd1, hd2, heq, hne⟩


end ProjectiveFaces.JoinODE
