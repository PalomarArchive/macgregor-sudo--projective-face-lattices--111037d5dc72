module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Calculus helpers for the difference estimates

* `contDiff_smul_of_tsupport`: a function `C^n` on an open set, multiplied by a `C^n` scalar function
  whose closed support lies in that set, is `C^n` on the whole space.
* `norm_hessian_smul_sub_le`: the Leibniz rule for second derivatives, in the form of a bound on
  `D²(η f) - η D²f` by `2 ‖Dη‖ ‖Df‖ + ‖D²η‖ ‖f‖`.
-/

@[expose] public section

open scoped ContDiff

namespace ProjectiveFaces.Nested

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A function that is `C^n` on an open set `Ω`, multiplied by a `C^n` scalar function with closed
support in `Ω`, is `C^n` everywhere. -/
theorem contDiff_smul_of_tsupport {n : WithTop ℕ∞} {ψ : V → ℝ} {v : V → W} {Ω : Set V}
    (hΩ : IsOpen Ω) (hψ : ContDiff ℝ n ψ) (hsupp : tsupport ψ ⊆ Ω) (hv : ContDiffOn ℝ n v Ω) :
    ContDiff ℝ n (fun y => ψ y • v y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hψ.contDiffAt.smul (hv.contDiffAt (hΩ.mem_nhds hy))
  · have hy' : y ∉ tsupport ψ := fun h => hy (hsupp h)
    rw [notMem_tsupport_iff_eventuallyEq] at hy'
    have : (fun y => ψ y • v y) =ᶠ[nhds y] fun _ => (0 : W) := by
      filter_upwards [hy'] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- The first derivative of a product with a scalar function. -/
theorem fderiv_smul_eq {η : V → ℝ} {f : V → W} (hη : Differentiable ℝ η)
    (hf : Differentiable ℝ f) :
    fderiv ℝ (fun y => η y • f y) =
      fun y => η y • fderiv ℝ f y + (fderiv ℝ η y).smulRight (f y) := by
  funext y
  exact fderiv_fun_smul (hη y) (hf y)

/-- **Leibniz rule for second derivatives**, as a bound: for `C²` maps `η : V → ℝ` and `f : V → W`,
`‖D²(η f) - η D²f‖ ≤ 2 ‖Dη‖ ‖Df‖ + ‖D²η‖ ‖f‖` pointwise. -/
theorem norm_hessian_smul_sub_le {η : V → ℝ} {f : V → W} (hη : ContDiff ℝ 2 η)
    (hf : ContDiff ℝ 2 f) (x : V) :
    ‖fderiv ℝ (fderiv ℝ (fun y => η y • f y)) x - η x • fderiv ℝ (fderiv ℝ f) x‖ ≤
      2 * ‖fderiv ℝ η x‖ * ‖fderiv ℝ f x‖ + ‖fderiv ℝ (fderiv ℝ η) x‖ * ‖f x‖ := by
  have hη1 : Differentiable ℝ η := hη.differentiable (by norm_num)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hDη : Differentiable ℝ (fderiv ℝ η) :=
    (hη.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [fderiv_smul_eq hη1 hf1]
  -- derivative of the first summand
  have h1 : HasFDerivAt (fun y => η y • fderiv ℝ f y)
      (η x • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ η x).smulRight (fderiv ℝ f x)) x :=
    (hη1 x).hasFDerivAt.smul (hDf x).hasFDerivAt
  -- derivative of the second summand, through the bilinear map `smulRightL`
  set S : (V →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] V →L[ℝ] W := ContinuousLinearMap.smulRightL ℝ V W
  have hc : HasFDerivAt (fun y => S (fderiv ℝ η y)) (S.comp (fderiv ℝ (fderiv ℝ η) x)) x :=
    S.hasFDerivAt.comp x (hDη x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => S (fderiv ℝ η y) (f y))
      ((S (fderiv ℝ η x)).comp (fderiv ℝ f x) +
        (S.comp (fderiv ℝ (fderiv ℝ η) x)).flip (f x)) x :=
    hc.clm_apply (hf1 x).hasFDerivAt
  have h12 := h1.fun_add h2
  have hfun : (fun y => η y • fderiv ℝ f y + (fderiv ℝ η y).smulRight (f y)) =
      fun y => η y • fderiv ℝ f y + S (fderiv ℝ η y) (f y) := rfl
  rw [hfun, h12.fderiv]
  have e1 : ‖(fderiv ℝ η x).smulRight (fderiv ℝ f x)‖ = ‖fderiv ℝ η x‖ * ‖fderiv ℝ f x‖ :=
    ContinuousLinearMap.norm_smulRight_apply _ _
  have e2 : ‖(S (fderiv ℝ η x)).comp (fderiv ℝ f x)‖ ≤ ‖fderiv ℝ η x‖ * ‖fderiv ℝ f x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have : (S (fderiv ℝ η x)).comp (fderiv ℝ f x) u = (fderiv ℝ η x).smulRight (fderiv ℝ f x u) :=
      rfl
    rw [this, ContinuousLinearMap.norm_smulRight_apply, mul_assoc]
    gcongr
    exact (fderiv ℝ f x).le_opNorm u
  have e3 : ‖(S.comp (fderiv ℝ (fderiv ℝ η) x)).flip (f x)‖ ≤
      ‖fderiv ℝ (fderiv ℝ η) x‖ * ‖f x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have : (S.comp (fderiv ℝ (fderiv ℝ η) x)).flip (f x) u =
        (fderiv ℝ (fderiv ℝ η) x u).smulRight (f x) := rfl
    rw [this, ContinuousLinearMap.norm_smulRight_apply]
    calc ‖fderiv ℝ (fderiv ℝ η) x u‖ * ‖f x‖ ≤ ‖fderiv ℝ (fderiv ℝ η) x‖ * ‖u‖ * ‖f x‖ := by
          gcongr; exact (fderiv ℝ (fderiv ℝ η) x).le_opNorm u
      _ = _ := by ring
  have : η x • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ η x).smulRight (fderiv ℝ f x) +
      ((S (fderiv ℝ η x)).comp (fderiv ℝ f x) + (S.comp (fderiv ℝ (fderiv ℝ η) x)).flip (f x)) -
      η x • fderiv ℝ (fderiv ℝ f) x =
      (fderiv ℝ η x).smulRight (fderiv ℝ f x) +
        ((S (fderiv ℝ η x)).comp (fderiv ℝ f x) + (S.comp (fderiv ℝ (fderiv ℝ η) x)).flip (f x)) := by
    abel
  rw [this]
  have t1 := norm_add_le ((fderiv ℝ η x).smulRight (fderiv ℝ f x))
    ((S (fderiv ℝ η x)).comp (fderiv ℝ f x) + (S.comp (fderiv ℝ (fderiv ℝ η) x)).flip (f x))
  have t2 := norm_add_le ((S (fderiv ℝ η x)).comp (fderiv ℝ f x))
    ((S.comp (fderiv ℝ (fderiv ℝ η) x)).flip (f x))
  rw [e1] at t1
  linarith

/-- The derivative of a first difference is the first difference of the derivative. -/
theorem fderiv_fwdDiff_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V → E}
    (hg : Differentiable ℝ g) (h : V) :
    fderiv ℝ (fun z => g (z + h) - g z) = fun y => fderiv ℝ g (y + h) - fderiv ℝ g y := by
  funext y
  have h1 : DifferentiableAt ℝ (fun z => g (z + h)) y :=
    (hg (y + h)).comp y (differentiableAt_id.add_const h)
  rw [fderiv_fun_sub h1 (hg y), fderiv_comp_add_right]

/-- Mean value bound for a first difference. -/
theorem norm_sub_translate_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V → E}
    (hg : Differentiable ℝ g) {K : ℝ} (hK : ∀ y, ‖fderiv ℝ g y‖ ≤ K) (h y : V) :
    ‖g (y + h) - g y‖ ≤ K * ‖h‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := g) (fun x _ => hg x)
    (fun x _ => hK x) (Set.mem_univ y) (Set.mem_univ (y + h))
  simpa using this

omit [NormedSpace ℝ V] in
/-- A continuous function with compact support has a nonnegative bound on its norm. -/
theorem exists_bound_of_compact {E : Type*} [NormedAddCommGroup E] {g : V → E}
    (hg : Continuous g) (hgc : HasCompactSupport g) : ∃ K, 0 ≤ K ∧ ∀ y, ‖g y‖ ≤ K := by
  obtain ⟨K, hK⟩ := hg.bounded_above_of_compact_support hgc
  exact ⟨max K 0, le_max_right _ _, fun y => (hK y).trans (le_max_left _ _)⟩

end ProjectiveFaces.Nested
