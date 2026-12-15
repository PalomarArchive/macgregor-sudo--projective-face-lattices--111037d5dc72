module

public import ProjectiveFaces.Plancherel.Deriv

/-!
# Square integrals of second derivatives through the Fourier transform

For a real compactly supported `C²` function `ψ` on a finite-dimensional real inner product
space, Plancherel's theorem expresses `∫ (∂ᵤ∂ᵥψ)²` as `∫ (4π² ⟪u,ξ⟫⟪v,ξ⟫)² |ψ̂(ξ)|²`, and more
generally the square integral of any real linear combination of second derivatives through
the corresponding combination of the multipliers. Two tests follow:

* `sum_integral_hessian_sq_eq_integral_laplacian_sq`: the sum over an orthonormal basis of the
  square integrals of all second derivatives equals the square integral of the Laplacian;
* `integral_mixed_sq_le` (in two variables): the square integral of the mixed derivative is at
  most half the sum of those of the two pure second derivatives.

Both are classical; see e.g. D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential
Equations of Second Order*, Section 9.4 (the `L²` Calderón–Zygmund identity).
-/

@[expose] public section

open MeasureTheory FourierTransform
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace ProjectiveFaces.Plancherel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier integral of a real function, viewed as complex valued. -/
def fourierReal (ψ : V → ℝ) : V → ℂ := 𝓕 (fun x => (ψ x : ℂ))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A second derivative `x ↦ D²ψ(x)(u,v)` of a `C²` function is continuous. -/
theorem continuous_hessian_apply {ψ : V → ℝ} (hψ : ContDiff ℝ 2 ψ) (u v : V) :
    Continuous fun x => fderiv ℝ (fderiv ℝ ψ) x u v := by
  have h : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A second derivative of a compactly supported function has compact support. -/
theorem hasCompactSupport_hessian_apply {ψ : V → ℝ} (hψc : HasCompactSupport ψ) (u v : V) :
    HasCompactSupport fun x => fderiv ℝ (fderiv ℝ ψ) x u v :=
  ((hψc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).comp_left
    (g := fun B : V →L[ℝ] V →L[ℝ] ℝ => B u v) (by simp)

/-- Fourier integral of a second derivative of a real compactly supported `C²` function. -/
theorem fourier_hessian_apply {ψ : V → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (u v ξ : V) :
    𝓕 (fun x => ((fderiv ℝ (fderiv ℝ ψ) x u v : ℝ) : ℂ)) ξ =
      ((-(4 * Real.pi ^ 2 * ⟪u, ξ⟫ * ⟪v, ξ⟫) : ℝ) : ℂ) * fourierReal ψ ξ := by
  have h1 : ContDiff ℝ 2 (fun x => Complex.ofRealCLM (ψ x)) := Complex.ofRealCLM.contDiff.comp hψ
  have h2 : HasCompactSupport (fun x => Complex.ofRealCLM (ψ x)) :=
    hψc.comp_left (g := Complex.ofRealCLM) (by simp)
  have h3 : (fun x => ((fderiv ℝ (fderiv ℝ ψ) x u v : ℝ) : ℂ)) =
      fun x => fderiv ℝ (fderiv ℝ (fun y => Complex.ofRealCLM (ψ y))) x u v := by
    funext x
    rw [fderiv_fderiv_clm_comp Complex.ofRealCLM hψ]
    rfl
  rw [h3, fourier_fderiv_fderiv_apply h1 h2, smul_eq_mul]
  rfl

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A finite sum of compactly supported functions has compact support. -/
theorem hasCompactSupport_finset_sum {ι : Type*} (s : Finset ι) {f : ι → V → ℝ}
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Plancherel's theorem for a real continuous compactly supported function. -/
theorem integral_sq_eq_integral_norm_sq_fourier {h : V → ℝ} (hc : Continuous h)
    (hcs : HasCompactSupport h) :
    ∫ x, h x ^ 2 = ∫ ξ, ‖𝓕 (fun x => (h x : ℂ)) ξ‖ ^ 2 := by
  have h1 : Continuous fun x => (h x : ℂ) := Complex.continuous_ofReal.comp hc
  have h2 : HasCompactSupport fun x => (h x : ℂ) := hcs.comp_left (g := Complex.ofReal) (by simp)
  rw [integral_norm_sq_fourier (h1.integrable_of_hasCompactSupport h2)
    (h1.memLp_of_hasCompactSupport h2)]
  simp [sq]

/-- The Fourier integral of a finite linear combination of integrable functions. -/
theorem fourier_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → V → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) (ξ : V) :
    𝓕 (fun x => ∑ i ∈ s, c i * f i x) ξ = ∑ i ∈ s, c i * 𝓕 (f i) ξ := by
  simp only [Real.fourier_eq, Finset.smul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  · intro i hi
    have := ((Real.fourierIntegral_convergent_iff (μ := volume) (f := f i) ξ).2 (hf i hi)).const_mul
      (c i)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, Circle.smul_def]
    ring

section Combination

variable {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u v : ι → V) (ψ : ι → V → ℝ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A real linear combination of second derivatives of `C²` functions is continuous. -/
theorem continuous_sum_hessian (hψ : ∀ i ∈ s, ContDiff ℝ 2 (ψ i)) :
    Continuous fun x => ∑ i ∈ s, c i * fderiv ℝ (fderiv ℝ (ψ i)) x (u i) (v i) :=
  continuous_finsetSum _ fun i hi => continuous_const.mul
    (continuous_hessian_apply (hψ i hi) _ _)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A real linear combination of second derivatives of compactly supported functions has compact
support. -/
theorem hasCompactSupport_sum_hessian (hψc : ∀ i ∈ s, HasCompactSupport (ψ i)) :
    HasCompactSupport fun x => ∑ i ∈ s, c i * fderiv ℝ (fderiv ℝ (ψ i)) x (u i) (v i) :=
  hasCompactSupport_finset_sum s fun i hi =>
    (hasCompactSupport_hessian_apply (hψc i hi) (u i) (v i)).comp_left
      (g := fun y : ℝ => c i * y) (by simp)

/-- Fourier integral of a real linear combination of second derivatives of compactly supported
`C²` functions: the multiplier of `∂ᵤ∂ᵥ` is `-4π² ⟪u,ξ⟫⟪v,ξ⟫`. -/
theorem fourier_sum_hessian (hψ : ∀ i ∈ s, ContDiff ℝ 2 (ψ i))
    (hψc : ∀ i ∈ s, HasCompactSupport (ψ i)) (ξ : V) :
    𝓕 (fun x => ((∑ i ∈ s, c i * fderiv ℝ (fderiv ℝ (ψ i)) x (u i) (v i) : ℝ) : ℂ)) ξ =
      ∑ i ∈ s, ((c i * -(4 * Real.pi ^ 2 * ⟪u i, ξ⟫ * ⟪v i, ξ⟫) : ℝ) : ℂ) *
        fourierReal (ψ i) ξ := by
  have hint : ∀ i ∈ s, Integrable fun x => ((fderiv ℝ (fderiv ℝ (ψ i)) x (u i) (v i) : ℝ) : ℂ) :=
    fun i hi => (Complex.continuous_ofReal.comp (continuous_hessian_apply (hψ i hi) _ _))
      |>.integrable_of_hasCompactSupport
      ((hasCompactSupport_hessian_apply (hψc i hi) _ _).comp_left (g := Complex.ofReal) (by simp))
  have := fourier_finset_sum s (fun i => (c i : ℂ))
    (fun i x => ((fderiv ℝ (fderiv ℝ (ψ i)) x (u i) (v i) : ℝ) : ℂ)) hint ξ
  push_cast at this ⊢
  rw [this]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [fourier_hessian_apply (hψ i hi) (hψc i hi)]
  push_cast
  ring

/-- Square integral of a real linear combination of second derivatives of compactly supported
`C²` functions, through the Fourier transform. -/
theorem integral_sum_hessian_sq (hψ : ∀ i ∈ s, ContDiff ℝ 2 (ψ i))
    (hψc : ∀ i ∈ s, HasCompactSupport (ψ i)) :
    ∫ x, (∑ i ∈ s, c i * fderiv ℝ (fderiv ℝ (ψ i)) x (u i) (v i)) ^ 2 =
      ∫ ξ, ‖∑ i ∈ s, ((c i * -(4 * Real.pi ^ 2 * ⟪u i, ξ⟫ * ⟪v i, ξ⟫) : ℝ) : ℂ) *
        fourierReal (ψ i) ξ‖ ^ 2 := by
  rw [integral_sq_eq_integral_norm_sq_fourier (continuous_sum_hessian s c u v ψ hψ)
    (hasCompactSupport_sum_hessian s c u v ψ hψc)]
  simp_rw [fourier_sum_hessian s c u v ψ hψ hψc]

/-- The Fourier-side integrand of `integral_sum_hessian_sq` is integrable. -/
theorem integrable_sum_hessian_multiplier_sq (hψ : ∀ i ∈ s, ContDiff ℝ 2 (ψ i))
    (hψc : ∀ i ∈ s, HasCompactSupport (ψ i)) :
    Integrable fun ξ => ‖∑ i ∈ s, ((c i * -(4 * Real.pi ^ 2 * ⟪u i, ξ⟫ * ⟪v i, ξ⟫) : ℝ) : ℂ) *
        fourierReal (ψ i) ξ‖ ^ 2 := by
  have hc := Complex.continuous_ofReal.comp (continuous_sum_hessian s c u v ψ hψ)
  have hcs := (hasCompactSupport_sum_hessian s c u v ψ hψc).comp_left
    (g := Complex.ofReal) (by simp)
  have hm := memLp_fourier (hc.integrable_of_hasCompactSupport hcs)
    (hc.memLp_of_hasCompactSupport hcs)
  refine (hm.integrable_norm_pow (p := 2) (by norm_num)).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Function.comp_def]
  rw [fourier_sum_hessian s c u v ψ hψ hψc]

end Combination

/-- The square integral of one second derivative, through the Fourier transform. -/
theorem integral_hessian_sq {ψ : V → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (u v : V) :
    ∫ x, (fderiv ℝ (fderiv ℝ ψ) x u v) ^ 2 =
      ∫ ξ, (4 * Real.pi ^ 2 * ⟪u, ξ⟫ * ⟪v, ξ⟫) ^ 2 * ‖fourierReal ψ ξ‖ ^ 2 := by
  have := integral_sum_hessian_sq {()} (fun _ => 1) (fun _ => u) (fun _ => v) (fun _ => ψ)
    (fun _ _ => hψ) (fun _ _ => hψc)
  simp only [Finset.sum_singleton, one_mul] at this
  rw [this]
  congr 1
  funext ξ
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]

/-- The function `ξ ↦ (4π² ⟪u,ξ⟫⟪v,ξ⟫)² |ψ̂(ξ)|²` is integrable. -/
theorem integrable_hessian_multiplier_sq {ψ : V → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (u v : V) :
    Integrable fun ξ => (4 * Real.pi ^ 2 * ⟪u, ξ⟫ * ⟪v, ξ⟫) ^ 2 * ‖fourierReal ψ ξ‖ ^ 2 := by
  have hc := Complex.continuous_ofReal.comp (continuous_hessian_apply hψ u v)
  have hcs := (hasCompactSupport_hessian_apply hψc u v).comp_left (g := Complex.ofReal) (by simp)
  have hm := memLp_fourier (hc.integrable_of_hasCompactSupport hcs)
    (hc.memLp_of_hasCompactSupport hcs)
  refine (hm.integrable_norm_pow (p := 2) (by norm_num)).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Function.comp_def]
  rw [fourier_hessian_apply hψ hψc, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, neg_sq]

/-- **Test (a).** For a real compactly supported `C²` function, the sum over an orthonormal basis
of the square integrals of all second derivatives equals the square integral of the Laplacian.
Classical; see Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*,
equation (9.29). -/
theorem sum_integral_hessian_sq_eq_integral_laplacian_sq {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) {ψ : V → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) :
    ∑ a, ∑ b, ∫ x, (fderiv ℝ (fderiv ℝ ψ) x (e a) (e b)) ^ 2 =
      ∫ x, (∑ a, fderiv ℝ (fderiv ℝ ψ) x (e a) (e a)) ^ 2 := by
  have hL := integral_sum_hessian_sq Finset.univ (fun _ => 1) e e (fun _ => ψ)
    (fun _ _ => hψ) (fun _ _ => hψc)
  simp only [one_mul] at hL
  rw [hL]
  simp_rw [integral_hessian_sq hψ hψc]
  have h1 : ∀ a, ∑ b, ∫ ξ, (4 * Real.pi ^ 2 * ⟪e a, ξ⟫ * ⟪e b, ξ⟫) ^ 2 * ‖fourierReal ψ ξ‖ ^ 2 =
      ∫ ξ, ∑ b, (4 * Real.pi ^ 2 * ⟪e a, ξ⟫ * ⟪e b, ξ⟫) ^ 2 * ‖fourierReal ψ ξ‖ ^ 2 :=
    fun a => (integral_finsetSum _ fun b _ =>
      integrable_hessian_multiplier_sq hψ hψc (e a) (e b)).symm
  simp_rw [h1]
  rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_hessian_multiplier_sq hψ hψc (e a) (e b)]
  congr 1
  funext ξ
  have hsq : ∀ y : ι → ℝ, (∑ a, -y a) ^ 2 = ∑ a, ∑ b, y a * y b := by
    intro y
    rw [Finset.sum_neg_distrib, neg_sq, sq, Finset.sum_mul_sum]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, hsq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Test (b).** For a real compactly supported `C²` function and any two directions, the square
integral of the mixed second derivative is at most half the sum of those of the two pure second
derivatives. In two variables this bounds the whole Hessian by the two pure second derivatives,
an operator whose symbol `(ξ₁², ξ₂²)` is injective but which does not contain the mixed
derivative. -/
theorem integral_mixed_sq_le {ψ : V → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (u v : V) :
    ∫ x, (fderiv ℝ (fderiv ℝ ψ) x u v) ^ 2 ≤
      ((∫ x, (fderiv ℝ (fderiv ℝ ψ) x u u) ^ 2) + ∫ x, (fderiv ℝ (fderiv ℝ ψ) x v v) ^ 2) / 2 := by
  have hA := integral_hessian_sq hψ hψc u u
  have hB := integral_hessian_sq hψ hψc v v
  have hC := integral_hessian_sq hψ hψc u v
  have hI : ∫ ξ, (4 * Real.pi ^ 2 * ⟪u, ξ⟫ * ⟪v, ξ⟫) ^ 2 * ‖fourierReal ψ ξ‖ ^ 2 ≤
      ((∫ ξ, (4 * Real.pi ^ 2 * ⟪u, ξ⟫ * ⟪u, ξ⟫) ^ 2 * ‖fourierReal ψ ξ‖ ^ 2) +
        ∫ ξ, (4 * Real.pi ^ 2 * ⟪v, ξ⟫ * ⟪v, ξ⟫) ^ 2 * ‖fourierReal ψ ξ‖ ^ 2) / 2 := by
    rw [← integral_add (integrable_hessian_multiplier_sq hψ hψc u u)
      (integrable_hessian_multiplier_sq hψ hψc v v), ← integral_div]
    refine integral_mono (integrable_hessian_multiplier_sq hψ hψc u v)
      (((integrable_hessian_multiplier_sq hψ hψc u u).add
        (integrable_hessian_multiplier_sq hψ hψc v v)).div_const 2) fun ξ => ?_
    have h0 : 0 ≤ ‖fourierReal ψ ξ‖ ^ 2 := by positivity
    have key : (4 * Real.pi ^ 2 * ⟪u, ξ⟫ * ⟪v, ξ⟫) ^ 2 ≤
        ((4 * Real.pi ^ 2 * ⟪u, ξ⟫ * ⟪u, ξ⟫) ^ 2 +
          (4 * Real.pi ^ 2 * ⟪v, ξ⟫ * ⟪v, ξ⟫) ^ 2) / 2 := by
      nlinarith [sq_nonneg (4 * Real.pi ^ 2 * (⟪u, ξ⟫ ^ 2 - ⟪v, ξ⟫ ^ 2)),
        sq_nonneg (Real.pi)]
    nlinarith [mul_le_mul_of_nonneg_right key h0]
  linarith

end ProjectiveFaces.Plancherel
