module

public import ProjectiveFaces.Canonical.Local
public import ProjectiveFaces.Atlas.GraphParam
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth angle charts on the unit circle

For a real number `a`, the map `angleAt a z = a + arg (e^{-ia} z)` is a smooth left inverse of
`t ↦ e^{it}` on the open interval `(a - π, a + π)`, defined and smooth on the open set of `z`
with `e^{-ia} z` off the closed negative real half-line. These charts give the local graphs of
the circles, tori and curves in the examples of this module and of the curve example.

Reference: the principal branch of the complex logarithm, e.g. L. V. Ahlfors, *Complex analysis*,
3rd ed., Chapter 3, §2.4.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.DiscProduct

open Complex Set

/-- The angle chart centred at `a`. -/
def angleAt (a : ℝ) (z : ℂ) : ℝ := a + arg (exp (-(a : ℂ) * I) * z)

/-- Its domain: `e^{-ia} z` lies off the closed negative real half-line. -/
def angleDom (a : ℝ) : Set ℂ := {z | exp (-(a : ℂ) * I) * z ∈ slitPlane}

theorem isOpen_angleDom (a : ℝ) : IsOpen (angleDom a) :=
  isOpen_slitPlane.preimage (continuous_const.mul continuous_id)

theorem zero_not_mem_angleDom (a : ℝ) : (0 : ℂ) ∉ angleDom a := by
  simp [angleDom, slitPlane]

theorem contDiffOn_angleAt (a : ℝ) {n : WithTop ℕ∞} : ContDiffOn ℝ n (angleAt a) (angleDom a) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have hlog : ContDiffAt ℝ n log (exp (-(a : ℂ) * I) * z) :=
    (contDiffAt_log hz).restrict_scalars ℝ
  have hmul : ContDiff ℝ n fun w : ℂ => exp (-(a : ℂ) * I) * w :=
    (contDiff_const.mul contDiff_id)
  have h1 : ContDiffAt ℝ n (fun w : ℂ => log (exp (-(a : ℂ) * I) * w)) z :=
    hlog.comp z hmul.contDiffAt
  have h2 : ContDiffAt ℝ n (fun w : ℂ => (log (exp (-(a : ℂ) * I) * w)).im) z :=
    imCLM.contDiff.contDiffAt.comp z h1
  have h3 : ContDiffAt ℝ n (fun w : ℂ => a + (log (exp (-(a : ℂ) * I) * w)).im) z :=
    contDiffAt_const.add h2
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp [angleAt, log_im]

theorem exp_shift (a t : ℝ) :
    exp (-(a : ℂ) * I) * exp ((t : ℂ) * I) = exp (((t - a : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_add, ofReal_sub]; ring_nf

theorem arg_exp_of_mem {θ : ℝ} (h : θ ∈ Ioo (-Real.pi) Real.pi) :
    arg (exp ((θ : ℂ) * I)) = θ := by
  rw [exp_mul_I]
  exact arg_cos_add_sin_mul_I ⟨h.1, h.2.le⟩

theorem angleAt_exp {a t : ℝ} (ht : t ∈ Ioo (a - Real.pi) (a + Real.pi)) :
    angleAt a (exp ((t : ℂ) * I)) = t := by
  have h : t - a ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [angleAt, exp_shift, arg_exp_of_mem h]; ring

theorem exp_mem_angleDom {a t : ℝ} (ht : t ∈ Ioo (a - Real.pi) (a + Real.pi)) :
    exp ((t : ℂ) * I) ∈ angleDom a := by
  have h : t - a ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  show _ ∈ slitPlane
  rw [exp_shift, mem_slitPlane_iff_arg, arg_exp_of_mem h]
  exact ⟨h.2.ne, exp_ne_zero _⟩

theorem angleAt_mem {a : ℝ} {z : ℂ} (hz : z ∈ angleDom a) :
    angleAt a z ∈ Ioo (a - Real.pi) (a + Real.pi) := by
  have h1 := neg_pi_lt_arg (exp (-(a : ℂ) * I) * z)
  have h2 := arg_le_pi (exp (-(a : ℂ) * I) * z)
  have h3 : arg (exp (-(a : ℂ) * I) * z) ≠ Real.pi := (mem_slitPlane_iff_arg.1 hz).1
  have h4 := lt_of_le_of_ne h2 h3
  exact ⟨by unfold angleAt; linarith, by unfold angleAt; linarith⟩

theorem exp_angleAt (a : ℝ) {z : ℂ} (hz1 : ‖z‖ = 1) :
    exp ((angleAt a z : ℂ) * I) = z := by
  set w := exp (-(a : ℂ) * I) * z with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_mul, hz1, mul_one, norm_exp]; simp
  have hwexp : exp ((arg w : ℂ) * I) = w := by
    have := norm_mul_exp_arg_mul_I w
    rw [hwn] at this; simpa using this
  have : exp ((angleAt a z : ℂ) * I) = exp ((a : ℂ) * I) * exp ((arg w : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; simp [angleAt, hw]; ring
  rw [this, hwexp, hw, ← mul_assoc, ← Complex.exp_add]
  simp

/-- The point `x + y i`. -/
def cpt (x y : ℝ) : ℂ := ⟨x, y⟩

theorem cpt_exp (t : ℝ) : cpt (Real.cos t) (Real.sin t) = exp ((t : ℂ) * I) := by
  apply Complex.ext <;> simp [cpt, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

theorem norm_cpt_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ‖cpt x y‖ = 1 := by
  simp only [cpt, Complex.norm_def, Complex.normSq_mk]
  rw [show x * x + y * y = 1 by nlinarith]; simp

/-- Every point of the unit circle is `e^{iθ}` with `θ` given by any angle chart. -/
theorem circle_angle (a : ℝ) {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    Real.cos (angleAt a (cpt x y)) = x ∧ Real.sin (angleAt a (cpt x y)) = y := by
  have he := exp_angleAt a (norm_cpt_eq_one h)
  rw [← cpt_exp] at he
  simp only [cpt, Complex.mk.injEq] at he
  exact he

/-- Every point of the unit circle lies in some angle chart, centred at its own angle. -/
theorem circle_exists {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ a : ℝ, Real.cos a = x ∧ Real.sin a = y := by
  obtain ⟨θ, hθ⟩ := (norm_eq_one_iff (cpt x y)).1 (norm_cpt_eq_one h)
  rw [← cpt_exp] at hθ
  simp only [cpt, Complex.mk.injEq] at hθ
  exact ⟨θ, hθ⟩

/-- Smoothness of `v ↦ f v + g v i` from that of the real and imaginary parts. -/
theorem contDiff_cpt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {f g : X → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun v => cpt (f v) (g v) := by
  have : (fun v => cpt (f v) (g v)) = fun v => equivRealProdCLM.symm (f v, g v) := by
    funext v; apply Complex.ext <;> simp [cpt]
  rw [this]
  exact equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)

theorem continuous_cpt {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun v => cpt (f v) (g v) := by
  have : (fun v => cpt (f v) (g v)) = fun v => equivRealProdCLM.symm (f v, g v) := by
    funext v; apply Complex.ext <;> simp [cpt]
  rw [this]
  exact equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

end ProjectiveFaces.DiscProduct
