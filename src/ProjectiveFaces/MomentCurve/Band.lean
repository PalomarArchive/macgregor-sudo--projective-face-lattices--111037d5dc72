module

public import ProjectiveFaces.MomentCurve.Family

/-!
# The trigonometric moment curve: the support family is an embedded smooth surface

Write `x = e^{ia}`, `y = e^{ib}`. In complex coordinates the linear part of `Phi a b` is
`(-(x + y)/D, x y/(2D))` with `D = 1 + cos(a - b)/2`. The rational functions
`S₁ = -conj A/(2 conj B)` and `S₂ = (2/conj B - S₁²)/2` of the two complex coordinates `A, B` of
a functional recover `x + y` and `x y` (the paper compares `Q/c₂` with `(z² - σ₁z + σ₂)²`). The
roots of `z² - S₁ z + S₂` are simple and depend smoothly on `(S₁, S₂)` through a local branch of
the square root, and an angle chart recovers `(a, b)`. So `Phi` has a smooth left inverse near
every pair of distinct points, and the family `E` is an embedded smooth surface. The curve itself
is an embedded smooth closed curve.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.MomentCurve

open ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.DiscProduct Set
open Complex
open scoped ContDiff ComplexConjugate

/-- First complex coordinate of a functional. -/
def zA (e : ℝ × U 4) : ℂ := cpt (e.2 0) (e.2 1)

/-- Second complex coordinate of a functional. -/
def zB (e : ℝ × U 4) : ℂ := cpt (e.2 2) (e.2 3)

/-- Recovers `x + y`. -/
def S1 (e : ℝ × U 4) : ℂ := -conj (zA e) / (2 * conj (zB e))

/-- Recovers `x y`. -/
def S2 (e : ℝ × U 4) : ℂ := (2 / conj (zB e) - S1 e ^ 2) / 2

/-- The principal square root `exp (log w / 2)`. -/
def csqrt (w : ℂ) : ℂ := exp (log w / 2)

/-- A branch of `√(S₁² - 4 S₂)` near the base value `δ`. -/
def sroot (δ : ℂ) (e : ℝ × U 4) : ℂ := δ * csqrt ((S1 e ^ 2 - 4 * S2 e) / δ ^ 2)

def root1 (δ : ℂ) (e : ℝ × U 4) : ℂ := (S1 e + sroot δ e) / 2
def root2 (δ : ℂ) (e : ℝ × U 4) : ℂ := (S1 e - sroot δ e) / 2

/-! ### Square roots -/

theorem csqrt_sq {w : ℂ} (hw : w ≠ 0) : csqrt w ^ 2 = w := by
  rw [csqrt, sq, ← Complex.exp_add, add_halves, exp_log hw]

theorem csqrt_re_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < (csqrt w).re := by
  rw [csqrt, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have := neg_pi_lt_arg w; simp [log_im]; linarith
  · have h1 := arg_le_pi w; have h2 := (mem_slitPlane_iff_arg.1 hw).1
    have := lt_of_le_of_ne h1 h2; simp [log_im]; linarith

theorem contDiffOn_csqrt {n : WithTop ℕ∞} : ContDiffOn ℝ n csqrt slitPlane := by
  intro w hw
  apply ContDiffAt.contDiffWithinAt
  have h1 : ContDiffAt ℂ n (fun w => exp (log w / 2)) w :=
    contDiff_exp.contDiffAt.comp w ((contDiffAt_log hw).div_const 2)
  exact h1.restrict_scalars ℝ

theorem sq_mem_slitPlane {w : ℂ} (hw : 0 < w.re) : w ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases h : w.im = 0
  · left; simp [sq, h]; positivity
  · right; simp only [sq, mul_im]; intro h'
    have : w.re * w.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact h h1

/-- With `Re w > 0`, the principal root of `w²` is `w`. -/
theorem csqrt_sq_eq {w : ℂ} (hw : 0 < w.re) : csqrt (w ^ 2) = w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have h2 := csqrt_sq (pow_ne_zero 2 hw0)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exact h
  · have := csqrt_re_pos (sq_mem_slitPlane hw); rw [h] at this; simp at this; linarith

/-! ### The coordinates of `Phi` -/

theorem exp_I_ne (a : ℝ) : exp ((a : ℂ) * I) ≠ 0 := exp_ne_zero _

theorem conj_exp_I (a : ℝ) : conj (exp ((a : ℂ) * I)) = (exp ((a : ℂ) * I))⁻¹ := by
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_neg]; ring_nf

theorem exp_add_I (a b : ℝ) :
    exp (((a + b : ℝ) : ℂ) * I) = exp ((a : ℂ) * I) * exp ((b : ℂ) * I) := by
  rw [← Complex.exp_add]; push_cast; ring_nf

theorem den_complex (a b : ℝ) :
    ((den a b : ℝ) : ℂ) = 1 + (exp ((a : ℂ) * I) / exp ((b : ℂ) * I) +
      exp ((b : ℂ) * I) / exp ((a : ℂ) * I)) / 4 := by
  rw [den, ofReal_add, ofReal_div, ofReal_cos, Complex.cos, ← Complex.exp_sub, ← Complex.exp_sub]
  push_cast; ring_nf

theorem cpt_add (x y x' y' : ℝ) : cpt x y + cpt x' y' = cpt (x + x') (y + y') := by
  apply Complex.ext <;> simp [cpt]

theorem ofReal_mul_cpt (r x y : ℝ) : (r : ℂ) * cpt x y = cpt (r * x) (r * y) := by
  apply Complex.ext <;> simp [cpt]

theorem Phi_snd (a b : ℝ) (i : Fin 4) : (Phi a b).2 i = (den a b)⁻¹ * numLin a b i := rfl

theorem zA_Phi (a b : ℝ) :
    zA (Phi a b) = -((den a b : ℝ) : ℂ)⁻¹ * (exp ((a : ℂ) * I) + exp ((b : ℂ) * I)) := by
  rw [← cpt_exp, ← cpt_exp, cpt_add, show -((den a b : ℝ) : ℂ)⁻¹ = ((-(den a b)⁻¹ : ℝ) : ℂ) by
    push_cast; ring, ofReal_mul_cpt, zA, Phi_snd, Phi_snd]
  congr 1 <;> simp [numLin] <;> ring

theorem zB_Phi (a b : ℝ) :
    zB (Phi a b) = ((den a b : ℝ) : ℂ)⁻¹ * (exp ((a : ℂ) * I) * exp ((b : ℂ) * I)) / 2 := by
  rw [← exp_add_I, ← cpt_exp, mul_div_assoc, show cpt (Real.cos (a + b)) (Real.sin (a + b)) / 2 =
    ((1 / 2 : ℝ) : ℂ) * cpt (Real.cos (a + b)) (Real.sin (a + b)) by push_cast; ring,
    ofReal_mul_cpt, ← ofReal_inv, ofReal_mul_cpt, zB, Phi_snd, Phi_snd]
  congr 1 <;> simp [numLin] <;> (try ring_nf) <;> simp

theorem field_alg {x y d : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hd0 : d ≠ 0)
    (hd : d = 1 + (x / y + y / x) / 4) :
    -(-d⁻¹ * (x⁻¹ + y⁻¹)) / (2 * (d⁻¹ * (x⁻¹ * y⁻¹) / 2)) = x + y ∧
      (2 / (d⁻¹ * (x⁻¹ * y⁻¹) / 2) - (x + y) ^ 2) / 2 = x * y := by
  constructor
  · field_simp; ring
  · subst hd; field_simp; ring

theorem S_Phi (a b : ℝ) :
    S1 (Phi a b) = exp ((a : ℂ) * I) + exp ((b : ℂ) * I) ∧
      S2 (Phi a b) = exp ((a : ℂ) * I) * exp ((b : ℂ) * I) := by
  set x := exp ((a : ℂ) * I); set y := exp ((b : ℂ) * I)
  have hd0 : ((den a b : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (den_pos a b).ne'
  have cA : conj (zA (Phi a b)) = -((den a b : ℝ) : ℂ)⁻¹ * (x⁻¹ + y⁻¹) := by
    rw [zA_Phi]; simp only [map_mul, map_neg, map_inv₀, conj_ofReal, map_add]
    rw [conj_exp_I, conj_exp_I]
  have cB : conj (zB (Phi a b)) = ((den a b : ℝ) : ℂ)⁻¹ * (x⁻¹ * y⁻¹) / 2 := by
    rw [zB_Phi]; simp only [map_mul, map_div₀, map_inv₀, conj_ofReal, map_ofNat]
    rw [conj_exp_I, conj_exp_I]
  have alg := field_alg (exp_I_ne a) (exp_I_ne b) hd0 (den_complex a b)
  have h1 : S1 (Phi a b) = x + y := by rw [S1, cA, cB]; exact alg.1
  exact ⟨h1, by rw [S2, h1, cB]; exact alg.2⟩

theorem disc_eq (x y δ : ℂ) : ((x + y) ^ 2 - 4 * (x * y)) / δ ^ 2 = ((x - y) / δ) ^ 2 := by
  rw [div_pow]; ring

theorem mul_div_self' {δ u : ℂ} (h : δ ≠ 0) : δ * (u / δ) = u := by field_simp

theorem mul_div_self'' {δ u : ℂ} (h : δ ≠ 0) : δ * u / δ = u := by field_simp

/-- When `S₁ = x + y` and `S₂ = x y` with `x ≠ y`, the two roots are `x` and `y` in some
order, and the branch has `Re ((root₁ - root₂)/δ) > 0`. -/
theorem roots_cases {e : ℝ × U 4} {δ x y : ℂ} (hδ : δ ≠ 0) (hxy : x - y ≠ 0)
    (hS1 : S1 e = x + y) (hS2 : S2 e = x * y)
    (hsl : (S1 e ^ 2 - 4 * S2 e) / δ ^ 2 ∈ slitPlane) :
    ((root1 δ e = x ∧ root2 δ e = y) ∨ (root1 δ e = y ∧ root2 δ e = x)) ∧
      0 < ((root1 δ e - root2 δ e) / δ).re := by
  have hdisc : (S1 e ^ 2 - 4 * S2 e) / δ ^ 2 = ((x - y) / δ) ^ 2 := by
    rw [hS1, hS2]; exact disc_eq x y δ
  have hs : sroot δ e = δ * csqrt (((x - y) / δ) ^ 2) := by rw [sroot, hdisc]
  have hrpos : 0 < (csqrt (((x - y) / δ) ^ 2)).re := by rw [← hdisc]; exact csqrt_re_pos hsl
  have hrsq := csqrt_sq (pow_ne_zero 2 (div_ne_zero hxy hδ))
  have hdiff : (root1 δ e - root2 δ e) / δ = csqrt (((x - y) / δ) ^ 2) := by
    rw [root1, root2, hs, show ∀ u v : ℂ, (u + v) / 2 - (u - v) / 2 = v from fun u v => by ring,
      mul_div_self'' hδ]
  refine ⟨?_, by rw [hdiff]; exact hrpos⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hrsq with h | h
  · left; rw [root1, root2, hs, h, mul_div_self' hδ, hS1]; constructor <;> ring
  · right; rw [root1, root2, hs, h, mul_neg, mul_div_self' hδ, hS1]; constructor <;> ring

/-- On `Phi a b`, with `w = (x - y)/δ` of positive real part, the two roots are `x` and `y`. -/
theorem roots_Phi {a b : ℝ} {δ : ℂ} (hδ : δ ≠ 0)
    (hw : 0 < ((exp ((a : ℂ) * I) - exp ((b : ℂ) * I)) / δ).re) :
    root1 δ (Phi a b) = exp ((a : ℂ) * I) ∧ root2 δ (Phi a b) = exp ((b : ℂ) * I) ∧
      (S1 (Phi a b) ^ 2 - 4 * S2 (Phi a b)) / δ ^ 2 ∈ slitPlane := by
  obtain ⟨h1, h2⟩ := S_Phi a b
  have hdisc : (S1 (Phi a b) ^ 2 - 4 * S2 (Phi a b)) / δ ^ 2 =
      ((exp ((a : ℂ) * I) - exp ((b : ℂ) * I)) / δ) ^ 2 := by
    rw [h1, h2]; exact disc_eq _ _ _
  have hs : sroot δ (Phi a b) = exp ((a : ℂ) * I) - exp ((b : ℂ) * I) := by
    rw [sroot, hdisc, csqrt_sq_eq hw, mul_div_self' hδ]
  refine ⟨?_, ?_, by rw [hdisc]; exact sq_mem_slitPlane hw⟩
  · rw [root1, hs, h1]; ring
  · rw [root2, hs, h1]; ring

/-! ### Smoothness of the left inverse -/

theorem contDiff_zA {n : WithTop ℕ∞} : ContDiff ℝ n zA :=
  contDiff_cpt ((contDiff_coord 0).comp contDiff_snd) ((contDiff_coord 1).comp contDiff_snd)

theorem contDiff_zB {n : WithTop ℕ∞} : ContDiff ℝ n zB :=
  contDiff_cpt ((contDiff_coord 2).comp contDiff_snd) ((contDiff_coord 3).comp contDiff_snd)

/-- The open set where `B ≠ 0`. -/
def domB : Set (ℝ × U 4) := {e | zB e ≠ 0}

theorem isOpen_domB : IsOpen domB := isOpen_ne_fun (contDiff_zB (n := 0)).continuous continuous_const

theorem cinv {n : WithTop ℕ∞} {s : Set (ℝ × U 4)} {f : ℝ × U 4 → ℂ}
    (hf : ContDiffOn ℝ n f s) (h : ∀ x ∈ s, f x ≠ 0) : ContDiffOn ℝ n (fun x => (f x)⁻¹) s :=
  fun x hx => ((contDiffAt_inv ℂ (h x hx)).restrict_scalars ℝ).comp_contDiffWithinAt x (hf x hx)

/-- The open set where the discriminant lies in the slit plane. -/
def domD (δ : ℂ) : Set (ℝ × U 4) := {e | e ∈ domB ∧ (S1 e ^ 2 - 4 * S2 e) / δ ^ 2 ∈ slitPlane}

theorem contDiffOn_S {n : WithTop ℕ∞} : ContDiffOn ℝ n S1 domB ∧ ContDiffOn ℝ n S2 domB := by
  have cA : ContDiff ℝ n fun e => conj (zA e) := conjCLE.contDiff.comp contDiff_zA
  have cB : ContDiff ℝ n fun e => conj (zB e) := conjCLE.contDiff.comp contDiff_zB
  have hB : ∀ e ∈ domB, conj (zB e) ≠ 0 := fun e he => (map_ne_zero _).2 he
  have h1 : ContDiffOn ℝ n S1 domB := by
    have : S1 = fun e => -conj (zA e) * (2 * conj (zB e))⁻¹ := by
      funext e; rw [S1, div_eq_mul_inv]
    rw [this]
    exact cA.neg.contDiffOn.mul (cinv (contDiff_const.mul cB).contDiffOn
      fun e he => mul_ne_zero two_ne_zero (hB e he))
  refine ⟨h1, ?_⟩
  have : S2 = fun e => (2 * (conj (zB e))⁻¹ - S1 e ^ 2) / 2 := by
    funext e; rw [S2, div_eq_mul_inv 2]
  rw [this]
  exact ((contDiffOn_const.mul (cinv cB.contDiffOn hB)).sub (h1.pow 2)).div_const 2

/-- The open set on which the left inverse is defined. -/
def domPsi (δ : ℂ) (a₀ b₀ : ℝ) : Set (ℝ × U 4) :=
  domD δ ∩ root1 δ ⁻¹' angleDom a₀ ∩ root2 δ ⁻¹' angleDom b₀

/-- The left inverse. -/
def psi (δ : ℂ) (a₀ b₀ : ℝ) (e : ℝ × U 4) : ℝ × ℝ :=
  (angleAt a₀ (root1 δ e), angleAt b₀ (root2 δ e))

theorem contDiffOn_roots {n : WithTop ℕ∞} (δ : ℂ) :
    ContDiffOn ℝ n (root1 δ) (domD δ) ∧
    ContDiffOn ℝ n (root2 δ) (domD δ) := by
  obtain ⟨h1, h2⟩ := contDiffOn_S (n := n)
  have hD : ContDiffOn ℝ n (fun e => (S1 e ^ 2 - 4 * S2 e) / δ ^ 2)
      (domD δ) :=
    ((h1.pow 2).sub (contDiffOn_const.mul h2)).div_const _ |>.mono fun e he => he.1
  have hs : ContDiffOn ℝ n (sroot δ)
      (domD δ) :=
    contDiffOn_const.mul (contDiffOn_csqrt.comp hD fun e he => he.2)
  have h1' : ContDiffOn ℝ n S1 (domD δ) := h1.mono fun e he => he.1
  exact ⟨(h1'.add hs).div_const 2, (h1'.sub hs).div_const 2⟩

theorem isOpen_domPsi (δ : ℂ) (a₀ b₀ : ℝ) : IsOpen (domPsi δ a₀ b₀) := by
  obtain ⟨h1, h2⟩ := contDiffOn_S (n := 0)
  have hD : ContinuousOn (fun e => (S1 e ^ 2 - 4 * S2 e) / δ ^ 2) domB :=
    (((h1.pow 2).sub (contDiffOn_const.mul h2)).div_const _).continuousOn
  have o1 : IsOpen (domD δ) := by
    exact hD.isOpen_inter_preimage isOpen_domB isOpen_slitPlane
  obtain ⟨r1, r2⟩ := contDiffOn_roots (n := 0) δ
  have o2 := r1.continuousOn.isOpen_inter_preimage o1 (isOpen_angleDom a₀)
  have o3 := (r2.continuousOn.mono inter_subset_left).isOpen_inter_preimage o2
    (isOpen_angleDom b₀)
  exact o3

theorem contDiffOn_psi (δ : ℂ) (a₀ b₀ : ℝ) : ContDiffOn ℝ ∞ (psi δ a₀ b₀) (domPsi δ a₀ b₀) := by
  obtain ⟨r1, r2⟩ := contDiffOn_roots (n := ∞) δ
  refine ContDiffOn.prodMk ?_ ?_
  · exact (contDiffOn_angleAt a₀).comp (r1.mono fun e he => he.1.1) fun e he => he.1.2
  · exact (contDiffOn_angleAt b₀).comp (r2.mono fun e he => he.1.1) fun e he => he.2

/-! ### The local graphs -/

theorem contDiff_Phi : ContDiff ℝ ∞ fun s : ℝ × ℝ => Phi s.1 s.2 := by
  have hd : ContDiff ℝ ∞ fun s : ℝ × ℝ => den s.1 s.2 := by unfold den; fun_prop
  have hdi : ContDiff ℝ ∞ fun s : ℝ × ℝ => (den s.1 s.2)⁻¹ :=
    hd.inv fun s => (den_pos s.1 s.2).ne'
  refine contDiff_const.prodMk (hdi.smul ?_)
  exact contDiff_vec4 (f₀ := fun s : ℝ × ℝ => -(Real.cos s.1 + Real.cos s.2))
    (f₁ := fun s : ℝ × ℝ => -(Real.sin s.1 + Real.sin s.2))
    (f₂ := fun s : ℝ × ℝ => Real.cos (s.1 + s.2) / 2)
    (f₃ := fun s : ℝ × ℝ => Real.sin (s.1 + s.2) / 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem gam_eq_iff_exp {a b : ℝ} : gam a = gam b ↔ exp ((a : ℂ) * I) = exp ((b : ℂ) * I) := by
  rw [gam_eq_iff, ← cpt_exp, ← cpt_exp]; simp [cpt, Complex.mk.injEq]

theorem norm_exp_I (a : ℝ) : ‖exp ((a : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I a

/-- The parameter domain of the local graph near `(a₀, b₀)`. -/
def parV (δ : ℂ) (a₀ b₀ : ℝ) : Set (ℝ × ℝ) :=
  Prod.fst ⁻¹' Ioo (a₀ - Real.pi) (a₀ + Real.pi) ∩ Prod.snd ⁻¹' Ioo (b₀ - Real.pi) (b₀ + Real.pi) ∩
    {s | 0 < ((exp ((s.1 : ℂ) * I) - exp ((s.2 : ℂ) * I)) / δ).re}

theorem mem_parV {δ : ℂ} {a₀ b₀ a b : ℝ} : (a, b) ∈ parV δ a₀ b₀ ↔
    a ∈ Ioo (a₀ - Real.pi) (a₀ + Real.pi) ∧ b ∈ Ioo (b₀ - Real.pi) (b₀ + Real.pi) ∧
      0 < ((exp ((a : ℂ) * I) - exp ((b : ℂ) * I)) / δ).re := by
  simp only [parV, mem_inter_iff, mem_preimage, mem_ofPred_eq, and_assoc]

theorem isOpen_parV (δ : ℂ) (a₀ b₀ : ℝ) : IsOpen (parV δ a₀ b₀) := by
  have c : Continuous fun s : ℝ × ℝ =>
      ((exp ((s.1 : ℂ) * I) - exp ((s.2 : ℂ) * I)) / δ).re := by fun_prop
  exact ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)).inter
    (isOpen_lt continuous_const c)

theorem zB_Phi_ne (a b : ℝ) : zB (Phi a b) ≠ 0 := by
  rw [zB_Phi]
  exact div_ne_zero (mul_ne_zero (inv_ne_zero (ofReal_ne_zero.2 (den_pos a b).ne'))
    (mul_ne_zero (exp_I_ne a) (exp_I_ne b))) two_ne_zero

theorem maps_parV {δ : ℂ} (hδ0 : δ ≠ 0) (a₀ b₀ : ℝ) :
    MapsTo (fun s : ℝ × ℝ => Phi s.1 s.2) (parV δ a₀ b₀) (domPsi δ a₀ b₀) := by
  rintro ⟨a, b⟩ hs
  obtain ⟨ha, hb, hw⟩ := mem_parV.1 hs
  obtain ⟨r1, r2, hsl⟩ := roots_Phi hδ0 hw
  exact ⟨⟨⟨zB_Phi_ne a b, hsl⟩, show root1 δ (Phi a b) ∈ angleDom a₀ by
    rw [r1]; exact exp_mem_angleDom ha⟩, show root2 δ (Phi a b) ∈ angleDom b₀ by
    rw [r2]; exact exp_mem_angleDom hb⟩

theorem left_parV {δ : ℂ} (hδ0 : δ ≠ 0) (a₀ b₀ : ℝ) :
    ∀ s ∈ parV δ a₀ b₀, psi δ a₀ b₀ (Phi s.1 s.2) = s := by
  rintro ⟨a, b⟩ hs
  obtain ⟨ha, hb, hw⟩ := mem_parV.1 hs
  obtain ⟨r1, r2, -⟩ := roots_Phi hδ0 hw
  simp only [psi, r1, r2, angleAt_exp ha, angleAt_exp hb]

theorem Phi_mem_domPsi_image {δ : ℂ} (hδ0 : δ ≠ 0) (a₀ b₀ a' b' : ℝ) (hab' : gam a' ≠ gam b')
    (heO : Phi a' b' ∈ domPsi δ a₀ b₀) :
    Phi a' b' ∈ (fun s : ℝ × ℝ => Phi s.1 s.2) '' parV δ a₀ b₀ := by
  obtain ⟨⟨⟨-, hsl⟩, h1⟩, h2⟩ := heO
  obtain ⟨hS1, hS2⟩ := S_Phi a' b'
  have hxy : exp ((a' : ℂ) * I) - exp ((b' : ℂ) * I) ≠ 0 :=
    sub_ne_zero.2 fun h => hab' (gam_eq_iff_exp.2 h)
  obtain ⟨hroots, hpos⟩ := roots_cases hδ0 hxy hS1 hS2 hsl
  have hn1 : ‖root1 δ (Phi a' b')‖ = 1 := by
    rcases hroots with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> exact norm_exp_I _
  have hn2 : ‖root2 δ (Phi a' b')‖ = 1 := by
    rcases hroots with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> exact norm_exp_I _
  have ea := exp_angleAt a₀ hn1
  have eb := exp_angleAt b₀ hn2
  refine ⟨(angleAt a₀ (root1 δ (Phi a' b')), angleAt b₀ (root2 δ (Phi a' b'))),
    mem_parV.2 ⟨angleAt_mem h1, angleAt_mem h2, by rw [ea, eb]; exact hpos⟩, ?_⟩
  show Phi (angleAt a₀ (root1 δ (Phi a' b'))) (angleAt b₀ (root2 δ (Phi a' b'))) = Phi a' b'
  rcases hroots with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact Phi_congr (gam_eq_iff_exp.2 (ea.trans k1)) (gam_eq_iff_exp.2 (eb.trans k2))
  · exact (Phi_congr (gam_eq_iff_exp.2 (ea.trans k1)) (gam_eq_iff_exp.2 (eb.trans k2))).trans
      (Phi_symm b' a')

theorem image_parV {δ : ℂ} (hδ0 : δ ≠ 0) (a₀ b₀ : ℝ) :
    supportFamily curveHull 0 ∩ domPsi δ a₀ b₀ = (fun s : ℝ × ℝ => Phi s.1 s.2) '' parV δ a₀ b₀ := by
  rw [supportFamily_curve]
  refine Subset.antisymm ?_ ?_
  · rintro e ⟨⟨a', b', hab', rfl⟩, heO⟩
    exact Phi_mem_domPsi_image hδ0 a₀ b₀ a' b' hab' heO
  · rintro _ ⟨⟨a, b⟩, hs, rfl⟩
    refine ⟨⟨a, b, fun h => ?_, rfl⟩, maps_parV hδ0 a₀ b₀ hs⟩
    have hw := (mem_parV.1 hs).2.2
    rw [gam_eq_iff_exp.1 h, sub_self, zero_div, zero_re] at hw
    exact lt_irrefl _ hw

/-- **The support family of the moment curve is an embedded smooth surface.** -/
theorem curve_family_embedded : Embedded ∞ (supportFamily curveHull 0) 2 := by
  intro e he
  rw [supportFamily_curve] at he
  obtain ⟨a₀, b₀, hab₀, rfl⟩ := he
  have hδ0 : exp ((a₀ : ℂ) * I) - exp ((b₀ : ℂ) * I) ≠ 0 :=
    sub_ne_zero.2 fun h => hab₀ (gam_eq_iff_exp.2 h)
  have hmem : (a₀, b₀) ∈ parV (exp ((a₀ : ℂ) * I) - exp ((b₀ : ℂ) * I)) a₀ b₀ := by
    refine mem_parV.2 ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [div_self hδ0]; simp
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  exact Atlas.graphOfParam (φ := fun s : ℝ × ℝ => Phi s.1 s.2) (a := (a₀, b₀)) (by simp) hfin
    (isOpen_parV _ a₀ b₀) (isOpen_domPsi _ a₀ b₀)
    contDiff_Phi.contDiffOn (contDiffOn_psi _ a₀ b₀) (maps_parV hδ0 a₀ b₀) (left_parV hδ0 a₀ b₀)
    (image_parV hδ0 a₀ b₀) hmem

/-! ### The curve of extreme points -/

/-- **The curve is an embedded smooth closed curve.** -/
theorem curve_embedded : Embedded ∞ (range gam) 1 := by
  rintro _ ⟨a, rfl⟩
  let V : Set ℝ := Ioo (a - Real.pi) (a + Real.pi)
  have hc : ContDiff ℝ ∞ fun v : U 4 => cpt (v 0) (v 1) :=
    contDiff_cpt (contDiff_coord 0) (contDiff_coord 1)
  let O : Set (U 4) := {v | cpt (v 0) (v 1) ∈ angleDom a}
  have hO : IsOpen O := (isOpen_angleDom a).preimage hc.continuous
  have hψ : ContDiffOn ℝ ∞ (fun v : U 4 => angleAt a (cpt (v 0) (v 1))) O :=
    (contDiffOn_angleAt a).comp hc.contDiffOn fun _ h => h
  have hgam : ContDiff ℝ ∞ gam := by
    unfold gam; exact contDiff_vec4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hmaps : MapsTo gam V O := fun t ht => by
    show cpt (Real.cos t) (Real.sin t) ∈ angleDom a
    rw [cpt_exp]; exact exp_mem_angleDom ht
  have hleft : ∀ t ∈ V, angleAt a (cpt (gam t 0) (gam t 1)) = t := fun t ht => by
    show angleAt a (cpt (Real.cos t) (Real.sin t)) = t
    rw [cpt_exp, angleAt_exp ht]
  have himg : range gam ∩ O = gam '' V := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, rfl⟩, hO'⟩
      have hO'' : cpt (Real.cos t) (Real.sin t) ∈ angleDom a := hO'
      refine ⟨angleAt a (cpt (Real.cos t) (Real.sin t)), angleAt_mem hO'', ?_⟩
      obtain ⟨c0, c1⟩ := circle_angle a (Real.cos_sq_add_sin_sq t)
      exact gam_eq_iff.2 ⟨c0, c1⟩
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨⟨t, rfl⟩, hmaps ht⟩
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  exact Atlas.graphOfParam (by simp) hfin isOpen_Ioo hO hgam.contDiffOn hψ hmaps hleft himg
    (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : a ∈ V)

end ProjectiveFaces.MomentCurve
