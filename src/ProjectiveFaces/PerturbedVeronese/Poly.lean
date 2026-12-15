module

public import ProjectiveFaces.PerturbedVeronese.Cone
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Example 8.4: the quartic `G` and two linear-algebra lemmas

For an affine function `x ↦ a₀ + μ · x` on `ℝ⁵`, the function
`G(u) = |u|⁴ (a₀ + μ · Ŷ(u)) = a₀|u|⁴ + |u|² q_μ(u) + ε μ₄ u₀⁴` is a homogeneous quartic
polynomial (`q_μ` the quadratic form of `μ` on `uuᵀ`). Along a line, `G(w + τv)` has the
coefficients `G(w), g₁, g₂, g₃, g₄` written out below.

* `alg_pencil`: if `G` vanishes at a unit vector `w` to second order in every direction, the
  affine function is zero. This is the paper's computation of the `23` entry of the Hessian,
  `2A₂₃(1 + 8ε w₁⁴w₂w₃)`, with `|8ε w₁⁴w₂w₃| < 1`.
* `alg_support`: if `G` is critical at `a = (1,0,0)` and at `b = (1,t,t)`, `t ≠ 0`, `ε ≠ 0`, the
  affine function is zero (the determinant of the system is `−256 ε t⁶(2t² + 1)`).
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace ProjectiveFaces.PerturbedVeronese

open ProjectiveFacesTargets Filter

/-- The quadratic form `u ↦ μ · (u₀², u₁², u₀u₁, u₀u₂, u₁u₂)`. -/
def gq (μ : U 5) (u : U 3) : ℝ :=
  μ 0 * u 0 ^ 2 + μ 1 * u 1 ^ 2 + μ 2 * u 0 * u 1 + μ 3 * u 0 * u 2 + μ 4 * u 1 * u 2

/-- The polarization of `gq`. -/
def gb (μ : U 5) (w v : U 3) : ℝ :=
  μ 0 * w 0 * v 0 + μ 1 * w 1 * v 1 + μ 2 * (w 0 * v 1 + w 1 * v 0) / 2 +
    μ 3 * (w 0 * v 2 + w 2 * v 0) / 2 + μ 4 * (w 1 * v 2 + w 2 * v 1) / 2

/-- `G(u) = a₀|u|⁴ + |u|² q_μ(u) + ε μ₄ u₀⁴`. -/
def gpoly (ε a0 : ℝ) (μ : U 5) (u : U 3) : ℝ :=
  a0 * rr u ^ 2 + rr u * gq μ u + ε * μ 4 * u 0 ^ 4

/-- The coefficient of `τ` in `G(w + τv)`. -/
def g1 (ε a0 : ℝ) (μ : U 5) (w v : U 3) : ℝ :=
  4 * a0 * rr w * dot3 w v + 2 * rr w * gb μ w v + 2 * dot3 w v * gq μ w +
    4 * ε * μ 4 * w 0 ^ 3 * v 0

/-- The coefficient of `τ²` in `G(w + τv)`. -/
def g2 (ε a0 : ℝ) (μ : U 5) (w v : U 3) : ℝ :=
  a0 * (4 * dot3 w v ^ 2 + 2 * rr w * rr v) + rr w * gq μ v + 4 * dot3 w v * gb μ w v +
    rr v * gq μ w + 6 * ε * μ 4 * w 0 ^ 2 * v 0 ^ 2

/-- The coefficient of `τ³` in `G(w + τv)`. -/
def g3 (ε a0 : ℝ) (μ : U 5) (w v : U 3) : ℝ :=
  4 * a0 * dot3 w v * rr v + 2 * dot3 w v * gq μ v + 2 * rr v * gb μ w v +
    4 * ε * μ 4 * w 0 * v 0 ^ 3

/-- The coefficient of `τ⁴` in `G(w + τv)`. -/
def g4 (ε a0 : ℝ) (μ : U 5) (v : U 3) : ℝ :=
  a0 * rr v ^ 2 + rr v * gq μ v + ε * μ 4 * v 0 ^ 4

theorem gpoly_line (ε a0 : ℝ) (μ : U 5) (w v : U 3) (τ : ℝ) :
    gpoly ε a0 μ (w + τ • v) = gpoly ε a0 μ w + g1 ε a0 μ w v * τ + g2 ε a0 μ w v * τ ^ 2 +
      g3 ε a0 μ w v * τ ^ 3 + g4 ε a0 μ v * τ ^ 4 := by
  simp only [gpoly, g1, g2, g3, g4, gq, gb, rr, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `G(u) = |u|⁴ (a₀ + μ · Ŷ(u))`, for every `u` (both sides vanish at `0`). -/
theorem gpoly_eq (ε a0 : ℝ) (μ : U 5) (u : U 3) :
    gpoly ε a0 μ u = rr u ^ 2 * affEval (a0, μ) (yhat ε u) := by
  by_cases hu : u = 0
  · subst hu; simp [gpoly, rr]
  have hr := (rr_pos hu).ne'
  have e0 : yhat ε u 0 = u 0 ^ 2 / rr u := rfl
  have e1 : yhat ε u 1 = u 1 ^ 2 / rr u := rfl
  have e2 : yhat ε u 2 = u 0 * u 1 / rr u := rfl
  have e3 : yhat ε u 3 = u 0 * u 2 / rr u := rfl
  have e4 : yhat ε u 4 = u 1 * u 2 / rr u + ε * u 0 ^ 4 / rr u ^ 2 := rfl
  rw [affEval_five, e0, e1, e2, e3, e4]
  simp only [gpoly, gq]
  field_simp
  ring

/-! ### Quartic polynomials in one variable -/

/-- A quartic `c₁τ + c₂τ² + c₃τ³ + c₄τ⁴`, nonnegative everywhere, has `c₁ = 0`. -/
theorem quartic_min {c1 c2 c3 c4 : ℝ}
    (h : ∀ τ : ℝ, 0 ≤ c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3 + c4 * τ ^ 4) : c1 = 0 := by
  have hd : HasDerivAt (fun τ : ℝ => c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3 + c4 * τ ^ 4) c1 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul c1).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c2)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul c3)).add ((hasDerivAt_pow 4 (0 : ℝ)).const_mul c4)
    convert this using 1
    · funext τ; simp
    · simp
  have hmin : IsLocalMin (fun τ : ℝ => c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3 + c4 * τ ^ 4) 0 :=
    Filter.Eventually.of_forall fun τ => by simpa using h τ
  exact IsLocalMin.hasDerivAt_eq_zero hmin hd

/-- A quartic that is `o(τ²)` at `0` has vanishing coefficients of degree at most two. -/
theorem quartic_littleO {c0 c1 c2 c3 c4 : ℝ}
    (h : (fun τ : ℝ => c0 + c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3 + c4 * τ ^ 4) =o[𝓝 0]
      fun τ => τ ^ 2) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  set q := fun τ : ℝ => c0 + c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3 + c4 * τ ^ 4 with hq
  have hT : Tendsto (fun τ => q τ / τ ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    (h.tendsto_div_nhds_zero).mono_left nhdsWithin_le_nhds
  have hτ : Tendsto (fun τ : ℝ => τ) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ev : ∀ f g : ℝ → ℝ, (∀ τ, τ ≠ 0 → f τ = g τ) → f =ᶠ[𝓝[≠] 0] g := fun f g hfg =>
    eventually_nhdsWithin_of_forall fun τ hτ => hfg τ hτ
  -- c0
  have h0 : c0 = 0 := by
    have A : Tendsto (fun τ => q τ / τ ^ 2 * τ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hT.mul (hτ.pow 2)
    have A' : Tendsto q (𝓝[≠] 0) (𝓝 0) :=
      A.congr' (ev _ _ fun τ hτ => by field_simp)
    have B : Tendsto q (𝓝[≠] 0) (𝓝 c0) := by
      have : Continuous q := by rw [hq]; fun_prop
      simpa [hq] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique B A'
  have h1 : c1 = 0 := by
    have A : Tendsto (fun τ => q τ / τ ^ 2 * τ) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hT.mul hτ
    have A' : Tendsto (fun τ : ℝ => c1 + c2 * τ + c3 * τ ^ 2 + c4 * τ ^ 3) (𝓝[≠] 0) (𝓝 0) :=
      A.congr' (ev _ _ fun τ hτ => by rw [hq]; simp only [h0]; field_simp; ring)
    have B : Tendsto (fun τ : ℝ => c1 + c2 * τ + c3 * τ ^ 2 + c4 * τ ^ 3) (𝓝[≠] 0) (𝓝 c1) := by
      have : Continuous (fun τ : ℝ => c1 + c2 * τ + c3 * τ ^ 2 + c4 * τ ^ 3) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique B A'
  refine ⟨h0, h1, ?_⟩
  have A' : Tendsto (fun τ : ℝ => c2 + c3 * τ + c4 * τ ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    hT.congr' (ev _ _ fun τ hτ => by rw [hq]; simp only [h0, h1]; field_simp; ring)
  have B : Tendsto (fun τ : ℝ => c2 + c3 * τ + c4 * τ ^ 2) (𝓝[≠] 0) (𝓝 c2) := by
    have : Continuous (fun τ : ℝ => c2 + c3 * τ + c4 * τ ^ 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique B A'

/-! ### The two linear-algebra lemmas -/

/-- The bound `|8 ε w₀⁴ w₁ w₂| < 1` for a unit vector `w` and `|ε| < 1/2`. -/
theorem eight_bound {ε : ℝ} (hε : |ε| < 1 / 2) {w : U 3} (hw : rr w = 1) :
    |8 * ε * w 0 ^ 4 * w 1 * w 2| < 1 := by
  unfold rr at hw
  have hx : w 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
  have hy : |w 1 * w 2| ≤ (1 - w 0 ^ 2) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w 1 + w 2), sq_nonneg (w 1 - w 2)]
  have hxy : w 0 ^ 4 * |w 1 * w 2| ≤ 1 / 8 := by
    have h4 : w 0 ^ 4 = w 0 ^ 2 * w 0 ^ 2 := by ring
    have hx0 := sq_nonneg (w 0)
    calc w 0 ^ 4 * |w 1 * w 2| ≤ w 0 ^ 4 * ((1 - w 0 ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ ≤ 1 / 8 := by nlinarith [sq_nonneg (w 0 ^ 2 - 1 / 2), mul_nonneg hx0 (sub_nonneg.2 hx)]
  rw [show 8 * ε * w 0 ^ 4 * w 1 * w 2 = 8 * ε * (w 0 ^ 4 * (w 1 * w 2)) by ring, abs_mul,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ w 0 ^ 4)]
  have := abs_nonneg ε
  nlinarith [abs_nonneg (w 1 * w 2)]

/-- **Second-order vanishing forces the affine function to be zero.** If `G` vanishes at the
unit vector `w` together with all its first and second directional coefficients, then `a₀ = 0`
and `μ = 0`. -/
theorem alg_pencil {ε a0 : ℝ} {μ : U 5} {w : U 3} (hw : rr w = 1) (hε : |ε| < 1 / 2)
    (hG : gpoly ε a0 μ w = 0) (h1 : ∀ v, g1 ε a0 μ w v = 0) (h2 : ∀ v, g2 ε a0 μ w v = 0) :
    a0 = 0 ∧ μ = 0 := by
  have k4 : μ 4 * (rr w ^ 3 + 8 * ε * w 0 ^ 4 * w 1 * w 2) =
      rr w ^ 2 * (g2 ε a0 μ w ![0, 1, 1] - g2 ε a0 μ w ![0, 1, 0] - g2 ε a0 μ w ![0, 0, 1]) +
      8 * w 1 * w 2 * gpoly ε a0 μ w -
      2 * rr w * (w 1 * g1 ε a0 μ w ![0, 0, 1] + w 2 * g1 ε a0 μ w ![0, 1, 0]) := by
    simp only [g1, g2, gpoly, gq, gb, rr, dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hw, h1, h1, h2, h2, h2, hG] at k4
  have hμ4 : μ 4 = 0 := by
    have hb := eight_bound hε hw
    have hne : (1 : ℝ) ^ 3 + 8 * ε * w 0 ^ 4 * w 1 * w 2 ≠ 0 := by
      intro h0
      have : 8 * ε * w 0 ^ 4 * w 1 * w 2 = -1 := by linarith
      rw [this] at hb; norm_num at hb
    have : μ 4 * (1 ^ 3 + 8 * ε * w 0 ^ 4 * w 1 * w 2) = 0 := by rw [k4]; ring
    exact (mul_eq_zero.mp this).resolve_right hne
  have k22 : rr w ^ 3 * (2 * a0) = rr w ^ 2 * (2 * g2 ε a0 μ w ![0, 0, 1]) +
      8 * w 2 * w 2 * gpoly ε a0 μ w - 2 * rr w * gpoly ε a0 μ w -
      2 * rr w * (w 2 * g1 ε a0 μ w ![0, 0, 1] + w 2 * g1 ε a0 μ w ![0, 0, 1]) +
      μ 4 * (2 * ε * w 0 ^ 4 * (w 0 ^ 2 + w 1 ^ 2 - 3 * w 2 ^ 2)) := by
    simp only [g1, g2, gpoly, gq, gb, rr, dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have k00 : rr w ^ 3 * (2 * a0 + 2 * μ 0) = rr w ^ 2 * (2 * g2 ε a0 μ w ![1, 0, 0]) +
      8 * w 0 * w 0 * gpoly ε a0 μ w - 2 * rr w * gpoly ε a0 μ w -
      2 * rr w * (w 0 * g1 ε a0 μ w ![1, 0, 0] + w 0 * g1 ε a0 μ w ![1, 0, 0]) +
      μ 4 * (-2 * ε * w 0 ^ 2 * (w 0 ^ 4 + 3 * w 0 ^ 2 * w 1 ^ 2 + 3 * w 0 ^ 2 * w 2 ^ 2 +
        6 * w 1 ^ 4 + 12 * w 1 ^ 2 * w 2 ^ 2 + 6 * w 2 ^ 4)) := by
    simp only [g1, g2, gpoly, gq, gb, rr, dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have k11 : rr w ^ 3 * (2 * a0 + 2 * μ 1) = rr w ^ 2 * (2 * g2 ε a0 μ w ![0, 1, 0]) +
      8 * w 1 * w 1 * gpoly ε a0 μ w - 2 * rr w * gpoly ε a0 μ w -
      2 * rr w * (w 1 * g1 ε a0 μ w ![0, 1, 0] + w 1 * g1 ε a0 μ w ![0, 1, 0]) +
      μ 4 * (2 * ε * w 0 ^ 4 * (w 0 ^ 2 - 3 * w 1 ^ 2 + w 2 ^ 2)) := by
    simp only [g1, g2, gpoly, gq, gb, rr, dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have k01 : rr w ^ 3 * μ 2 = rr w ^ 2 * (g2 ε a0 μ w ![1, 1, 0] - g2 ε a0 μ w ![1, 0, 0] -
      g2 ε a0 μ w ![0, 1, 0]) + 8 * w 0 * w 1 * gpoly ε a0 μ w -
      2 * rr w * (w 0 * g1 ε a0 μ w ![0, 1, 0] + w 1 * g1 ε a0 μ w ![1, 0, 0]) +
      μ 4 * (8 * ε * w 0 ^ 3 * w 1 * (w 1 ^ 2 + w 2 ^ 2)) := by
    simp only [g1, g2, gpoly, gq, gb, rr, dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have k02 : rr w ^ 3 * μ 3 = rr w ^ 2 * (g2 ε a0 μ w ![1, 0, 1] - g2 ε a0 μ w ![1, 0, 0] -
      g2 ε a0 μ w ![0, 0, 1]) + 8 * w 0 * w 2 * gpoly ε a0 μ w -
      2 * rr w * (w 0 * g1 ε a0 μ w ![0, 0, 1] + w 2 * g1 ε a0 μ w ![1, 0, 0]) +
      μ 4 * (8 * ε * w 0 ^ 3 * w 2 * (w 1 ^ 2 + w 2 ^ 2)) := by
    simp only [g1, g2, gpoly, gq, gb, rr, dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  simp only [hw, h1, h2, hG, hμ4] at k22 k00 k11 k01 k02
  have ha : a0 = 0 := by linarith
  refine ⟨ha, ?_⟩
  funext i; fin_cases i
  · show μ 0 = 0; linarith
  · show μ 1 = 0; linarith
  · show μ 2 = 0; linarith
  · show μ 3 = 0; linarith
  · exact hμ4

/-- **Criticality at `a` and `b` forces the affine function to be zero.** If `G` has zero first
directional coefficients at `a = (1,0,0)` and at `b = (1,t,t)` with `t ≠ 0` and `ε ≠ 0`, then
`a₀ = 0` and `μ = 0`. -/
theorem alg_support {ε a0 t : ℝ} {μ : U 5} (hε : ε ≠ 0) (ht : t ≠ 0)
    (hA : ∀ v, g1 ε a0 μ ptA v = 0) (hB : ∀ v, g1 ε a0 μ (ptB t) v = 0) :
    a0 = 0 ∧ μ = 0 := by
  have k0 : (-256*ε*t^6*(2*t^2 + 1)) * a0 =
        (8*t^2*(2*t^2 + 1)*(-2*ε + 4*t^4 + 4*t^2 + 1)) * g1 ε a0 μ ptA ![1, 0, 0] +
        (16*t^3*(2*t^2 + 1)*(-2*ε + 4*t^4 + 4*t^2 + 1)) * g1 ε a0 μ ptA ![0, 1, 0] +
        (16*t^3*(2*t^2 + 1)*(8*ε*t^2 - 2*ε + 4*t^4 + 4*t^2 + 1)) * g1 ε a0 μ ptA ![0, 0, 1] +
        (-8*t^2*(2*t^2 + 1)*(-2*ε + 4*t^2 + 1)) * g1 ε a0 μ (ptB t) ![1, 0, 0] +
        (8*t^3*(4*ε*t^2 - 2*ε + 2*t^2 + 1)) * g1 ε a0 μ (ptB t) ![0, 1, 0] +
        (-8*t^3*(12*ε*t^2 + 2*ε - 2*t^2 - 1)) * g1 ε a0 μ (ptB t) ![0, 0, 1] := by
    simp only [g1, gq, gb, rr, dot3, ptA, ptB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have k1 : (-256*ε*t^6*(2*t^2 + 1)) * μ 0 =
        (-8*t^2*(2*t^2 + 1)^2*(-4*ε + 2*t^2 + 1)) * g1 ε a0 μ ptA ![1, 0, 0] +
        (16*t^3*(2*t^2 + 1)*(8*ε*t^4 + 8*ε*t^2 + 4*ε - 4*t^4 - 4*t^2 - 1)) * g1 ε a0 μ ptA ![0, 1, 0] +
        (16*t^3*(2*t^2 + 1)*(8*ε*t^4 + 4*ε - 4*t^4 - 4*t^2 - 1)) * g1 ε a0 μ ptA ![0, 0, 1] +
        (-8*t^2*(2*t^2 + 1)*(8*ε*t^2 + 4*ε - 4*t^2 - 1)) * g1 ε a0 μ (ptB t) ![1, 0, 0] +
        (-8*t^3*(-4*ε + 2*t^2 + 1)) * g1 ε a0 μ (ptB t) ![0, 1, 0] +
        (8*t^3*(16*ε*t^2 + 4*ε - 2*t^2 - 1)) * g1 ε a0 μ (ptB t) ![0, 0, 1] := by
    simp only [g1, gq, gb, rr, dot3, ptA, ptB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have k2 : (-256*ε*t^6*(2*t^2 + 1)) * μ 1 =
        (0) * g1 ε a0 μ ptA ![1, 0, 0] +
        (128*ε*t^5*(2*t^2 + 1)) * g1 ε a0 μ ptA ![0, 1, 0] +
        (-128*ε*t^5*(2*t^2 + 1)) * g1 ε a0 μ ptA ![0, 0, 1] +
        (0) * g1 ε a0 μ (ptB t) ![1, 0, 0] +
        (-128*ε*t^5) * g1 ε a0 μ (ptB t) ![0, 1, 0] +
        (128*ε*t^5) * g1 ε a0 μ (ptB t) ![0, 0, 1] := by
    simp only [g1, gq, gb, rr, dot3, ptA, ptB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have k3 : (-256*ε*t^6*(2*t^2 + 1)) * μ 2 =
        (-256*ε*t^6*(2*t^2 + 1)) * g1 ε a0 μ ptA ![0, 1, 0] := by
    simp only [g1, gq, gb, rr, dot3, ptA, ptB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have k4 : (-256*ε*t^6*(2*t^2 + 1)) * μ 3 =
        (-256*ε*t^6*(2*t^2 + 1)) * g1 ε a0 μ ptA ![0, 0, 1] := by
    simp only [g1, gq, gb, rr, dot3, ptA, ptB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have k5 : (-256*ε*t^6*(2*t^2 + 1)) * μ 4 =
        (-16*t^2*(2*t^2 + 1)^3) * g1 ε a0 μ ptA ![1, 0, 0] +
        (-32*t^3*(2*t^2 + 1)^3) * g1 ε a0 μ ptA ![0, 1, 0] +
        (-32*t^3*(2*t^2 + 1)^3) * g1 ε a0 μ ptA ![0, 0, 1] +
        (16*t^2*(2*t^2 + 1)*(4*t^2 + 1)) * g1 ε a0 μ (ptB t) ![1, 0, 0] +
        (-16*t^3*(2*t^2 + 1)) * g1 ε a0 μ (ptB t) ![0, 1, 0] +
        (-16*t^3*(2*t^2 + 1)) * g1 ε a0 μ (ptB t) ![0, 0, 1] := by
    simp only [g1, gq, gb, rr, dot3, ptA, ptB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hdet : (-256*ε*t^6*(2*t^2 + 1)) ≠ 0 := by
    have : (0 : ℝ) < 2 * t ^ 2 + 1 := by positivity
    have := pow_ne_zero 6 ht
    intro h; simp_all
  simp only [hA, hB, mul_zero, add_zero] at k0 k1 k2 k3 k4 k5
  have z : ∀ x : ℝ, (-256*ε*t^6*(2*t^2 + 1)) * x = 0 → x = 0 := fun x hx =>
    (mul_eq_zero.mp hx).resolve_left hdet
  refine ⟨z _ k0, ?_⟩
  funext i; fin_cases i
  · exact z _ k1
  · exact z _ k2
  · exact z _ k3
  · exact z _ k4
  · exact z _ k5

end ProjectiveFaces.PerturbedVeronese
