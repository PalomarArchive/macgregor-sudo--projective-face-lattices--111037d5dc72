module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Pointwise inequalities for the map `u ↦ ‖u‖ ^ q • u`

For `q ≥ 0` and vectors `a, b` of a real normed space,
`‖‖a‖ ^ q • a - ‖b‖ ^ q • b‖ ≤ (2 + q) (‖a‖ ^ q + ‖b‖ ^ q) ‖a - b‖`.
This is the elementary estimate behind summation by parts for `L^p` norms with `p = q + 2`.
The scalar input is the inequality `1 - r ^ q ≤ (1 + q)(1 - r)` on `[0, 1]`, which for `q ≥ 1` is
Bernoulli's inequality.
-/

@[expose] public section

namespace ProjectiveFaces.Interpolation

/-- For `0 ≤ r ≤ 1` and `q ≥ 0`, `1 - r ^ q ≤ (1 + q)(1 - r)`. For `q ≥ 1` this is Bernoulli's
inequality `r ^ q ≥ 1 + q (r - 1)`; for `q ≤ 1` it follows from `r ^ q ≥ r`. -/
theorem one_sub_rpow_le {r q : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq : 0 ≤ q) :
    1 - r ^ q ≤ (1 + q) * (1 - r) := by
  rcases le_total q 1 with hq1 | hq1
  · have h : r ≤ r ^ q := by
      rcases eq_or_lt_of_le hr0 with h | h
      · subst h; exact Real.rpow_nonneg le_rfl q
      · simpa using Real.rpow_le_rpow_of_exponent_ge h hr1 hq1
    have h1 : 0 ≤ q * (1 - r) := mul_nonneg hq (by linarith)
    nlinarith
  · have hb := one_add_mul_self_le_rpow_one_add (s := r - 1) (by linarith) hq1
    rw [show (1 : ℝ) + (r - 1) = r by ring] at hb
    have h1 : 0 ≤ 1 - r := by linarith
    nlinarith

/-- For `0 ≤ t ≤ s`, `0 ≤ x ≤ s` and `q ≥ 0`, `(s ^ q - t ^ q) x ≤ (1 + q) s ^ q (s - t)`. -/
theorem rpow_sub_rpow_mul_le {s t x q : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hx0 : 0 ≤ x) (hxs : x ≤ s)
    (hq : 0 ≤ q) : (s ^ q - t ^ q) * x ≤ (1 + q) * s ^ q * (s - t) := by
  have hs : 0 ≤ s := ht.trans hts
  have hst : t ^ q ≤ s ^ q := Real.rpow_le_rpow ht hts hq
  rcases eq_or_lt_of_le hs with h0 | hpos
  · have h1 : t = 0 := le_antisymm (h0 ▸ hts) ht
    have h2 : x = 0 := le_antisymm (h0 ▸ hxs) hx0
    subst h1 h2; rw [← h0]; simp
  · have hr0 : 0 ≤ t / s := div_nonneg ht hs
    have hr1 : t / s ≤ 1 := div_le_one_of_le₀ hts hs
    have htq : t ^ q = s ^ q * (t / s) ^ q := by
      rw [← Real.mul_rpow hs hr0, mul_div_cancel₀ t hpos.ne']
    have key := one_sub_rpow_le hr0 hr1 hq
    have hsq : 0 ≤ s ^ q := Real.rpow_nonneg hs q
    calc (s ^ q - t ^ q) * x ≤ (s ^ q - t ^ q) * s :=
          mul_le_mul_of_nonneg_left hxs (by linarith)
      _ = s ^ q * (1 - (t / s) ^ q) * s := by rw [htq]; ring
      _ ≤ s ^ q * ((1 + q) * (1 - t / s)) * s := by gcongr
      _ = (1 + q) * s ^ q * (s - t) := by field_simp

/-- Symmetric form: for `s, t ≥ 0`, `0 ≤ x ≤ max s t` and `q ≥ 0`,
`|s ^ q - t ^ q| x ≤ (1 + q) (s ^ q + t ^ q) |s - t|`. -/
theorem abs_rpow_sub_rpow_mul_le {s t x q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx0 : 0 ≤ x)
    (hx : x ≤ max s t) (hq : 0 ≤ q) :
    |s ^ q - t ^ q| * x ≤ (1 + q) * (s ^ q + t ^ q) * |s - t| := by
  rcases le_total t s with h | h
  · have h1 : t ^ q ≤ s ^ q := Real.rpow_le_rpow ht h hq
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    rw [max_eq_left h] at hx
    have e : (1 + q) * (s ^ q + t ^ q) * (s - t) =
        (1 + q) * s ^ q * (s - t) + (1 + q) * t ^ q * (s - t) := by ring
    rw [e]
    exact (rpow_sub_rpow_mul_le ht h hx0 hx hq).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht q)) (by linarith)))
  · have h1 : s ^ q ≤ t ^ q := Real.rpow_le_rpow hs h hq
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    rw [max_eq_right h] at hx
    have e1 : -(s ^ q - t ^ q) * x = (t ^ q - s ^ q) * x := by ring
    have e : (1 + q) * (s ^ q + t ^ q) * -(s - t) =
        (1 + q) * t ^ q * (t - s) + (1 + q) * s ^ q * (t - s) := by ring
    rw [e1, e]
    exact (rpow_sub_rpow_mul_le hs h hx0 hx hq).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hs q)) (by linarith)))

/-- For vectors `a, b` of a real normed space and `q ≥ 0`,
`‖‖a‖ ^ q • a - ‖b‖ ^ q • b‖ ≤ (2 + q) (‖a‖ ^ q + ‖b‖ ^ q) ‖a - b‖`. -/
theorem norm_rpow_smul_sub_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a b : W) {q : ℝ} (hq : 0 ≤ q) :
    ‖‖a‖ ^ q • a - ‖b‖ ^ q • b‖ ≤ (2 + q) * (‖a‖ ^ q + ‖b‖ ^ q) * ‖a - b‖ := by
  have e : ‖a‖ ^ q • a - ‖b‖ ^ q • b = ‖a‖ ^ q • (a - b) + (‖a‖ ^ q - ‖b‖ ^ q) • b := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  have ha := Real.rpow_nonneg (norm_nonneg a) q
  have hb := Real.rpow_nonneg (norm_nonneg b) q
  have h1 : ‖‖a‖ ^ q • (a - b)‖ ≤ (‖a‖ ^ q + ‖b‖ ^ q) * ‖a - b‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h2 : ‖(‖a‖ ^ q - ‖b‖ ^ q) • b‖ ≤ (1 + q) * (‖a‖ ^ q + ‖b‖ ^ q) * ‖a - b‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |‖a‖ ^ q - ‖b‖ ^ q| * ‖b‖ ≤ (1 + q) * (‖a‖ ^ q + ‖b‖ ^ q) * |‖a‖ - ‖b‖| :=
          abs_rpow_sub_rpow_mul_le (norm_nonneg a) (norm_nonneg b) (norm_nonneg b)
            (le_max_right _ _) hq
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b) (by positivity)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (‖a‖ ^ q + ‖b‖ ^ q) * ‖a - b‖ + (1 + q) * (‖a‖ ^ q + ‖b‖ ^ q) * ‖a - b‖ :=
        add_le_add h1 h2
    _ = _ := by ring

end ProjectiveFaces.Interpolation
