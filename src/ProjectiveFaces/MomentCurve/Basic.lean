module

public import ProjectiveFaces.DiscProduct.Body
public import ProjectiveFaces.SupportBase
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import ProjectiveFaces.Hull.Compact

/-!
# The trigonometric moment curve of degree two: body, interior and extreme points

`gam t = (cos t, sin t, cos 2t, sin 2t)` and `curveHull` is the convex hull of its image, a
compact convex body in `ℝ⁴`. An affine function `e` restricts to the trigonometric polynomial
`trig e` of degree at most two whose mean is the constant term `e.1 = e(0)`. The functional
`1 - cos(t - a)` exposes `gam a`; the origin, the mean of the curve, is an interior point, since a
nonnegative trigonometric polynomial of mean zero vanishes; and the extreme points are exactly the
points of the curve.

Reference: for the convex hulls of trigonometric moment curves, R. Sanyal, F. Sottile and
B. Sturmfels, *Orbitopes*, Mathematika 57 (2011), §5.1, (5.1) and Corollary 5.4.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.MomentCurve

open ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.DiscProduct Set Real

/-- The degree-two trigonometric moment curve. -/
def gam (t : ℝ) : U 4 := ![cos t, sin t, cos (2 * t), sin (2 * t)]

/-- Its convex hull. -/
def curveHull : Set (U 4) := convexHull ℝ (range gam)

/-- The trigonometric polynomial `e ∘ gam`. -/
def trig (e : ℝ × U 4) (t : ℝ) : ℝ :=
  e.1 + e.2 0 * cos t + e.2 1 * sin t + e.2 2 * cos (2 * t) + e.2 3 * sin (2 * t)

/-- Its derivative. -/
def dtrig (e : ℝ × U 4) (t : ℝ) : ℝ :=
  -(e.2 0 * sin t) + e.2 1 * cos t - 2 * (e.2 2 * sin (2 * t)) + 2 * (e.2 3 * cos (2 * t))

theorem affEval_gam (e : ℝ × U 4) (t : ℝ) : affEval e (gam t) = trig e t := by
  simp [affEval, gam, trig, Fin.sum_univ_four]; ring

theorem hasDerivAt_trig (e : ℝ × U 4) (t : ℝ) : HasDerivAt (trig e) (dtrig e t) t := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have := ((((hasDerivAt_const t e.1).add ((hasDerivAt_cos t).const_mul (e.2 0))).add
    ((hasDerivAt_sin t).const_mul (e.2 1))).add (((hasDerivAt_cos (2 * t)).comp t h2).const_mul
      (e.2 2))).add (((hasDerivAt_sin (2 * t)).comp t h2).const_mul (e.2 3))
  convert this using 1
  · funext y; simp only [trig, Pi.add_apply, Function.comp_apply]
  · simp only [dtrig]; ring

/-- At a minimum of `trig e` its derivative vanishes. -/
theorem dtrig_eq_zero_of_min {e : ℝ × U 4} (hnn : ∀ t, 0 ≤ trig e t) {a : ℝ}
    (ha : trig e a = 0) : dtrig e a = 0 :=
  IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => by rw [ha]; exact hnn t)
    (hasDerivAt_trig e a)

theorem trig_add_pi (e : ℝ × U 4) (t : ℝ) :
    trig e t + trig e (t + π) = 2 * e.1 + 2 * (e.2 2 * cos (2 * t) + e.2 3 * sin (2 * t)) := by
  have h : 2 * (t + π) = 2 * t + 2 * π := by ring
  simp only [trig, h, cos_add_two_pi, sin_add_two_pi, cos_add_pi, sin_add_pi]; ring

/-- The average of `trig e` over four equally spaced points is its constant term. -/
theorem trig_average (e : ℝ × U 4) (t : ℝ) :
    trig e t + trig e (t + π) + (trig e (t + π / 2) + trig e (t + π / 2 + π)) = 4 * e.1 := by
  rw [trig_add_pi, trig_add_pi]
  have h : 2 * (t + π / 2) = 2 * t + π := by ring
  rw [h, cos_add_pi, sin_add_pi]; ring

/-- **A nonnegative trigonometric polynomial of mean zero vanishes.** -/
theorem trig_zero_of_nonneg {e : ℝ × U 4} (hnn : ∀ t, 0 ≤ trig e t) (h0 : e.1 = 0) (t : ℝ) :
    trig e t = 0 := by
  have := trig_average e t
  rw [h0] at this
  linarith [hnn t, hnn (t + π), hnn (t + π / 2), hnn (t + π / 2 + π)]

theorem gam_zero : gam 0 = ![1, 0, 1, 0] := by ext i; fin_cases i <;> simp [gam]
theorem gam_pi : gam π = ![-1, 0, 1, 0] := by ext i; fin_cases i <;> simp [gam]
theorem gam_pi_div_two : gam (π / 2) = ![0, 1, -1, 0] := by
  ext i; fin_cases i <;> simp [gam, show 2 * (π / 2) = π by ring]
theorem gam_neg_pi_div_two : gam (-(π / 2)) = ![0, -1, -1, 0] := by
  ext i; fin_cases i <;> simp [gam, show 2 * -(π / 2) = -π by ring]
theorem gam_pi_div_four : gam (π / 4) = ![√2 / 2, √2 / 2, 0, 1] := by
  ext i; fin_cases i <;> simp [gam, show 2 * (π / 4) = π / 2 by ring]
theorem gam_neg_pi_div_four : gam (-(π / 4)) = ![√2 / 2, -(√2 / 2), 0, -1] := by
  ext i; fin_cases i <;> simp [gam, show 2 * -(π / 4) = -(π / 2) by ring]

/-- A trigonometric polynomial of degree two vanishing identically has zero coefficients. -/
theorem coeffs_zero {e : ℝ × U 4} (h : ∀ t, trig e t = 0) : e = 0 := by
  have h0 := h 0; have h1 := h π; have h2 := h (π / 2); have h3 := h (-(π / 2))
  have h4 := h (π / 4)
  simp only [trig] at h0 h1 h2 h3 h4
  simp [show 2 * (π / 2) = π by ring, show 2 * -(π / 2) = -π by ring,
    show 2 * (π / 4) = π / 2 by ring] at h0 h1 h2 h3 h4
  have a0 : e.2 0 = 0 := by linarith
  have a1 : e.2 1 = 0 := by linarith
  have a2 : e.2 2 = 0 := by linarith
  have c : e.1 = 0 := by linarith
  have a3 : e.2 3 = 0 := by rw [a0, a1, c] at h4; linarith
  ext
  · exact c
  · rename_i k; fin_cases k <;> simp [a0, a1, a2, a3]

/-- Affine functions are affine along convex combinations. -/
theorem affEval_comb (e : ℝ × U 4) (x y : U 4) {a b : ℝ} (hab : a + b = 1) :
    affEval e (a • x + b • y) = a * affEval e x + b * affEval e y := by
  rw [affEval_eq, affEval_eq, affEval_eq, linEval_add, linEval_smul, linEval_smul]
  have : e.1 = (a + b) * e.1 := by rw [hab, one_mul]
  linarith [this]

/-- An affine function nonnegative on the curve is nonnegative on its hull, and a point of the
hull where it vanishes is a convex combination of zeros on the curve; in particular if it vanishes
at only one point of the curve, it vanishes at only that point of the hull. -/
theorem hull_nonneg {e : ℝ × U 4} (hnn : ∀ t, 0 ≤ trig e t) {x : U 4} (hx : x ∈ curveHull) :
    0 ≤ affEval e x := by
  refine convexHull_min (t := {x | 0 ≤ affEval e x}) ?_ ?_ hx
  · rintro _ ⟨t, rfl⟩; show 0 ≤ affEval e (gam t); rw [affEval_gam]; exact hnn t
  · intro x hx y hy a b ha hb hab
    show 0 ≤ affEval e (a • x + b • y)
    rw [affEval_comb e x y hab]; exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem hull_unique_zero {e : ℝ × U 4} (hnn : ∀ t, 0 ≤ trig e t) {p : U 4}
    (hz : ∀ t, trig e t = 0 → gam t = p) {x : U 4} (hx : x ∈ curveHull) (h0 : affEval e x = 0) :
    x = p := by
  have : x ∈ {x | 0 ≤ affEval e x ∧ (affEval e x = 0 → x = p)} := by
    refine convexHull_min ?_ ?_ hx
    · rintro _ ⟨t, rfl⟩
      exact ⟨by rw [affEval_gam]; exact hnn t, fun h => hz t (by rwa [affEval_gam] at h)⟩
    · intro x hx y hy a b ha hb hab
      have hnn' : 0 ≤ affEval e (a • x + b • y) := by
        rw [affEval_comb e x y hab]; exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
      refine ⟨hnn', fun h => ?_⟩
      rw [affEval_comb e x y hab] at h
      rcases ha.eq_or_lt with ha0 | ha0
      · subst ha0; simp at hab; subst hab; simp at h ⊢; exact hy.2 h
      rcases hb.eq_or_lt with hb0 | hb0
      · subst hb0; simp at hab; subst hab; simp at h ⊢; exact hx.2 h
      have hx0 : affEval e x = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
      have hy0 : affEval e y = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
      rw [hx.2 hx0, hy.2 hy0, ← add_smul, hab, one_smul]
  exact this.2 h0

/-- The exposing functional `1 - cos(t - a)` of `gam a`. -/
def expoFun (a : ℝ) : ℝ × U 4 := (1, ![-cos a, -sin a, 0, 0])

theorem trig_expoFun (a t : ℝ) : trig (expoFun a) t = 1 - cos (t - a) := by
  simp [trig, expoFun, cos_sub]; ring

theorem gam_eq_iff {a t : ℝ} : gam t = gam a ↔ cos t = cos a ∧ sin t = sin a := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    have c2 : cos (2 * t) = cos (2 * a) := by rw [cos_two_mul, cos_two_mul, h0]
    have s2 : sin (2 * t) = sin (2 * a) := by rw [sin_two_mul, sin_two_mul, h0, h1]
    ext i; fin_cases i <;> simp [gam, h0, h1, c2, s2]

/-- `cos (t - a) = 1` exactly when `gam t = gam a`. -/
theorem cos_sub_eq_one_iff {a t : ℝ} : cos (t - a) = 1 ↔ gam t = gam a := by
  rw [gam_eq_iff, cos_sub]
  constructor
  · intro h
    have := pair_eq (p0 := cos a) (p1 := sin a) (v0 := cos t) (v1 := sin t)
      (by rw [cos_sq_add_sin_sq]) (by rw [cos_sq_add_sin_sq]) (by linarith)
    exact this
  · rintro ⟨h0, h1⟩; rw [h0, h1]; nlinarith [cos_sq_add_sin_sq a]

theorem expoFun_nonneg (a t : ℝ) : 0 ≤ trig (expoFun a) t := by
  rw [trig_expoFun]; linarith [cos_le_one (t - a)]

theorem expoFun_zero {a t : ℝ} (h : trig (expoFun a) t = 0) : gam t = gam a := by
  rw [trig_expoFun] at h; exact cos_sub_eq_one_iff.1 (by linarith)

/-- **`1 - cos(t - a)` exposes `gam a`**: nonnegative on the hull, zero there only at `gam a`. -/
theorem expoFun_exposes (a : ℝ) :
    (∀ x ∈ curveHull, 0 ≤ affEval (expoFun a) x) ∧ affEval (expoFun a) (gam a) = 0 ∧
      ∀ x ∈ curveHull, affEval (expoFun a) x = 0 → x = gam a :=
  ⟨fun _ hx => hull_nonneg (expoFun_nonneg a) hx,
    by rw [affEval_gam, trig_expoFun, sub_self, cos_zero, sub_self],
    fun _ hx h0 => hull_unique_zero (expoFun_nonneg a) (fun _ h => expoFun_zero h) hx h0⟩

theorem gam_mem (t : ℝ) : gam t ∈ curveHull := subset_convexHull ℝ _ ⟨t, rfl⟩

/-- **The extreme points of the hull are the points of the curve.** -/
theorem extremePoints_curveHull : curveHull.extremePoints ℝ = range gam := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨gam_mem a, fun x hx y hy hseg => ?_⟩
  obtain ⟨hnn, hz, huniq⟩ := expoFun_exposes a
  obtain ⟨s, u, hs, hu, hsu, hxy⟩ := hseg
  have h := affEval_comb (expoFun a) x y hsu
  rw [hxy, hz] at h
  have := hnn x hx; have := hnn y hy
  exact huniq x hx (by nlinarith [mul_nonneg hs.le (hnn x hx), mul_nonneg hu.le (hnn y hy)])

theorem continuous_gam : Continuous gam := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [gam] <;> fun_prop

theorem range_gam_eq : range gam = gam '' Icc 0 (2 * π) := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  refine ⟨toIcoMod two_pi_pos 0 t, ?_, ?_⟩
  · have := toIcoMod_mem_Ico two_pi_pos 0 t; simp at this; exact ⟨this.1, this.2.le⟩
  · rw [gam_eq_iff]
    obtain ⟨n, hn⟩ : ∃ n : ℤ, toIcoMod two_pi_pos 0 t = t - n • (2 * π) :=
      ⟨toIcoDiv two_pi_pos 0 t, rfl⟩
    rw [hn, zsmul_eq_mul, show t - n * (2 * π) = t - (n : ℝ) * (2 * π) from rfl]
    exact ⟨cos_sub_int_mul_two_pi t n, sin_sub_int_mul_two_pi t n⟩

theorem range_gam_isCompact : IsCompact (range gam) := by
  rw [range_gam_eq]; exact isCompact_Icc.image continuous_gam

theorem curveHull_isCompact : IsCompact curveHull := Hull.compactHull range_gam_isCompact

theorem curveHull_convex : Convex ℝ curveHull := convex_convexHull ℝ _

/-- The origin is the mean of four equally spaced points of the curve. -/
theorem zero_mem_curveHull : (0 : U 4) ∈ curveHull := by
  have h : (0 : U 4) = (1 / 2 : ℝ) • ((1 / 2 : ℝ) • gam 0 + (1 / 2 : ℝ) • gam π) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • gam (π / 2) + (1 / 2 : ℝ) • gam (-(π / 2))) := by
    rw [gam_zero, gam_pi, gam_pi_div_two, gam_neg_pi_div_two]
    ext i; fin_cases i <;> simp <;> norm_num
  rw [h]
  have hc := curveHull_convex
  exact hc (hc (gam_mem _) (gam_mem _) (by norm_num) (by norm_num) (by norm_num))
    (hc (gam_mem _) (gam_mem _) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

/-- The four points of `ℝ⁴` spanned by differences of points of the curve. -/
theorem single_mem_vectorSpan (i : Fin 4) :
    (Pi.single i 1 : U 4) ∈ vectorSpan ℝ (range gam) := by
  have m : ∀ s t, gam s - gam t ∈ vectorSpan ℝ (range gam) := fun s t =>
    vsub_mem_vectorSpan ℝ ⟨s, rfl⟩ ⟨t, rfl⟩
  have e0 : (Pi.single 0 1 : U 4) = (1 / 2 : ℝ) • (gam 0 - gam π) := by
    rw [gam_zero, gam_pi]; ext k; fin_cases k <;> simp <;> norm_num
  have e1 : (Pi.single 1 1 : U 4) = (1 / 2 : ℝ) • (gam (π / 2) - gam (-(π / 2))) := by
    rw [gam_pi_div_two, gam_neg_pi_div_two]; ext k; fin_cases k <;> simp <;> norm_num
  have e2 : (Pi.single 2 1 : U 4) = (1 / 2 : ℝ) • ((gam 0 - gam (π / 2)) -
      (1 / 2 : ℝ) • (gam 0 - gam π) + (1 / 2 : ℝ) • (gam (π / 2) - gam (-(π / 2)))) := by
    rw [gam_zero, gam_pi, gam_pi_div_two, gam_neg_pi_div_two]
    ext k; fin_cases k <;> simp <;> norm_num
  have e3 : (Pi.single 3 1 : U 4) = (1 / 2 : ℝ) • ((gam (π / 4) - gam (-(π / 4))) -
      √2 • ((1 / 2 : ℝ) • (gam (π / 2) - gam (-(π / 2))))) := by
    rw [gam_pi_div_four, gam_neg_pi_div_four, gam_pi_div_two, gam_neg_pi_div_two]
    ext k; fin_cases k <;> simp <;> ring
  let S := vectorSpan ℝ (range gam)
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, e0]; exact S.smul_mem _ (m _ _)
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, e1]; exact S.smul_mem _ (m _ _)
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, e2]
    exact S.smul_mem _ (S.add_mem (S.sub_mem (m _ _) (S.smul_mem _ (m _ _)))
      (S.smul_mem _ (m _ _)))
  · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = 3 from rfl, e3]
    exact S.smul_mem _ (S.sub_mem (m _ _) (S.smul_mem _ (S.smul_mem _ (m _ _))))

theorem vectorSpan_gam : vectorSpan ℝ (range gam) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    ext j; simp [Pi.single_apply, eq_comm]
  rw [this]; exact Submodule.smul_mem _ _ (single_mem_vectorSpan i)

theorem curveHull_full : affineSpan ℝ curveHull = ⊤ := by
  rw [curveHull, affineSpan_convexHull]
  exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (U 4) (U 4)
    (s := range gam) ⟨gam 0, ⟨0, rfl⟩⟩).2 vectorSpan_gam

theorem adim_curveHull : adim curveHull = 4 := by
  unfold adim
  rw [← direction_affineSpan, curveHull_full, AffineSubspace.direction_top, finrank_top]
  simp

/-- **The origin is an interior point**: otherwise a nonzero linear functional would be
nonnegative on the curve with mean zero, hence zero. -/
theorem zero_mem_interior : (0 : U 4) ∈ interior curveHull := by
  by_contra hnot
  have hne : (interior curveHull).Nonempty :=
    (curveHull_convex.interior_nonempty_iff_affineSpan_eq_top).2 curveHull_full
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point curveHull_convex.interior isOpen_interior
    hnot
  have hcl : curveHull ⊆ closure (interior curveHull) := by
    rw [curveHull_convex.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have hle : ∀ x ∈ curveHull, f x ≤ 0 := by
    intro x hx
    have : x ∈ closure (interior curveHull) := hcl hx
    have hc : closure (interior curveHull) ⊆ {y | f y ≤ f 0} :=
      closure_minimal (fun y hy => (hf y hy).le) (isClosed_le f.continuous continuous_const)
    simpa using hc this
  let e : ℝ × U 4 := (0, fun i => -f (Pi.single i 1))
  have hfe : ∀ x : U 4, affEval e x = -f x := by
    intro x
    have : f x = ∑ i, x i * f (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ x]
      simp only [map_sum, map_smul, smul_eq_mul]
      congr 1; ext i; congr 2; ext j; simp [Pi.single_apply, eq_comm]
    simp [affEval, e, this, mul_comm]
  have hnn : ∀ t, 0 ≤ trig e t := fun t => by
    rw [← affEval_gam, hfe]; linarith [hle _ (gam_mem t)]
  have hz := coeffs_zero (trig_zero_of_nonneg hnn rfl)
  obtain ⟨x, hx⟩ := hne
  have h1 := hf x hx
  have : f x = 0 := by have := hfe x; rw [hz] at this; simp [affEval] at this; linarith
  simp [this] at h1

end ProjectiveFaces.MomentCurve
