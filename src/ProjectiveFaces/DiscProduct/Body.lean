module

public import ProjectiveFaces.DiscProduct.Angle
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The product of two discs: body and extreme points

`discs ⊆ ℝ⁴` is the product `D × D` of two closed unit discs, the first in the coordinates
`0, 1` and the second in `2, 3`. It is a compact convex body with `0` in its interior, and its
extreme points form the torus `S¹ × S¹`, a compact connected smooth surface.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.DiscProduct

open ProjectiveFacesTargets Set
open scoped ContDiff

/-- Squared length of the first pair of coordinates. -/
def r1 (v : U 4) : ℝ := v 0 ^ 2 + v 1 ^ 2

/-- Squared length of the second pair of coordinates. -/
def r2 (v : U 4) : ℝ := v 2 ^ 2 + v 3 ^ 2

/-- The product `D × D` of two closed unit discs. -/
def discs : Set (U 4) := {v | r1 v ≤ 1 ∧ r2 v ≤ 1}

/-- The torus `S¹ × S¹`. -/
def torus : Set (U 4) := {v | r1 v = 1 ∧ r2 v = 1}

/-- The standard parametrization of the torus. -/
def torusPt (s : ℝ × ℝ) : U 4 := ![Real.cos s.1, Real.sin s.1, Real.cos s.2, Real.sin s.2]

theorem contDiff_vec4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {f₀ f₁ f₂ f₃ : X → ℝ} (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂)
    (h₃ : ContDiff ℝ n f₃) : ContDiff ℝ n fun x => (![f₀ x, f₁ x, f₂ x, f₃ x] : U 4) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simpa

theorem contDiff_coord (i : Fin 4) {n : WithTop ℕ∞} : ContDiff ℝ n fun v : U 4 => v i :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff

theorem convex_disc_ineq {x0 x1 y0 y1 a b : ℝ} (hx : x0 ^ 2 + x1 ^ 2 ≤ 1)
    (hy : y0 ^ 2 + y1 ^ 2 ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x0 + b * y0) ^ 2 + (a * x1 + b * y1) ^ 2 ≤ 1 := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x0 - y0)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x1 - y1))]

theorem discs_convex : Convex ℝ discs := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have := convex_disc_ineq hx.1 hy.1 ha hb hab
    simpa [r1] using this
  · have := convex_disc_ineq hx.2 hy.2 ha hb hab
    simpa [r2] using this

theorem continuous_r1 : Continuous r1 := by unfold r1; fun_prop
theorem continuous_r2 : Continuous r2 := by unfold r2; fun_prop

theorem discs_isClosed : IsClosed discs :=
  (isClosed_le continuous_r1 continuous_const).inter (isClosed_le continuous_r2 continuous_const)

theorem abs_coord_le {v : U 4} (hv : v ∈ discs) (i : Fin 4) : |v i| ≤ 1 := by
  obtain ⟨h1, h2⟩ := hv
  simp only [r1, r2] at h1 h2
  rw [abs_le]
  fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1),
    sq_nonneg (v 2), sq_nonneg (v 3)]

theorem discs_isCompact : IsCompact discs := by
  refine Metric.isCompact_of_isClosed_isBounded discs_isClosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : U 4)) (r := 1)).subset fun v hv => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; rw [Real.norm_eq_abs]; exact abs_coord_le hv i

theorem ball_subset_discs : Metric.ball (0 : U 4) (1 / 2) ⊆ discs := by
  intro v hv
  rw [mem_ball_zero_iff] at hv
  have hi : ∀ i, |v i| < 1 / 2 := fun i => by
    have := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).1 hv i
    rwa [Real.norm_eq_abs] at this
  have hs : ∀ i, v i ^ 2 < 1 / 4 := fun i => by
    have := hi i; rw [abs_lt] at this; nlinarith [this.1, this.2]
  exact ⟨by simp only [r1]; linarith [hs 0, hs 1], by simp only [r2]; linarith [hs 2, hs 3]⟩

theorem zero_mem_interior_discs : (0 : U 4) ∈ interior discs :=
  mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num))
    ball_subset_discs)

theorem discs_full : affineSpan ℝ discs = ⊤ :=
  (discs_convex.interior_nonempty_iff_affineSpan_eq_top).1 ⟨0, zero_mem_interior_discs⟩

theorem adim_discs : adim discs = 4 := by
  unfold adim
  rw [← direction_affineSpan, discs_full, AffineSubspace.direction_top, finrank_top]
  simp

/-! ### Extreme points -/

/-- The functional `v ↦ ⟨p, v⟩` attains its maximum `2` on `discs` only at a torus point `p`. -/
theorem pair_le {p0 p1 v0 v1 : ℝ} (hp : p0 ^ 2 + p1 ^ 2 = 1) (hv : v0 ^ 2 + v1 ^ 2 ≤ 1) :
    p0 * v0 + p1 * v1 ≤ 1 := by
  nlinarith [sq_nonneg (p0 - v0), sq_nonneg (p1 - v1)]

theorem pair_eq {p0 p1 v0 v1 : ℝ} (hp : p0 ^ 2 + p1 ^ 2 = 1) (hv : v0 ^ 2 + v1 ^ 2 ≤ 1)
    (h : 1 ≤ p0 * v0 + p1 * v1) : v0 = p0 ∧ v1 = p1 := by
  have h0 : (p0 - v0) ^ 2 + (p1 - v1) ^ 2 ≤ 0 := by nlinarith
  have a0 : (p0 - v0) ^ 2 = 0 := by nlinarith [sq_nonneg (p0 - v0), sq_nonneg (p1 - v1)]
  have a1 : (p1 - v1) ^ 2 = 0 := by nlinarith [sq_nonneg (p0 - v0), sq_nonneg (p1 - v1)]
  constructor
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 a0; linarith
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 a1; linarith

/-- The exposing value of a torus point. -/
def expo (p v : U 4) : ℝ := p 0 * v 0 + p 1 * v 1 + (p 2 * v 2 + p 3 * v 3)

theorem expo_le {p v : U 4} (hp : p ∈ torus) (hv : v ∈ discs) : expo p v ≤ 2 := by
  have := pair_le hp.1 hv.1; have := pair_le hp.2 hv.2; unfold expo; linarith

theorem expo_eq {p v : U 4} (hp : p ∈ torus) (hv : v ∈ discs) (h : 2 ≤ expo p v) : v = p := by
  have a := pair_le hp.1 hv.1; have b := pair_le hp.2 hv.2
  unfold expo at h
  obtain ⟨h0, h1⟩ := pair_eq hp.1 hv.1 (by linarith)
  obtain ⟨h2, h3⟩ := pair_eq hp.2 hv.2 (by linarith)
  funext i; fin_cases i <;> simp [h0, h1, h2, h3]

theorem torus_subset : torus ⊆ discs := fun _ hv => ⟨hv.1.le, hv.2.le⟩

theorem expo_add_smul (p x y : U 4) (a b : ℝ) :
    expo p (a • x + b • y) = a * expo p x + b * expo p y := by
  simp only [expo, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem expo_self {p : U 4} (hp : p ∈ torus) : expo p p = 2 := by
  have h1 := hp.1; have h2 := hp.2
  simp only [r1, r2] at h1 h2; simp only [expo]; nlinarith

theorem torus_extreme {p : U 4} (hp : p ∈ torus) : p ∈ discs.extremePoints ℝ := by
  refine ⟨torus_subset hp, fun x hx y hy hpxy => ?_⟩
  have hpp := expo_self hp
  have hx2 := expo_le hp hx; have hy2 := expo_le hp hy
  obtain ⟨a, b, ha, hb, hab, hpe⟩ := hpxy
  have hlin : expo p p = a * expo p x + b * expo p y := by rw [← expo_add_smul, hpe]
  exact expo_eq hp hx (by nlinarith)

theorem extreme_subset_torus {x : U 4} (hx : x ∈ discs.extremePoints ℝ) : x ∈ torus := by
  obtain ⟨hxK, hext⟩ := hx
  by_contra hnot
  have hb : ∀ i, |x i| ≤ 1 := abs_coord_le hxK
  rcases (show r1 x < 1 ∨ r2 x < 1 by
      by_contra h; push Not at h
      exact hnot ⟨le_antisymm hxK.1 h.1, le_antisymm hxK.2 h.2⟩) with h | h
  · set ε := (1 - r1 x) / 4 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hx0 := abs_le.1 (hb 0)
    have hε' : ε = (1 - (x 0 ^ 2 + x 1 ^ 2)) / 4 := hε
    have hε1 : ε ≤ 1 / 4 := by rw [hε']; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hεε : ε * ε ≤ ε / 4 := by nlinarith
    have hmem : ∀ s : ℝ, s = ε ∨ s = -ε → x + s • Pi.single 0 1 ∈ discs := by
      intro s hs
      refine ⟨?_, ?_⟩
      · simp only [r1] at h ⊢; simp [Pi.single_apply]
        rcases hs with rfl | rfl <;> nlinarith [hx0.1, hx0.2, mul_nonneg hε0.le (sub_nonneg.2 hx0.2), mul_nonneg hε0.le (neg_le_iff_add_nonneg.1 hx0.1)]
      · simpa [r2, Pi.single_apply] using hxK.2
    have hseg : x ∈ openSegment ℝ (x + ε • Pi.single 0 1) (x + (-ε) • Pi.single 0 1) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext i; simp; ring
    have := (hext (hmem ε (Or.inl rfl)) (hmem (-ε) (Or.inr rfl)) hseg)
    have h0 := congrFun this 0
    simp at h0; linarith
  · set ε := (1 - r2 x) / 4 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hx2 := abs_le.1 (hb 2)
    have hε' : ε = (1 - (x 2 ^ 2 + x 3 ^ 2)) / 4 := hε
    have hε1 : ε ≤ 1 / 4 := by rw [hε']; nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    have hεε : ε * ε ≤ ε / 4 := by nlinarith
    have hmem : ∀ s : ℝ, s = ε ∨ s = -ε → x + s • Pi.single 2 1 ∈ discs := by
      intro s hs
      refine ⟨?_, ?_⟩
      · simpa [r1, Pi.single_apply] using hxK.1
      · simp only [r2] at h ⊢; simp [Pi.single_apply]
        rcases hs with rfl | rfl <;> nlinarith [hx2.1, hx2.2, mul_nonneg hε0.le (sub_nonneg.2 hx2.2), mul_nonneg hε0.le (neg_le_iff_add_nonneg.1 hx2.1)]
    have hseg : x ∈ openSegment ℝ (x + ε • Pi.single 2 1) (x + (-ε) • Pi.single 2 1) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext i; simp; ring
    have := (hext (hmem ε (Or.inl rfl)) (hmem (-ε) (Or.inr rfl)) hseg)
    have h0 := congrFun this 2
    simp at h0; linarith

/-- The extreme points of `D × D` form the torus `S¹ × S¹`. -/
theorem extremePoints_discs : discs.extremePoints ℝ = torus :=
  Subset.antisymm (fun _ hx => extreme_subset_torus hx) (fun _ hp => torus_extreme hp)

/-! ### The torus is a compact connected smooth surface -/

theorem torusPt_mem (s : ℝ × ℝ) : torusPt s ∈ torus := by
  constructor <;> simp [torusPt, r1, r2, Real.cos_sq_add_sin_sq]

theorem range_torusPt : range torusPt = torus := by
  refine Subset.antisymm (range_subset_iff.2 torusPt_mem) fun v hv => ?_
  obtain ⟨a, ha0, ha1⟩ := circle_exists hv.1
  obtain ⟨b, hb0, hb1⟩ := circle_exists hv.2
  refine ⟨(a, b), ?_⟩
  funext i; fin_cases i <;> simp [torusPt, ha0, ha1, hb0, hb1]

theorem continuous_torusPt : Continuous torusPt := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [torusPt] <;> fun_prop

theorem torus_isCompact : IsCompact torus :=
  (discs_isCompact.of_isClosed_subset
    ((isClosed_eq continuous_r1 continuous_const).inter (isClosed_eq continuous_r2 continuous_const))
    torus_subset)

theorem torus_isConnected : IsConnected torus := by
  rw [← range_torusPt]; exact isConnected_range continuous_torusPt

theorem contDiff_torusPt {n : WithTop ℕ∞} : ContDiff ℝ n torusPt := by
  unfold torusPt
  exact contDiff_vec4 (Real.contDiff_cos.comp contDiff_fst) (Real.contDiff_sin.comp contDiff_fst)
    (Real.contDiff_cos.comp contDiff_snd) (Real.contDiff_sin.comp contDiff_snd)

/-- The torus is an embedded smooth surface. -/
theorem torus_embedded : Embedded ∞ torus 2 := by
  intro p hp
  obtain ⟨a, ha0, ha1⟩ := circle_exists hp.1
  obtain ⟨b, hb0, hb1⟩ := circle_exists hp.2
  have hpab : torusPt (a, b) = p := by
    funext i; fin_cases i <;> simp [torusPt, ha0, ha1, hb0, hb1]
  rw [← hpab]
  let V : Set (ℝ × ℝ) := Ioo (a - Real.pi) (a + Real.pi) ×ˢ Ioo (b - Real.pi) (b + Real.pi)
  let O : Set (U 4) := {v | cpt (v 0) (v 1) ∈ angleDom a ∧ cpt (v 2) (v 3) ∈ angleDom b}
  let ψ : U 4 → ℝ × ℝ := fun v => (angleAt a (cpt (v 0) (v 1)), angleAt b (cpt (v 2) (v 3)))
  have hc01 : ContDiff ℝ ∞ fun v : U 4 => cpt (v 0) (v 1) := contDiff_cpt (contDiff_coord 0)
    (contDiff_coord 1)
  have hc23 : ContDiff ℝ ∞ fun v : U 4 => cpt (v 2) (v 3) := contDiff_cpt (contDiff_coord 2)
    (contDiff_coord 3)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hO : IsOpen O := ((isOpen_angleDom a).preimage hc01.continuous).inter
    ((isOpen_angleDom b).preimage hc23.continuous)
  have hψ : ContDiffOn ℝ ∞ ψ O := by
    refine ContDiffOn.prodMk ?_ ?_
    · exact (contDiffOn_angleAt a).comp hc01.contDiffOn fun v hv => hv.1
    · exact (contDiffOn_angleAt b).comp hc23.contDiffOn fun v hv => hv.2
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hmaps : MapsTo torusPt V O := fun s hs => by
    refine ⟨?_, ?_⟩
    · show cpt (Real.cos s.1) (Real.sin s.1) ∈ _; rw [cpt_exp]; exact exp_mem_angleDom hs.1
    · show cpt (Real.cos s.2) (Real.sin s.2) ∈ _; rw [cpt_exp]; exact exp_mem_angleDom hs.2
  have hleft : ∀ s ∈ V, ψ (torusPt s) = s := fun s hs => by
    show (angleAt a (cpt (Real.cos s.1) (Real.sin s.1)),
      angleAt b (cpt (Real.cos s.2) (Real.sin s.2))) = s
    rw [cpt_exp, cpt_exp, angleAt_exp hs.1, angleAt_exp hs.2]
  have himg : torus ∩ O = torusPt '' V := by
    refine Subset.antisymm (fun v ⟨hv, hvO⟩ => ?_) ?_
    · refine ⟨ψ v, ⟨angleAt_mem hvO.1, angleAt_mem hvO.2⟩, ?_⟩
      obtain ⟨c0, c1⟩ := circle_angle a hv.1
      obtain ⟨c2, c3⟩ := circle_angle b hv.2
      funext i; fin_cases i <;> simp [torusPt, ψ, c0, c1, c2, c3]
    · rintro _ ⟨s, hs, rfl⟩; exact ⟨torusPt_mem s, hmaps hs⟩
  exact Atlas.graphOfParam (by simp) hfin hV hO contDiff_torusPt.contDiffOn hψ hmaps hleft himg
    (⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩ : (a, b) ∈ V)

end ProjectiveFaces.DiscProduct
