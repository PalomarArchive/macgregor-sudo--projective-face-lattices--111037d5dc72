module

public import ProjectiveFaces.ExposedFacesExample.Body

/-!
# A convex body whose exposed faces form a modular lattice: points and faces

For the body `K = {ρ ≤ 2, max(0, ρ - 1)² ≤ z ≤ 2 - ρ²/4}` of
`ProjectiveFaces.ExposedFacesExample.Body` with bottom disc `D = {ρ ≤ 1, z = 0}`:

* `upper_exposed`: every point of the upper graph `z = 2 - ρ²/4` is an exposed point (the
  tangent plane of the strictly concave upper graph meets `K` only there);
* `lower_exposed`: every point of the lower graph with `ρ > 1` is an exposed point (the lower
  graph `(ρ - 1)²` has positive definite Hessian there);
* `frontier_exposed`: every boundary point of `K` outside `D` is an exposed point;
* `rim_extreme`, `rim_not_exposed`: a rim point of `D` (`ρ = 1`, `z = 0`) is extreme but not
  exposed, since the lower graph is differentiable there with zero derivative;
* `face_cases`: every face of `K` is empty, `K`, `D`, or a single extreme point, since a face
  containing two distinct points contains their midpoint, which then lies in the open disc.
-/

@[expose] public section

open Set

namespace ProjectiveFaces.ExposedFacesExample

/-- A point of `K` at which a functional attains its maximum on `K` only there is exposed. -/
theorem exposed_of_unique {p : R3} (hp : p ∈ Kex) (l : StrongDual ℝ R3)
    (hle : ∀ y ∈ Kex, l y ≤ l p) (huniq : ∀ y ∈ Kex, l p ≤ l y → y = p) :
    p ∈ Kex.exposedPoints ℝ :=
  ⟨hp, l, fun y hy => ⟨hle y hy, huniq y hy⟩⟩

/-- Points of the upper graph `z = 2 - ρ²/4` are exposed, by the tangent plane. -/
theorem upper_exposed {p : R3} (hp : p ∈ Kex) (hz : p.2.2 = 2 - rho p ^ 2 / 4) :
    p ∈ Kex.exposedPoints ℝ := by
  rw [rho_sq] at hz
  have key : ∀ y : R3, lin3 (p.1 / 2) (p.2.1 / 2) 1 p - lin3 (p.1 / 2) (p.2.1 / 2) 1 y =
      ((y.1 - p.1) ^ 2 + (y.2.1 - p.2.1) ^ 2) / 4 + (2 - (y.1 ^ 2 + y.2.1 ^ 2) / 4 - y.2.2) := by
    intro y; simp only [lin3_apply]; rw [hz]; ring
  refine exposed_of_unique hp (lin3 (p.1 / 2) (p.2.1 / 2) 1) (fun y hy => ?_) (fun y hy hle => ?_)
  · have hk := key y; have hu := upper_of_mem hy
    nlinarith [sq_nonneg (y.1 - p.1), sq_nonneg (y.2.1 - p.2.1)]
  · have hk := key y; have hu := upper_of_mem hy
    have h1 := sq_nonneg (y.1 - p.1)
    have h2 := sq_nonneg (y.2.1 - p.2.1)
    have e1 : (y.1 - p.1) ^ 2 = 0 := by linarith
    have e2 : (y.2.1 - p.2.1) ^ 2 = 0 := by linarith
    have f1 : y.1 = p.1 := by nlinarith
    have f2 : y.2.1 = p.2.1 := by nlinarith
    have f3 : y.2.2 = 2 - (y.1 ^ 2 + y.2.1 ^ 2) / 4 := by linarith
    refine Prod.ext f1 (Prod.ext f2 ?_)
    rw [f3, hz, f1, f2]

/-- Points of the lower graph with `ρ > 1` are exposed, by the tangent plane of `(ρ - 1)²`. -/
theorem lower_exposed {p : R3} (hp : p ∈ Kex) (h1 : 1 < rho p) (hz : p.2.2 = (rho p - 1) ^ 2) :
    p ∈ Kex.exposedPoints ℝ := by
  have hr0 : 0 < rho p := by linarith
  have hb : 0 < rho p - 1 := by linarith
  let l := lin3 (2 * (rho p - 1) * p.1) (2 * (rho p - 1) * p.2.1) (-rho p)
  have key : ∀ y : R3, l p - l y =
      rho p * (y.2.2 - (max 0 (rho y - 1)) ^ 2) +
        2 * (rho p - 1) * (rho p * rho y - (p.1 * y.1 + p.2.1 * y.2.1)) +
        rho p * ((max 0 (rho y - 1) - (rho p - 1)) ^ 2 +
          2 * (rho p - 1) * (max 0 (rho y - 1) - (rho y - 1))) := by
    intro y
    simp only [l, lin3_apply]
    rw [hz]
    linear_combination (-2 * (rho p - 1)) * rho_sq p
  have nonneg : ∀ y ∈ Kex,
      0 ≤ rho p * (y.2.2 - (max 0 (rho y - 1)) ^ 2) ∧
      0 ≤ 2 * (rho p - 1) * (rho p * rho y - (p.1 * y.1 + p.2.1 * y.2.1)) ∧
      0 ≤ (max 0 (rho y - 1) - (rho p - 1)) ^ 2 ∧
      0 ≤ 2 * (rho p - 1) * (max 0 (rho y - 1) - (rho y - 1)) := by
    intro y hy
    refine ⟨mul_nonneg hr0.le (by linarith [max_sq_le_of_mem hy]), ?_, sq_nonneg _, ?_⟩
    · exact mul_nonneg (by linarith) (by linarith [inner_le_rho_mul p y])
    · exact mul_nonneg (by linarith) (by linarith [le_max_right 0 (rho y - 1)])
  refine exposed_of_unique hp l (fun y hy => ?_) (fun y hy hle => ?_)
  · obtain ⟨n1, n2, n3, n4⟩ := nonneg y hy
    have hk := key y
    have : 0 ≤ rho p * ((max 0 (rho y - 1) - (rho p - 1)) ^ 2 +
        2 * (rho p - 1) * (max 0 (rho y - 1) - (rho y - 1))) := mul_nonneg hr0.le (by linarith)
    linarith
  · obtain ⟨n1, n2, n3, n4⟩ := nonneg y hy
    have hk := key y
    have h3 : 0 ≤ rho p * ((max 0 (rho y - 1) - (rho p - 1)) ^ 2 +
        2 * (rho p - 1) * (max 0 (rho y - 1) - (rho y - 1))) := mul_nonneg hr0.le (by linarith)
    have z1 : rho p * (y.2.2 - (max 0 (rho y - 1)) ^ 2) = 0 := by linarith
    have z2 : 2 * (rho p - 1) * (rho p * rho y - (p.1 * y.1 + p.2.1 * y.2.1)) = 0 := by linarith
    have z3 : rho p * ((max 0 (rho y - 1) - (rho p - 1)) ^ 2 +
        2 * (rho p - 1) * (max 0 (rho y - 1) - (rho y - 1))) = 0 := by linarith
    have z3' : (max 0 (rho y - 1) - (rho p - 1)) ^ 2 +
        2 * (rho p - 1) * (max 0 (rho y - 1) - (rho y - 1)) = 0 := by
      rcases mul_eq_zero.1 z3 with h | h
      · linarith
      · exact h
    have hm1 : (max 0 (rho y - 1) - (rho p - 1)) ^ 2 = 0 := by linarith
    have hm2 : 2 * (rho p - 1) * (max 0 (rho y - 1) - (rho y - 1)) = 0 := by linarith
    have hmb : max 0 (rho y - 1) = rho p - 1 := by nlinarith
    have hmr : max 0 (rho y - 1) = rho y - 1 := by
      rcases mul_eq_zero.1 hm2 with h | h
      · linarith
      · linarith
    have hry : rho y = rho p := by linarith
    have hS : p.1 * y.1 + p.2.1 * y.2.1 = rho p ^ 2 := by
      rcases mul_eq_zero.1 z2 with h | h
      · linarith
      · rw [hry] at h; nlinarith
    have hzy : y.2.2 = (max 0 (rho y - 1)) ^ 2 := by
      rcases mul_eq_zero.1 z1 with h | h
      · linarith
      · linarith
    have hd : (y.1 - p.1) ^ 2 + (y.2.1 - p.2.1) ^ 2 = 0 := by
      have hy2 := rho_sq y
      have hp2 := rho_sq p
      rw [hry] at hy2
      linear_combination (-1) * hy2 - hp2 - 2 * hS
    have g1 : (y.1 - p.1) ^ 2 = 0 := by linarith [sq_nonneg (y.1 - p.1), sq_nonneg (y.2.1 - p.2.1)]
    have g2 : (y.2.1 - p.2.1) ^ 2 = 0 := by
      linarith [sq_nonneg (y.1 - p.1), sq_nonneg (y.2.1 - p.2.1)]
    have f1 : y.1 = p.1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 g1)
    have f2 : y.2.1 = p.2.1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 g2)
    refine Prod.ext f1 (Prod.ext f2 ?_)
    rw [hzy, hmb, hz]

/-- A rim point of the disc (`ρ = 1`, `z = 0`) is an extreme point of `K`. -/
theorem rim_extreme {p : R3} (hp : p ∈ disc) (h1 : rho p = 1) : p ∈ Kex.extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨disc_subset hp, fun u hu v hv huv => ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := huv
  have hz := hp.2
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hz
  have hu0 := z_nonneg_of_mem hu
  have hv0 := z_nonneg_of_mem hv
  have hu2 : u.2.2 = 0 := by nlinarith
  have hv2 : v.2.2 = 0 := by nlinarith
  have hur := rho_le_one_of_z_eq_zero hu hu2
  have hvr := rho_le_one_of_z_eq_zero hv hv2
  have hus : u.1 ^ 2 + u.2.1 ^ 2 ≤ 1 := by rw [← rho_sq]; nlinarith [rho_nonneg u]
  have hvs : v.1 ^ 2 + v.2.1 ^ 2 ≤ 1 := by rw [← rho_sq]; nlinarith [rho_nonneg v]
  have hps : (a * u.1 + b * v.1) ^ 2 + (a * u.2.1 + b * v.2.1) ^ 2 = 1 := by
    have := rho_sq (a • u + b • v)
    rw [h1] at this
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
    linarith
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hab0 : 0 < a * (1 - a) := mul_pos ha hb
  have hd : a * (1 - a) * ((u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2) ≤ 0 := by nlinarith
  have hd0 : (u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hab0 hc]
  have e1 : u.1 = v.1 := by nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2.1 - v.2.1)]
  have e2 : u.2.1 = v.2.1 := by nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2.1 - v.2.1)]
  have huv : u = v := Prod.ext e1 (Prod.ext e2 (by rw [hu2, hv2]))
  subst huv
  rw [← add_smul, show a + (1 - a) = 1 by ring, one_smul]
  exact ⟨rfl, rfl⟩

/-- A point of the interior of `K` is not extreme. -/
theorem not_extreme_of_interior {p : R3} (hp : p ∈ interior Kex) : p ∉ Kex.extremePoints ℝ := by
  intro hext
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  let w : R3 := (0, 0, ε / 2)
  have hw : ‖w‖ < ε := by
    simp only [w, Prod.norm_mk, norm_zero, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    simp only [max_eq_right (half_pos hε).le]
    linarith
  have h1 : p + w ∈ Kex := hball (by simpa [dist_eq_norm] using hw)
  have h2 : p - w ∈ Kex := hball (by simpa [dist_eq_norm] using hw)
  have hseg : p ∈ openSegment ℝ (p - w) (p + w) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have := ((mem_extremePoints.1 hext).2 _ h2 _ h1 hseg).1
  have hw0 : w = 0 := by
    have : p - w - p = 0 := by rw [this, sub_self]
    simpa using this
  have : w.2.2 = 0 := by rw [hw0]; rfl
  simp only [w] at this
  linarith

/-- A point of the open disc (`ρ < 1`, `z = 0`) is not extreme. -/
theorem not_extreme_of_disc_lt {p : R3} (hp : p ∈ disc) (h1 : rho p < 1) :
    p ∉ Kex.extremePoints ℝ := by
  intro hext
  set δ := (1 - rho p) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  let w : R3 := (δ, 0, 0)
  have hw : rho w = δ := by
    simp only [rho, w]; rw [show δ ^ 2 + (0 : ℝ) ^ 2 = δ ^ 2 by ring, Real.sqrt_sq hδ0.le]
  have hmem : ∀ s : ℝ, |s| = 1 → p + s • w ∈ disc := by
    intro s hs
    refine ⟨?_, by simp [w, hp.2]⟩
    have := rho_comb 1 s p w
    rw [one_smul, abs_one, hs, hw] at this
    linarith
  have h1' : p + (1 : ℝ) • w ∈ Kex := disc_subset (hmem 1 (by norm_num))
  have h2' : p + (-1 : ℝ) • w ∈ Kex := disc_subset (hmem (-1) (by norm_num))
  have hseg : p ∈ openSegment ℝ (p + (-1 : ℝ) • w) (p + (1 : ℝ) • w) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have := ((mem_extremePoints.1 hext).2 _ h2' _ h1' hseg).1
  have : (p + (-1 : ℝ) • w).1 = p.1 := by rw [this]
  simp only [Prod.fst_add, Prod.smul_fst, w, smul_eq_mul] at this
  linarith

/-- Every point of `K` lies on the upper graph, on the lower graph with `ρ > 1`, in the disc, or
in the part where both inequalities are strict. -/
theorem point_cases {p : R3} (hp : p ∈ Kex) :
    p.2.2 = 2 - rho p ^ 2 / 4 ∨ (1 < rho p ∧ p.2.2 = (rho p - 1) ^ 2) ∨ p ∈ disc ∨
      p ∈ strictPart := by
  obtain ⟨_, h2, h3⟩ := hp
  rcases h3.lt_or_eq with h3 | h3
  · rcases h2.lt_or_eq with h2 | h2
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h3⟩))
    · by_cases hr : 1 < rho p
      · rw [max_eq_right (by linarith)] at h2
        exact Or.inr (Or.inl ⟨hr, h2.symm⟩)
      · push Not at hr
        rw [max_eq_left (by linarith)] at h2
        exact Or.inr (Or.inr (Or.inl ⟨hr, by rw [← h2]; norm_num⟩))
  · exact Or.inl h3

/-- A point of `K` that is not extreme lies in the interior of `K` or in the open disc. -/
theorem nonextreme_cases {p : R3} (hp : p ∈ Kex) (hne : p ∉ Kex.extremePoints ℝ) :
    p ∈ interior Kex ∨ (p ∈ disc ∧ rho p < 1) := by
  rcases point_cases hp with h | ⟨h1, h⟩ | h | h
  · exact absurd (exposedPoints_subset_extremePoints (upper_exposed hp h)) hne
  · exact absurd (exposedPoints_subset_extremePoints (lower_exposed hp h1 h)) hne
  · rcases h.1.lt_or_eq with h1 | h1
    · exact Or.inr ⟨h, h1⟩
    · exact absurd (rim_extreme h h1) hne
  · exact Or.inl (strictPart_subset_interior h)

/-- An extreme point of `K` outside the disc is exposed. -/
theorem exposed_of_extreme_not_disc {p : R3} (hp : p ∈ Kex.extremePoints ℝ) (hd : p ∉ disc) :
    p ∈ Kex.exposedPoints ℝ := by
  rcases point_cases hp.1 with h | ⟨h1, h⟩ | h | h
  · exact upper_exposed hp.1 h
  · exact lower_exposed hp.1 h1 h
  · exact absurd h hd
  · exact absurd hp (not_extreme_of_interior (strictPart_subset_interior h))

/-- Every boundary point of `K` outside the disc `D` is exposed. -/
theorem frontier_exposed {p : R3} (hp : p ∈ frontier Kex) (hd : p ∉ disc) :
    p ∈ Kex.exposedPoints ℝ := by
  have hpK : p ∈ Kex := kex_isClosed.frontier_subset hp
  rcases point_cases hpK with h | ⟨h1, h⟩ | h | h
  · exact upper_exposed hpK h
  · exact lower_exposed hpK h1 h
  · exact absurd h hd
  · exact absurd (strictPart_subset_interior h) hp.2

/-- A rim point of the disc is not exposed: a functional maximal on `K` only at a rim point would
have to vanish in the radial direction, by the zero slope of the lower graph at `ρ = 1`. -/
theorem rim_not_exposed {p : R3} (hp : p ∈ disc) (h1 : rho p = 1) :
    p ∉ Kex.exposedPoints ℝ := by
  rintro ⟨-, l, hl⟩
  have hs : p.1 ^ 2 + p.2.1 ^ 2 = 1 := by rw [← rho_sq, h1]; norm_num
  have hz : p.2.2 = 0 := hp.2
  have hl' := strongDual_apply l
  set α := l (1, 0, 0)
  set β := l (0, 1, 0)
  set γ := l (0, 0, 1)
  have hlp : l p = α * p.1 + β * p.2.1 := by rw [hl', hz]; ring
  have hc0 : 0 ≤ α * p.1 + β * p.2.1 := by
    have := (hl _ (disc_subset zero_mem_disc)).1
    rw [hl', hlp] at this
    simpa using this
  have hcle : α * p.1 + β * p.2.1 ≤ 0 := by
    by_contra hc
    push Not at hc
    set c := α * p.1 + β * p.2.1 with hcdef
    have hden : 0 < c + |γ| + 1 := by positivity
    set t := c / (c + |γ| + 1) with htdef
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by rw [htdef, div_le_one hden]; linarith [abs_nonneg γ]
    have htc : t * (c + |γ| + 1) = c := div_mul_cancel₀ _ hden.ne'
    let q : R3 := ((1 + t) * p.1, (1 + t) * p.2.1, t ^ 2)
    have hrq : rho q = 1 + t := by
      have : rho q = rho ((1 + t) • p) := by simp [rho, q]
      rw [this, rho_smul, h1, abs_of_pos (by linarith)]; ring
    have hq : q ∈ Kex := by
      refine ⟨by rw [hrq]; linarith, ?_, ?_⟩
      · rw [hrq, show 1 + t - 1 = t by ring, max_eq_right ht0.le]
      · rw [hrq]; simp only [q]; nlinarith
    have hlq := (hl q hq).1
    rw [hl', hlp] at hlq
    simp only [q] at hlq
    have h2 : t * (c + t * γ) ≤ 0 := by rw [hcdef]; nlinarith
    have h3 : c + t * γ ≤ 0 := by
      by_contra h; push Not at h; nlinarith [mul_pos ht0 h]
    have h4 : c ≤ t * |γ| := by nlinarith [neg_abs_le γ]
    have h5 : c * (c + |γ| + 1) ≤ t * |γ| * (c + |γ| + 1) :=
      mul_le_mul_of_nonneg_right h4 hden.le
    have h6 : t * |γ| * (c + |γ| + 1) = c * |γ| := by rw [mul_right_comm, htc]
    nlinarith
  have hc : α * p.1 + β * p.2.1 = 0 := le_antisymm hcle hc0
  set e := β * p.1 - α * p.2.1
  obtain ⟨b, hb2, heb⟩ : ∃ b : ℝ, b ^ 2 = 1 / 4 ∧ 0 ≤ e * b := by
    rcases le_total 0 e with he | he
    · exact ⟨1 / 2, by norm_num, by nlinarith⟩
    · exact ⟨-1 / 2, by norm_num, by nlinarith⟩
  let d : R3 := (3 / 4 * p.1 - b * p.2.1, 3 / 4 * p.2.1 + b * p.1, 0)
  have hd : d ∈ disc := by
    refine ⟨?_, rfl⟩
    have hsq : rho d ^ 2 ≤ 1 := by
      rw [rho_sq]; simp only [d]; nlinarith
    nlinarith [rho_nonneg d]
  have hld : l p ≤ l d := by
    rw [hl' d, hlp]; simp only [d]
    nlinarith
  have := (hl d (disc_subset hd)).2 hld
  have f1 : 3 / 4 * p.1 - b * p.2.1 = p.1 := congrArg Prod.fst this
  have f2 : 3 / 4 * p.2.1 + b * p.1 = p.2.1 := congrArg (fun x : R3 => x.2.1) this
  nlinarith

/-- Every face of `K` is empty, `K` itself, the disc `D`, or a single extreme point. -/
theorem face_cases {F : Set R3} (hFc : Convex ℝ F) (hF : IsExtreme ℝ Kex F) :
    F = ∅ ∨ F = Kex ∨ F = disc ∨ ∃ p ∈ Kex.extremePoints ℝ, F = {p} := by
  rcases F.eq_empty_or_nonempty with h0 | ⟨p, hpF⟩
  · exact Or.inl h0
  by_cases hFK : F = Kex
  · exact Or.inr (Or.inl hFK)
  right; right
  have hint : ∀ x ∈ F, x ∉ interior Kex := fun x hx hxi =>
    hFK (Faces.face_eq_of_mem_intrinsicInterior hF hx (interior_subset_intrinsicInterior hxi))
  have hmid : ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ F ∧
        ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ disc ∧ rho ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < 1) := by
    intro x hx y hy hxy
    have hmF : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ F :=
      hFc hx hy (by norm_num) (by norm_num) (by norm_num)
    have hne : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∉ Kex.extremePoints ℝ := by
      intro hext
      have hseg : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ openSegment ℝ x y :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      obtain ⟨e1, e2⟩ := (mem_extremePoints.1 hext).2 x (hF.1 hx) y (hF.1 hy) hseg
      exact hxy (e1.trans e2.symm)
    refine ⟨hmF, ?_⟩
    rcases nonextreme_cases (hF.1 hmF) hne with h | h
    · exact absurd h (hint _ hmF)
    · exact h
  by_cases hsing : ∀ q ∈ F, q = p
  · have hFeq : F = {p} := eq_singleton_iff_unique_mem.2 ⟨hpF, hsing⟩
    right
    refine ⟨p, ?_, hFeq⟩
    rw [hFeq] at hF
    exact isExtreme_singleton.1 hF
  · left
    push Not at hsing
    obtain ⟨q, hqF, hqp⟩ := hsing
    obtain ⟨hmF, hmD, hmr⟩ := hmid p hpF q hqF (Ne.symm hqp)
    set m := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
    apply Subset.antisymm
    · intro a ha
      by_cases ham : a = m
      · rw [ham]; exact hmD
      obtain ⟨-, hD, -⟩ := hmid a ha m hmF ham
      have hz := hD.2
      have hmz := hmD.2
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hz
      rw [disc_eq]
      exact ⟨hF.1 ha, by rw [hmz] at hz; linarith⟩
    · intro d hd
      by_cases hdm : d = m
      · rw [hdm]; exact hmF
      set ε := (1 - rho m) / 2 with hεdef
      have hε : 0 < ε := by rw [hεdef]; linarith
      have he : m + ε • (m - d) ∈ disc := by
        refine ⟨?_, ?_⟩
        · have heq : m + ε • (m - d) = (1 + ε) • m + (-ε) • d := by module
          have := rho_comb (1 + ε) (-ε) m d
          rw [← heq, abs_of_pos (by linarith), abs_neg, abs_of_pos hε] at this
          have hdr := hd.1
          have hm0 := rho_nonneg m
          nlinarith
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hmD.2, hd.2]
          ring
      exact hF.2 (disc_subset hd) (disc_subset he) hmF (Faces.mem_openSegment_extend hε)

/-- The top point `(0, 0, 2)` is an extreme point of `K`. -/
theorem topPt_extreme : topPt ∈ Kex.extremePoints ℝ :=
  exposedPoints_subset_extremePoints
    (upper_exposed topPt_mem (by simp [rho, topPt]))

/-- The rim point `(1, 0, 0)` is an extreme point of `K`. -/
theorem rimPt_extreme : rimPt ∈ Kex.extremePoints ℝ := rim_extreme rimPt_mem_disc rho_rimPt

/-- The rim point `(1, 0, 0)` is not an exposed point of `K`. -/
theorem rimPt_not_exposed : rimPt ∉ Kex.exposedPoints ℝ :=
  rim_not_exposed rimPt_mem_disc rho_rimPt

end ProjectiveFaces.ExposedFacesExample
