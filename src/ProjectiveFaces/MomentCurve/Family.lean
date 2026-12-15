module

public import ProjectiveFaces.MomentCurve.Basic

/-!
# The trigonometric moment curve: its support family

A normalized support vanishing at two distinct points `gam a ≠ gam b` of the curve has a double
zero at each, and a trigonometric polynomial of degree two with mean one is determined by two
double zeros. Hence it equals `Phi a b`, whose polynomial is
`(1 - cos(t - a))(1 - cos(t - b)) / (1 + cos(a - b)/2)`. So the family `E` is the image of the
unordered pairs of distinct points of the circle under `Phi`; every two distinct extreme points
share a support (hypothesis (a) holds for every pair); and as `b → a` the members of `E` tend to
the functional with polynomial `(2/3)(1 - cos(t - a))²`, which has a single zero, so `E` is not
closed and not compact.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.MomentCurve

open ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.DiscProduct Set Real
open Filter Topology

/-- The mean `1 + cos(a - b)/2` of `(1 - cos(t - a))(1 - cos(t - b))`. -/
def den (a b : ℝ) : ℝ := 1 + cos (a - b) / 2

theorem den_pos (a b : ℝ) : 0 < den a b := by
  unfold den; linarith [neg_one_le_cos (a - b)]

/-- The linear part of the numerator. -/
def numLin (a b : ℝ) : U 4 :=
  ![-(cos a + cos b), -(sin a + sin b), cos (a + b) / 2, sin (a + b) / 2]

/-- The normalized support with zeros at `gam a` and `gam b`. -/
def Phi (a b : ℝ) : ℝ × U 4 := (1, (den a b)⁻¹ • numLin a b)

theorem key_identity (a b t : ℝ) :
    den a b + (-(cos a + cos b) * cos t + -(sin a + sin b) * sin t + cos (a + b) / 2 * cos (2 * t)
      + sin (a + b) / 2 * sin (2 * t)) = (1 - cos (t - a)) * (1 - cos (t - b)) := by
  simp only [den, cos_sub, cos_add, sin_add, cos_two_mul, sin_two_mul]
  linear_combination (-(sin a * sin b)) * sin_sq_add_cos_sq t

theorem trig_Phi (a b t : ℝ) :
    trig (Phi a b) t = (1 - cos (t - a)) * (1 - cos (t - b)) / den a b := by
  rw [← key_identity, eq_div_iff (den_pos a b).ne']
  simp only [trig, Phi, numLin, Pi.smul_apply, smul_eq_mul]
  simp
  have hd : den a b ≠ 0 := (den_pos a b).ne'
  field_simp
  ring

theorem trig_Phi_nonneg (a b t : ℝ) : 0 ≤ trig (Phi a b) t := by
  rw [trig_Phi]
  exact div_nonneg (mul_nonneg (by linarith [cos_le_one (t - a)])
    (by linarith [cos_le_one (t - b)])) (den_pos a b).le

theorem trig_Phi_eq_zero {a b t : ℝ} : trig (Phi a b) t = 0 ↔ gam t = gam a ∨ gam t = gam b := by
  rw [trig_Phi, div_eq_zero_iff, mul_eq_zero, ← cos_sub_eq_one_iff, ← cos_sub_eq_one_iff]
  have := (den_pos a b).ne'
  constructor
  · rintro ((h | h) | h)
    · left; linarith
    · right; linarith
    · exact absurd h this
  · rintro (h | h)
    · left; left; linarith
    · left; right; linarith

/-- **The polynomials of degree two with a given pair of double zeros** form a single line: a
trigonometric polynomial of mean zero with double zeros at two distinct points of the circle is
zero. -/
theorem double_zero_kernel {R : ℝ × U 4} (h1 : R.1 = 0) {a b : ℝ} (hab : gam a ≠ gam b)
    (ha : trig R a = 0) (ha' : dtrig R a = 0) (hb : trig R b = 0) (hb' : dtrig R b = 0) :
    R = 0 := by
  set w0 := R.2 0 * cos a + R.2 1 * sin a with hw0
  set w1 := R.2 1 * cos a - R.2 0 * sin a with hw1
  set w2 := R.2 2 * cos (2 * a) + R.2 3 * sin (2 * a) with hw2
  set w3 := R.2 3 * cos (2 * a) - R.2 2 * sin (2 * a) with hw3
  have rot : ∀ u, trig R (a + u) = R.1 + w0 * cos u + w1 * sin u + w2 * cos (2 * u) +
      w3 * sin (2 * u) := fun u => by
    simp only [trig, hw0, hw1, hw2, hw3, mul_add, cos_add, sin_add]; ring
  have drot : ∀ u, dtrig R (a + u) = -(w0 * sin u) + w1 * cos u - 2 * (w2 * sin (2 * u)) +
      2 * (w3 * cos (2 * u)) := fun u => by
    simp only [dtrig, hw0, hw1, hw2, hw3, mul_add, cos_add, sin_add]; ring
  have e0 := rot 0; have e0' := drot 0
  simp only [add_zero, mul_zero, cos_zero, sin_zero, h1] at e0 e0'
  rw [ha] at e0; rw [ha'] at e0'
  set d := b - a with hd
  have hb2 : trig R (a + d) = 0 := by rw [hd, add_sub_cancel]; exact hb
  have hb2' : dtrig R (a + d) = 0 := by rw [hd, add_sub_cancel]; exact hb'
  rw [rot, h1, cos_two_mul, sin_two_mul] at hb2
  rw [drot, cos_two_mul, sin_two_mul] at hb2'
  set c := cos d; set s := sin d
  have hsc : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq d
  have hc1 : c ≠ 1 := by
    intro h; apply hab; symm; apply cos_sub_eq_one_iff.1; rw [← hd] at *; exact h
  have hcm : -1 ≤ c := neg_one_le_cos d
  have hw2e : w2 = -w0 := by linarith
  have hw1e : w1 = -2 * w3 := by linarith
  rw [hw2e, hw1e] at hb2 hb2'
  have hx : w0 * (-2 * (1 - c) ^ 2 * (c + 2)) = 0 := by
    first
    | linear_combination (4 * c ^ 2 - 2 * c - 2) * hb2 - (2 * s * (c - 1)) * hb2' +
        (w0 * 2 * (c - 1) * (4 * c - 1)) * hsc
    | linear_combination (4 * c ^ 2 - 2 * c - 2) * hb2 - (2 * s * (c - 1)) * hb2' -
        (w0 * 2 * (c - 1) * (4 * c - 1)) * hsc
    | linear_combination (-(4 * c ^ 2 - 2 * c - 2)) * hb2 + (2 * s * (c - 1)) * hb2' +
        (w0 * 2 * (c - 1) * (4 * c - 1)) * hsc
    | linear_combination (-(4 * c ^ 2 - 2 * c - 2)) * hb2 + (2 * s * (c - 1)) * hb2' -
        (w0 * 2 * (c - 1) * (4 * c - 1)) * hsc
  have hne : -2 * (1 - c) ^ 2 * (c + 2) ≠ 0 := by
    have : (1 - c) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hc1))
    have : c + 2 ≠ 0 := by linarith
    positivity
  have x0 : w0 = 0 := (mul_eq_zero.1 hx).resolve_right hne
  rw [x0] at hb2 hb2'
  have y0 : w3 = 0 := by
    by_cases hs : s = 0
    · have hcm1 : c = -1 := by
        have : c ^ 2 = 1 := by rw [hs] at hsc; linarith
        have h' : (c - 1) * (c + 1) = 0 := by nlinarith
        rcases mul_eq_zero.1 h' with h | h
        · exact absurd (by linarith) hc1
        · linarith
      rw [hs, hcm1] at hb2'; linarith
    · have : w3 * (2 * s * (c - 1)) = 0 := by linear_combination hb2
      have h2 : 2 * s * (c - 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hs) (sub_ne_zero.2 hc1)
      exact (mul_eq_zero.1 this).resolve_right h2
  have ca := sin_sq_add_cos_sq a
  have c2a := sin_sq_add_cos_sq (2 * a)
  have r0 : R.2 0 = 0 := by
    have : R.2 0 = w0 * cos a - w1 * sin a := by rw [hw0, hw1]; linear_combination (-R.2 0) * ca
    rw [this, x0, hw1e, y0]; ring
  have r1 : R.2 1 = 0 := by
    have : R.2 1 = w0 * sin a + w1 * cos a := by rw [hw0, hw1]; linear_combination (-R.2 1) * ca
    rw [this, x0, hw1e, y0]; ring
  have r2 : R.2 2 = 0 := by
    have : R.2 2 = w2 * cos (2 * a) - w3 * sin (2 * a) := by
      rw [hw2, hw3]; linear_combination (-R.2 2) * c2a
    rw [this, hw2e, x0, y0]; ring
  have r3 : R.2 3 = 0 := by
    have : R.2 3 = w2 * sin (2 * a) + w3 * cos (2 * a) := by
      rw [hw2, hw3]; linear_combination (-R.2 3) * c2a
    rw [this, hw2e, x0, y0]; ring
  ext
  · exact h1
  · rename_i k; fin_cases k <;> simp [r0, r1, r2, r3]

theorem trig_sub (e f : ℝ × U 4) (t : ℝ) : trig (e - f) t = trig e t - trig f t := by
  simp [trig]; ring

theorem dtrig_sub (e f : ℝ × U 4) (t : ℝ) : dtrig (e - f) t = dtrig e t - dtrig f t := by
  simp [dtrig]; ring

theorem trig_nonneg_of_mem {e : ℝ × U 4} (hnn : ∀ x ∈ curveHull, 0 ≤ affEval e x) (t : ℝ) :
    0 ≤ trig e t := by rw [← affEval_gam]; exact hnn _ (gam_mem t)

/-- **Classification of the supports with two zeros.** A normalized support at `0` vanishing at
`gam a ≠ gam b` is `Phi a b`. -/
theorem eq_Phi {e : ℝ × U 4} (hnn : ∀ x ∈ curveHull, 0 ≤ affEval e x) (h1 : e.1 = 1) {a b : ℝ}
    (hab : gam a ≠ gam b) (ha : trig e a = 0) (hb : trig e b = 0) : e = Phi a b := by
  have hnt := trig_nonneg_of_mem hnn
  have hR := double_zero_kernel (R := e - Phi a b) (by simp [Phi, h1]) hab
    (by rw [trig_sub, ha, trig_Phi_eq_zero.2 (Or.inl rfl), sub_zero])
    (by rw [dtrig_sub, dtrig_eq_zero_of_min hnt ha,
      dtrig_eq_zero_of_min (trig_Phi_nonneg a b) (trig_Phi_eq_zero.2 (Or.inl rfl)), sub_zero])
    (by rw [trig_sub, hb, trig_Phi_eq_zero.2 (Or.inr rfl), sub_zero])
    (by rw [dtrig_sub, dtrig_eq_zero_of_min hnt hb,
      dtrig_eq_zero_of_min (trig_Phi_nonneg a b) (trig_Phi_eq_zero.2 (Or.inr rfl)), sub_zero])
  exact sub_eq_zero.1 hR

theorem Phi_mem {a b : ℝ} (hab : gam a ≠ gam b) : Phi a b ∈ supportFamily curveHull 0 := by
  refine ⟨fun x hx => hull_nonneg (trig_Phi_nonneg a b) hx, by simp [affEval, Phi], gam a, ?_,
    gam b, ?_, hab, ?_, ?_⟩
  · rw [extremePoints_curveHull]; exact ⟨a, rfl⟩
  · rw [extremePoints_curveHull]; exact ⟨b, rfl⟩
  · rw [affEval_gam]; exact trig_Phi_eq_zero.2 (Or.inl rfl)
  · rw [affEval_gam]; exact trig_Phi_eq_zero.2 (Or.inr rfl)

/-- **The support family of the moment curve at its mean** is the image of the pairs of distinct
points of the circle under `Phi`. -/
theorem supportFamily_curve :
    supportFamily curveHull 0 = {e | ∃ a b : ℝ, gam a ≠ gam b ∧ e = Phi a b} := by
  ext e
  constructor
  · rintro ⟨hnn, hc, p, hp, q, hq, hpq, hzp, hzq⟩
    rw [extremePoints_curveHull] at hp hq
    obtain ⟨a, rfl⟩ := hp; obtain ⟨b, rfl⟩ := hq
    rw [affEval_gam] at hzp hzq
    have h1 : e.1 = 1 := by simpa [affEval] using hc
    exact ⟨a, b, hpq, eq_Phi hnn h1 hpq hzp hzq⟩
  · rintro ⟨a, b, hab, rfl⟩; exact Phi_mem hab

theorem Phi_congr {a b a' b' : ℝ} (ha : gam a = gam a') (hb : gam b = gam b') :
    Phi a b = Phi a' b' := by
  obtain ⟨ca, sa⟩ := gam_eq_iff.1 ha
  obtain ⟨cb, sb⟩ := gam_eq_iff.1 hb
  have h1 : cos (a - b) = cos (a' - b') := by rw [cos_sub, cos_sub, ca, sa, cb, sb]
  have h2 : cos (a + b) = cos (a' + b') := by rw [cos_add, cos_add, ca, sa, cb, sb]
  have h3 : sin (a + b) = sin (a' + b') := by rw [sin_add, sin_add, ca, sa, cb, sb]
  simp only [Phi, den, numLin, h1, h2, h3, ca, sa, cb, sb]

theorem Phi_symm (a b : ℝ) : Phi a b = Phi b a := by
  simp only [Phi, den, numLin, add_comm a b, add_comm (cos a), add_comm (sin a)]
  rw [show a - b = -(b - a) by ring, cos_neg]

theorem zeros_Phi {a b t : ℝ} : affEval (Phi a b) (gam t) = 0 ↔ gam t = gam a ∨ gam t = gam b := by
  rw [affEval_gam]; exact trig_Phi_eq_zero

/-- `Phi` depends exactly on the unordered pair `{gam a, gam b}`. -/
theorem Phi_eq_iff {a b a' b' : ℝ} (hab : gam a ≠ gam b) :
    Phi a b = Phi a' b' ↔
      (gam a = gam a' ∧ gam b = gam b') ∨ (gam a = gam b' ∧ gam b = gam a') := by
  constructor
  · intro h
    have za := zeros_Phi.1 (h ▸ zeros_Phi.2 (Or.inl rfl) : affEval (Phi a' b') (gam a) = 0)
    have zb := zeros_Phi.1 (h ▸ zeros_Phi.2 (Or.inr rfl) : affEval (Phi a' b') (gam b) = 0)
    rcases za with h1 | h1 <;> rcases zb with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hab
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Phi_congr h1 h2
    · rw [Phi_congr h1 h2, Phi_symm]

/-- **Hypothesis (a) holds, for all pairs**: every two distinct extreme points share a support. -/
theorem all_pairs_share {p q : U 4} (hp : p ∈ curveHull.extremePoints ℝ)
    (hq : q ∈ curveHull.extremePoints ℝ) (hpq : p ≠ q) : SharedSupport curveHull 0 p q := by
  rw [extremePoints_curveHull] at hp hq
  obtain ⟨a, rfl⟩ := hp; obtain ⟨b, rfl⟩ := hq
  exact ⟨Phi a b, Phi_mem hpq, zeros_Phi.2 (Or.inl rfl), zeros_Phi.2 (Or.inr rfl)⟩

theorem nearPairs_curve : NearPairs curveHull 0 :=
  ⟨univ, isOpen_univ, fun _ _ => trivial, fun _ hp _ hq _ hpq => all_pairs_share hp hq hpq⟩

/-- The limit functional at a coincident pair: its polynomial is `(2/3)(1 - cos(t - a))²`. -/
theorem trig_Phi_diag (a t : ℝ) : trig (Phi a a) t = 2 / 3 * (1 - cos (t - a)) ^ 2 := by
  rw [trig_Phi]; simp [den]; ring

theorem Phi_diag_not_mem (a : ℝ) : Phi a a ∉ supportFamily curveHull 0 := by
  rintro ⟨-, -, p, hp, q, hq, hpq, hzp, hzq⟩
  rw [extremePoints_curveHull] at hp hq
  obtain ⟨s, rfl⟩ := hp; obtain ⟨u, rfl⟩ := hq
  have h1 := zeros_Phi.1 hzp; have h2 := zeros_Phi.1 hzq
  simp only [or_self] at h1 h2
  exact hpq (h1.trans h2.symm)

theorem continuous_Phi (a : ℝ) : Continuous (Phi a) := by
  refine continuous_const.prodMk ((?_ : Continuous fun b => (den a b)⁻¹).smul
    (?_ : Continuous (numLin a)))
  · have hc : Continuous fun b => den a b := by unfold den; fun_prop
    exact hc.inv₀ fun b => (den_pos a b).ne'
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp [numLin] <;> fun_prop

theorem gam_ne_of_small {a h : ℝ} (h0 : 0 < h) (h1 : h < π) : gam (a + h) ≠ gam a := by
  rw [Ne, ← cos_sub_eq_one_iff, add_sub_cancel_left]
  intro hc
  have := sin_pos_of_pos_of_lt_pi h0 h1
  have := sin_sq_add_cos_sq h
  rw [hc] at this; nlinarith

/-- **The support family is not compact**: as `b → a` its members tend to `Phi a a`, which has a
single zero and so lies outside the family. -/
theorem tendsto_Phi_diag (a : ℝ) :
    Tendsto (fun h => Phi a (a + h)) (𝓝[>] 0) (𝓝 (Phi a a)) := by
  have : Tendsto (fun h => a + h) (𝓝[>] 0) (𝓝 a) := by
    have h : Tendsto (fun h : ℝ => a + h) (𝓝[>] 0) (𝓝 (a + 0)) :=
      ((continuous_const.add continuous_id : Continuous fun h : ℝ => a + h).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  exact ((continuous_Phi a).tendsto a).comp this

theorem curve_family_not_closed : ¬ IsClosed (supportFamily curveHull 0) := by
  intro hc
  apply Phi_diag_not_mem 0
  refine hc.mem_of_tendsto (tendsto_Phi_diag 0) ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with h hh
  rw [Phi_symm]
  exact Phi_mem (gam_ne_of_small hh.1 hh.2)

theorem curve_family_not_compact : ¬ IsCompact (supportFamily curveHull 0) :=
  fun h => curve_family_not_closed h.isClosed

end ProjectiveFaces.MomentCurve
