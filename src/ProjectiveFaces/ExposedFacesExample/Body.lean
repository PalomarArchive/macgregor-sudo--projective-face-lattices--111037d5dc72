module

public import ProjectiveFaces.FreeJoin.Lattice
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Intrinsic

/-!
# A convex body whose exposed faces form a modular lattice: the body

Points of `ℝ³` are triples `(x, (y, z))` in `ℝ × ℝ × ℝ`. Write `ρ = √(x² + y²)` and consider
```
K = {(x, y, z) : ρ ≤ 2, max(0, ρ - 1)² ≤ z ≤ 2 - ρ²/4}.
```
This file defines `K` (`Kex`) and its bottom disc `D = {ρ ≤ 1, z = 0}` (`disc`), and proves the
elementary facts: `K` is a compact convex set with nonempty interior, `D ⊆ K` is the set of points
of `K` with `z = 0`, and `D` is exposed by the functional `z`. The points of `K` where both
inequalities on `z` are strict form an open subset of `K`, hence lie in its interior.

The triangle inequality and homogeneity of `ρ` are proved directly (Cauchy–Schwarz in the plane).
-/

@[expose] public section

open Set

namespace ProjectiveFaces.ExposedFacesExample

/-- Points of `ℝ³`, written `(x, (y, z))`. -/
abbrev R3 := ℝ × ℝ × ℝ

/-- The horizontal radius `ρ = √(x² + y²)`. -/
noncomputable def rho (p : R3) : ℝ := Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)

/-- The body `K = {ρ ≤ 2, max(0, ρ - 1)² ≤ z ≤ 2 - ρ²/4}`. -/
def Kex : Set R3 :=
  {p | rho p ≤ 2 ∧ (max 0 (rho p - 1)) ^ 2 ≤ p.2.2 ∧ p.2.2 ≤ 2 - rho p ^ 2 / 4}

/-- The bottom disc `D = {ρ ≤ 1, z = 0}`. -/
def disc : Set R3 := {p | rho p ≤ 1 ∧ p.2.2 = 0}

/-- The points of `ℝ³` where both inequalities on `z` are strict. -/
def strictPart : Set R3 :=
  {p | (max 0 (rho p - 1)) ^ 2 < p.2.2 ∧ p.2.2 < 2 - rho p ^ 2 / 4}

/-- The top point `(0, 0, 2)`. -/
def topPt : R3 := (0, 0, 2)

/-- The rim point `(1, 0, 0)` of the disc. -/
def rimPt : R3 := (1, 0, 0)

/-- The linear functional `(x, y, z) ↦ a x + b y + c z`. -/
noncomputable def lin3 (a b c : ℝ) : StrongDual ℝ R3 :=
  a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    b • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] theorem lin3_apply (a b c : ℝ) (p : R3) :
    lin3 a b c p = a * p.1 + b * p.2.1 + c * p.2.2 := by
  simp [lin3]

/-- Every continuous linear functional on `ℝ³` is `lin3` of its values on the standard basis. -/
theorem strongDual_apply (l : StrongDual ℝ R3) (p : R3) :
    l p = p.1 * l (1, 0, 0) + p.2.1 * l (0, 1, 0) + p.2.2 * l (0, 0, 1) := by
  have hp : p = p.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + p.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      p.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hp]
  simp only [map_add, map_smul, smul_eq_mul]

/-! ### The radius -/

theorem rho_nonneg (p : R3) : 0 ≤ rho p := Real.sqrt_nonneg _

theorem rho_sq (p : R3) : rho p ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem continuous_rho : Continuous rho := by
  unfold rho; fun_prop

/-- Cauchy–Schwarz in the plane. -/
theorem inner_le_rho_mul (p q : R3) : p.1 * q.1 + p.2.1 * q.2.1 ≤ rho p * rho q := by
  have h : (p.1 * q.1 + p.2.1 * q.2.1) ^ 2 ≤ (rho p * rho q) ^ 2 := by
    rw [mul_pow, rho_sq, rho_sq]
    nlinarith [sq_nonneg (p.1 * q.2.1 - p.2.1 * q.1)]
  have h0 : 0 ≤ rho p * rho q := mul_nonneg (rho_nonneg p) (rho_nonneg q)
  by_contra hc
  push Not at hc
  nlinarith

theorem rho_add_le (p q : R3) : rho (p + q) ≤ rho p + rho q := by
  have hcs := inner_le_rho_mul p q
  have h0 : 0 ≤ rho p + rho q := add_nonneg (rho_nonneg p) (rho_nonneg q)
  have hs : rho (p + q) ^ 2 ≤ (rho p + rho q) ^ 2 := by
    rw [rho_sq]
    simp only [Prod.fst_add, Prod.snd_add]
    nlinarith [rho_sq p, rho_sq q]
  by_contra hc
  push Not at hc
  nlinarith [rho_nonneg (p + q)]

theorem rho_smul (c : ℝ) (p : R3) : rho (c • p) = |c| * rho p := by
  unfold rho
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * p.1) ^ 2 + (c * p.2.1) ^ 2 = c ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem rho_comb (a b : ℝ) (p q : R3) : rho (a • p + b • q) ≤ |a| * rho p + |b| * rho q := by
  calc rho (a • p + b • q) ≤ rho (a • p) + rho (b • q) := rho_add_le _ _
    _ = |a| * rho p + |b| * rho q := by rw [rho_smul, rho_smul]

/-! ### Membership -/

theorem max_sq_le_of_mem {p : R3} (hp : p ∈ Kex) : (max 0 (rho p - 1)) ^ 2 ≤ p.2.2 := hp.2.1

theorem z_nonneg_of_mem {p : R3} (hp : p ∈ Kex) : 0 ≤ p.2.2 :=
  le_trans (sq_nonneg _) hp.2.1

theorem upper_of_mem {p : R3} (hp : p ∈ Kex) : p.2.2 ≤ 2 - (p.1 ^ 2 + p.2.1 ^ 2) / 4 := by
  have := hp.2.2; rwa [rho_sq] at this

/-- The condition `ρ ≤ 2` is implied by the other two strict-or-not inequalities. -/
theorem rho_le_two_of {p : R3} (h : (max 0 (rho p - 1)) ^ 2 ≤ 2 - rho p ^ 2 / 4) :
    rho p ≤ 2 := by
  have hm : rho p - 1 ≤ max 0 (rho p - 1) := le_max_right _ _
  by_contra hc
  push Not at hc
  have h1 : (rho p - 1) ^ 2 ≤ (max 0 (rho p - 1)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hm 2
  nlinarith

theorem disc_subset : disc ⊆ Kex := by
  rintro p ⟨h1, h0⟩
  have hm : max 0 (rho p - 1) = 0 := max_eq_left (by linarith)
  have hr := rho_nonneg p
  refine ⟨by linarith, by rw [hm, h0]; norm_num, ?_⟩
  rw [h0]; nlinarith

theorem rho_le_one_of_z_eq_zero {p : R3} (hp : p ∈ Kex) (h0 : p.2.2 = 0) : rho p ≤ 1 := by
  have h := max_sq_le_of_mem hp
  rw [h0] at h
  have hm : rho p - 1 ≤ max 0 (rho p - 1) := le_max_right _ _
  have hm0 : 0 ≤ max 0 (rho p - 1) := le_max_left _ _
  nlinarith

theorem disc_eq : disc = {p ∈ Kex | p.2.2 = 0} := by
  ext p
  refine ⟨fun hp => ⟨disc_subset hp, hp.2⟩, fun ⟨hp, h0⟩ => ⟨rho_le_one_of_z_eq_zero hp h0, h0⟩⟩

/-! ### Convexity, compactness, interior -/

theorem kex_convex : Convex ℝ Kex := by
  intro p hp q hq a b ha hb hab
  have hr : rho (a • p + b • q) ≤ a * rho p + b * rho q := by
    have := rho_comb a b p q
    rwa [abs_of_nonneg ha, abs_of_nonneg hb] at this
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  rw [rho_sq] at hp3 hq3
  set s := max 0 (rho p - 1) with hs
  set t := max 0 (rho q - 1) with ht
  have hs0 : 0 ≤ s := le_max_left _ _
  have ht0 : 0 ≤ t := le_max_left _ _
  have hs1 : rho p - 1 ≤ s := le_max_right _ _
  have ht1 : rho q - 1 ≤ t := le_max_right _ _
  have hz : (a • p + b • q).2.2 = a * p.2.2 + b * q.2.2 := by simp
  refine ⟨by nlinarith, ?_, ?_⟩
  · rw [hz]
    have hm : max 0 (rho (a • p + b • q) - 1) ≤ a * s + b * t :=
      max_le (by positivity) (by nlinarith)
    have h1 : (max 0 (rho (a • p + b • q) - 1)) ^ 2 ≤ (a * s + b * t) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hm 2
    have h2 : (a * s + b * t) ^ 2 ≤ a * s ^ 2 + b * t ^ 2 := by
      have : b = 1 - a := by linarith
      subst this
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s - t))]
    nlinarith
  · rw [hz, rho_sq]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.1 - q.1)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.2.1 - q.2.1))]

theorem kex_isClosed : IsClosed Kex := by
  have hr := continuous_rho
  show IsClosed ({p : R3 | rho p ≤ 2} ∩
    ({p : R3 | (max 0 (rho p - 1)) ^ 2 ≤ p.2.2} ∩ {p : R3 | p.2.2 ≤ 2 - rho p ^ 2 / 4}))
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

theorem kex_subset_box : Kex ⊆ Icc ((-2 : ℝ), (-2 : ℝ), (0 : ℝ)) (2, 2, 2) := by
  intro p hp
  have h1 := hp.1
  have hz0 := z_nonneg_of_mem hp
  have hzu := upper_of_mem hp
  have hsq := rho_sq p
  have hr := rho_nonneg p
  have h4 : p.1 ^ 2 + p.2.1 ^ 2 ≤ 4 := by nlinarith
  simp only [mem_Icc]
  refine ⟨⟨by nlinarith [sq_nonneg p.2.1], by nlinarith [sq_nonneg p.1], hz0⟩,
    ⟨by nlinarith [sq_nonneg p.2.1], by nlinarith [sq_nonneg p.1], by nlinarith⟩⟩

theorem kex_isCompact : IsCompact Kex :=
  isCompact_Icc.of_isClosed_subset kex_isClosed kex_subset_box

theorem strictPart_subset : strictPart ⊆ Kex := by
  rintro p ⟨h1, h2⟩
  exact ⟨rho_le_two_of (le_of_lt (h1.trans h2)), h1.le, h2.le⟩

theorem strictPart_isOpen : IsOpen strictPart := by
  have hr := continuous_rho
  show IsOpen ({p : R3 | (max 0 (rho p - 1)) ^ 2 < p.2.2} ∩ {p : R3 | p.2.2 < 2 - rho p ^ 2 / 4})
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem strictPart_subset_interior : strictPart ⊆ interior Kex :=
  interior_maximal strictPart_subset strictPart_isOpen

theorem kex_interior_nonempty : (interior Kex).Nonempty := by
  refine ⟨(0, 0, 1), strictPart_subset_interior ⟨?_, ?_⟩⟩
  · have : rho ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = 0 := by simp [rho]
    rw [this]; norm_num
  · have : rho ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = 0 := by simp [rho]
    rw [this]; norm_num

/-! ### The disc is an exposed face -/

theorem disc_convex : Convex ℝ disc := by
  rw [disc_eq]
  intro p hp q hq a b ha hb hab
  refine ⟨kex_convex hp.1 hq.1 ha hb hab, ?_⟩
  simp [hp.2, hq.2]

/-- The disc is exposed by the functional `z` (it is the set where `-z` is maximal on `K`). -/
theorem disc_isExposed : IsExposed ℝ Kex disc := by
  intro _
  refine ⟨lin3 0 0 (-1), ?_⟩
  ext p
  simp only [mem_ofPred_eq, lin3_apply, zero_mul, zero_add]
  constructor
  · intro hp
    refine ⟨disc_subset hp, fun y hy => ?_⟩
    rw [hp.2]; nlinarith [z_nonneg_of_mem hy]
  · rintro ⟨hp, hmax⟩
    have h0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ Kex := disc_subset ⟨by simp [rho], rfl⟩
    have := hmax _ h0
    have hz := z_nonneg_of_mem hp
    rw [disc_eq]
    exact ⟨hp, by simp at this; linarith⟩

theorem disc_isExtreme : IsExtreme ℝ Kex disc := disc_isExposed.isExtreme

theorem zero_mem_disc : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ disc := ⟨by simp [rho], rfl⟩

theorem rho_rimPt : rho rimPt = 1 := by simp [rho, rimPt]

theorem rimPt_mem_disc : rimPt ∈ disc := ⟨rho_rimPt.le, rfl⟩

theorem topPt_mem : topPt ∈ Kex := by
  have : rho topPt = 0 := by simp [rho, topPt]
  refine ⟨?_, ?_, ?_⟩ <;> rw [this] <;> norm_num [topPt]

theorem topPt_not_mem_disc : topPt ∉ disc := fun h => by
  have := h.2; norm_num [topPt] at this

end ProjectiveFaces.ExposedFacesExample
