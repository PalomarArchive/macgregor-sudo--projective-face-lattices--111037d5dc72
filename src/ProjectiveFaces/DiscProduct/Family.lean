module

public import ProjectiveFaces.DiscProduct.Body
public import ProjectiveFaces.SupportBase

/-!
# The product of two discs: its support family

For `K = D × D` and `c = 0` the normalized supports with two distinct zeros on the torus are the
functionals `1 - a·x` and `1 - b·y` with `|a| = 1` or `|b| = 1`: two disjoint circles, a compact
smooth curve. A functional `1 - a·x - b·y` with `a, b` both nonzero vanishes at one point of the
torus only, so two points of the torus differing in both coordinates share no support, however
close they are. Hence hypothesis (b) of the theorem on nearby supporting hyperplanes holds and
hypothesis (a) fails.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.DiscProduct

open ProjectiveFacesTargets ProjectiveFaces.SupportBase Set
open scoped ContDiff

/-- The circle `{1 - a·x : |a| = 1}` of functionals depending on the first disc only. -/
def fam1 : Set (ℝ × U 4) := {e | e.1 = 1 ∧ e.2 0 ^ 2 + e.2 1 ^ 2 = 1 ∧ e.2 2 = 0 ∧ e.2 3 = 0}

/-- The circle `{1 - b·y : |b| = 1}` of functionals depending on the second disc only. -/
def fam2 : Set (ℝ × U 4) := {e | e.1 = 1 ∧ e.2 0 = 0 ∧ e.2 1 = 0 ∧ e.2 2 ^ 2 + e.2 3 ^ 2 = 1}

theorem affEval_four (e : ℝ × U 4) (x : U 4) :
    affEval e x = e.1 + (e.2 0 * x 0 + e.2 1 * x 1 + e.2 2 * x 2 + e.2 3 * x 3) := by
  simp [affEval, Fin.sum_univ_four]

/-- A linear function on the unit disc maximal at a unit vector `u` is a nonnegative multiple of
`⟨u, ·⟩`. -/
theorem disc_max {b0 b1 u0 u1 : ℝ} (hu : u0 ^ 2 + u1 ^ 2 = 1)
    (h : ∀ y0 y1 : ℝ, y0 ^ 2 + y1 ^ 2 ≤ 1 → b0 * y0 + b1 * y1 ≤ b0 * u0 + b1 * u1) :
    b0 = (b0 * u0 + b1 * u1) * u0 ∧ b1 = (b0 * u0 + b1 * u1) * u1 ∧ 0 ≤ b0 * u0 + b1 * u1 := by
  set β := b0 * u0 + b1 * u1 with hβ
  set γ := -b0 * u1 + b1 * u0 with hγ
  have hβ0 : 0 ≤ β := by
    have := h (-u0) (-u1) (by nlinarith); nlinarith
  have hγ0 : γ = 0 := by
    by_contra hne
    set s := 1 / (|β| + |γ| + 1) with hs
    have hden : 0 < |β| + |γ| + 1 := by positivity
    have hs0 : 0 < s := by rw [hs]; positivity
    have hs1 : s * (|β| + |γ| + 1) = 1 := by rw [hs]; field_simp
    set t := s * γ with ht
    have htγ : |t| ≤ 1 := by
      rw [ht, abs_mul, abs_of_pos hs0]; nlinarith [abs_nonneg β, abs_nonneg γ]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    have key := h ((1 - t ^ 2) * u0 - t * u1) ((1 - t ^ 2) * u1 + t * u0) (by
      have : ((1 - t ^ 2) * u0 - t * u1) ^ 2 + ((1 - t ^ 2) * u1 + t * u0) ^ 2 =
          (1 - t ^ 2) ^ 2 + t ^ 2 := by linear_combination ((1 - t ^ 2) ^ 2 + t ^ 2) * hu
      rw [this]; nlinarith [sq_nonneg t])
    -- `key` reads `t γ ≤ t² β`
    have k2 : t * γ ≤ t ^ 2 * β := by nlinarith [key]
    have hγ2 : 0 < γ ^ 2 := by positivity
    have hsβ : s * β < 1 := by nlinarith [le_abs_self β, abs_nonneg γ]
    have : s * γ ^ 2 ≤ s ^ 2 * γ ^ 2 * β := by rw [ht] at k2; nlinarith [k2]
    have : 1 ≤ s * β := by
      have h' : s * γ ^ 2 * 1 ≤ s * γ ^ 2 * (s * β) := by nlinarith
      exact le_of_mul_le_mul_left h' (by positivity)
    linarith
  refine ⟨?_, ?_, hβ0⟩
  · have : b0 = β * u0 - γ * u1 := by rw [hβ, hγ]; linear_combination (-b0) * hu
    rw [this, hγ0]; ring
  · have : b1 = β * u1 + γ * u0 := by rw [hβ, hγ]; linear_combination (-b1) * hu
    rw [this, hγ0]; ring

/-- At a zero `p` on the torus of a functional nonnegative on `D × D` with constant term one,
the two linear blocks are nonnegative multiples `α, β` of the two coordinates of `p`, and
`α + β = 1`. -/
theorem block_form {e : ℝ × U 4} (h1 : e.1 = 1) (hnn : ∀ x ∈ discs, 0 ≤ affEval e x)
    {p : U 4} (hp : p ∈ torus) (hz : affEval e p = 0) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ -e.2 0 = α * p 0 ∧ -e.2 1 = α * p 1 ∧
      -e.2 2 = β * p 2 ∧ -e.2 3 = β * p 3 := by
  rw [affEval_four, h1] at hz
  have hA := disc_max (b0 := -e.2 0) (b1 := -e.2 1) hp.1 fun y0 y1 hy => by
    have := hnn ![y0, y1, p 2, p 3] ⟨by simpa [r1] using hy, by simpa [r2] using hp.2.le⟩
    rw [affEval_four, h1] at this; simp at this; linarith
  have hB := disc_max (b0 := -e.2 2) (b1 := -e.2 3) hp.2 fun y0 y1 hy => by
    have := hnn ![p 0, p 1, y0, y1] ⟨by simpa [r1] using hp.1.le, by simpa [r2] using hy⟩
    rw [affEval_four, h1] at this; simp at this; linarith
  refine ⟨_, _, hA.2.2, hB.2.2, by linarith, hA.1, hA.2.1, hB.1, hB.2.1⟩

/-- The scale `α` is determined by the block: `α² = |a|²`. -/
theorem scale_eq {a0 a1 α α' x0 x1 y0 y1 : ℝ} (hx : x0 ^ 2 + x1 ^ 2 = 1)
    (hy : y0 ^ 2 + y1 ^ 2 = 1) (hα : 0 ≤ α) (hα' : 0 ≤ α') (h0 : a0 = α * x0)
    (h1 : a1 = α * x1) (h0' : a0 = α' * y0) (h1' : a1 = α' * y1) : α = α' := by
  have e1 : α ^ 2 = a0 ^ 2 + a1 ^ 2 := by rw [h0, h1]; linear_combination (-α ^ 2) * hx
  have e2 : α' ^ 2 = a0 ^ 2 + a1 ^ 2 := by rw [h0', h1']; linear_combination (-α' ^ 2) * hy
  nlinarith [sq_nonneg (α - α'), sq_nonneg (α + α')]

/-- **Single zero of a mixed functional.** If a functional nonnegative on `D × D` with constant
term one has both linear blocks nonzero, then it vanishes at no two distinct points of the
torus. -/
theorem mixed_single_zero {e : ℝ × U 4} (h1 : e.1 = 1) (hnn : ∀ x ∈ discs, 0 ≤ affEval e x)
    (ha : (e.2 0, e.2 1) ≠ (0, 0)) (hb : (e.2 2, e.2 3) ≠ (0, 0)) {p q : U 4} (hp : p ∈ torus)
    (hq : q ∈ torus) (hzp : affEval e p = 0) (hzq : affEval e q = 0) : p = q := by
  obtain ⟨α, β, hα, hβ, hαβ, a0, a1, b0, b1⟩ := block_form h1 hnn hp hzp
  obtain ⟨α', β', hα', hβ', hαβ', a0', a1', b0', b1'⟩ := block_form h1 hnn hq hzq
  have hαα := scale_eq hp.1 hq.1 hα hα' a0 a1 a0' a1'
  have hββ := scale_eq hp.2 hq.2 hβ hβ' b0 b1 b0' b1'
  subst hαα hββ
  have hαpos : α ≠ 0 := by
    rintro rfl; apply ha; simp only [zero_mul] at a0 a1; ext <;> simp <;> linarith
  have hβpos : β ≠ 0 := by
    rintro rfl; apply hb; simp only [zero_mul] at b0 b1; ext <;> simp <;> linarith
  funext i
  fin_cases i
  · show p 0 = q 0; exact mul_left_cancel₀ hαpos (by rw [← a0, ← a0'])
  · show p 1 = q 1; exact mul_left_cancel₀ hαpos (by rw [← a1, ← a1'])
  · show p 2 = q 2; exact mul_left_cancel₀ hβpos (by rw [← b0, ← b0'])
  · show p 3 = q 3; exact mul_left_cancel₀ hβpos (by rw [← b1, ← b1'])

theorem affEval_zero_pt (e : ℝ × U 4) : affEval e 0 = e.1 := by simp [affEval]

/-- **The support family of `D × D` at its centre** is the union of the two circles. -/
theorem supportFamily_discs : supportFamily discs 0 = fam1 ∪ fam2 := by
  ext e
  constructor
  · rintro ⟨hnn, hc, p, hp, q, hq, hpq, hzp, hzq⟩
    rw [affEval_zero_pt] at hc
    rw [extremePoints_discs] at hp hq
    by_cases ha : (e.2 0, e.2 1) = (0, 0)
    · simp only [Prod.mk.injEq] at ha
      right
      obtain ⟨α, β, hα, hβ, hαβ, a0, a1, b0, b1⟩ := block_form hc hnn hp hzp
      have hα0 : α = 0 := by
        have e1 : α ^ 2 = 0 := by
          have := hp.1; simp only [r1] at this
          have : α ^ 2 * (p 0 ^ 2 + p 1 ^ 2) = (α * p 0) ^ 2 + (α * p 1) ^ 2 := by ring
          nlinarith [ha.1, ha.2]
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e1
      have hβ1 : β = 1 := by linarith
      refine ⟨hc, ha.1, ha.2, ?_⟩
      have := hp.2; simp only [r2] at this
      rw [hβ1, one_mul] at b0 b1
      rw [← this, ← b0, ← b1]; ring
    · by_cases hb : (e.2 2, e.2 3) = (0, 0)
      · simp only [Prod.mk.injEq] at hb
        left
        obtain ⟨α, β, hα, hβ, hαβ, a0, a1, b0, b1⟩ := block_form hc hnn hp hzp
        have hβ0 : β = 0 := by
          have e1 : β ^ 2 = 0 := by
            have := hp.2; simp only [r2] at this
            nlinarith [hb.1, hb.2]
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e1
        have hα1 : α = 1 := by linarith
        refine ⟨hc, ?_, hb.1, hb.2⟩
        have := hp.1; simp only [r1] at this
        rw [hα1, one_mul] at a0 a1
        rw [← this, ← a0, ← a1]; ring
      · exact absurd (mixed_single_zero hc hnn ha hb hp hq hzp hzq) hpq
  · rintro (⟨h1, hu, h2, h3⟩ | ⟨h1, h0, h1', hu⟩)
    · refine ⟨fun x hx => ?_, by rw [affEval_zero_pt, h1], ?_⟩
      · rw [affEval_four, h1, h2, h3]
        have := pair_le (p0 := -e.2 0) (p1 := -e.2 1) (by linarith [hu]) hx.1
        nlinarith
      · rw [extremePoints_discs]
        refine ⟨![-e.2 0, -e.2 1, 1, 0], ⟨by simp [r1]; linarith, by simp [r2]⟩,
          ![-e.2 0, -e.2 1, -1, 0], ⟨by simp [r1]; linarith, by simp [r2]⟩, ?_, ?_, ?_⟩
        · intro h; have := congrFun h 2; norm_num at this
        · rw [affEval_four, h1, h2, h3]; simp; linarith
        · rw [affEval_four, h1, h2, h3]; simp; linarith
    · refine ⟨fun x hx => ?_, by rw [affEval_zero_pt, h1], ?_⟩
      · rw [affEval_four, h1, h0, h1']
        have := pair_le (p0 := -e.2 2) (p1 := -e.2 3) (by linarith [hu]) hx.2
        nlinarith
      · rw [extremePoints_discs]
        refine ⟨![1, 0, -e.2 2, -e.2 3], ⟨by simp [r1], by simp [r2]; linarith⟩,
          ![-1, 0, -e.2 2, -e.2 3], ⟨by simp [r1], by simp [r2]; linarith⟩, ?_, ?_, ?_⟩
        · intro h; have := congrFun h 0; norm_num at this
        · rw [affEval_four, h1, h0, h1']; simp; linarith
        · rw [affEval_four, h1, h0, h1']; simp; linarith

theorem fam_disjoint : Disjoint fam1 fam2 := by
  rw [Set.disjoint_left]
  rintro e ⟨-, hu, -, -⟩ ⟨-, h0, h1, -⟩
  rw [h0, h1] at hu; norm_num at hu

end ProjectiveFaces.DiscProduct
