module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absorption on nested radii

A bounded function `X` on an interval `[r₀, R₀]` satisfying `X r ≤ θ X R + A / (R - r)^b` for all
`r₀ ≤ r < R ≤ R₀`, with `θ 2^b < 1`, is bounded at `r₀` by `2^b A / ((1 - θ 2^b) (R₀ - r₀)^b)`.
The proof takes the supremum of the weighted function `(R₀ - t)^b X t` over `[r₀, R₀)` and compares
each radius `t` with the midpoint `(t + R₀) / 2`.

This is the standard iteration lemma for interior estimates; see M. Giaquinta and L. Martinazzi,
*An Introduction to the Regularity Theory for Elliptic Systems, Harmonic Maps and Minimal Graphs*,
Lemma 8.18 (the version with `θ < 1` arbitrary uses a geometric sequence of radii; the version here,
with the midpoint and `θ 2^b < 1`, is the one used in the regularity argument).
-/

@[expose] public section

namespace ProjectiveFaces.Nested

/-- **Absorption on nested radii.** Let `X` be bounded above on `[r₀, R₀]` with `r₀ < R₀`, let
`0 ≤ θ` with `θ 2^b < 1`, and suppose `X r ≤ θ X R + A / (R - r)^b` whenever `r₀ ≤ r < R ≤ R₀`.
Then `X r₀ ≤ 2^b / (1 - θ 2^b) · A / (R₀ - r₀)^b`. -/
theorem absorbSup {X : ℝ → ℝ} {r₀ R₀ θ A : ℝ} {b : ℕ} (hr : r₀ < R₀)
    (hXb : BddAbove (X '' Set.Icc r₀ R₀)) (hθ : 0 ≤ θ) (hθb : θ * 2 ^ b < 1)
    (hstep : ∀ r R, r₀ ≤ r → r < R → R ≤ R₀ → X r ≤ θ * X R + A / (R - r) ^ b) :
    X r₀ ≤ 2 ^ b / (1 - θ * 2 ^ b) * A / (R₀ - r₀) ^ b := by
  obtain ⟨M, hM⟩ := hXb
  have hM' : ∀ t ∈ Set.Icc r₀ R₀, X t ≤ M := fun t ht => hM ⟨t, ht, rfl⟩
  set w : ℝ → ℝ := fun t => (R₀ - t) ^ b * X t with hw
  set S := w '' Set.Ico r₀ R₀ with hS
  have hne : S.Nonempty := ⟨w r₀, r₀, ⟨le_rfl, hr⟩, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨(R₀ - r₀) ^ b * max M 0, ?_⟩
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hpos : 0 ≤ R₀ - t := by linarith
    have hle : (R₀ - t) ^ b ≤ (R₀ - r₀) ^ b := pow_le_pow_left₀ hpos (by linarith) b
    calc w t = (R₀ - t) ^ b * X t := rfl
      _ ≤ (R₀ - t) ^ b * max M 0 :=
          mul_le_mul_of_nonneg_left ((hM' t ⟨ht0, ht1.le⟩).trans (le_max_left _ _))
            (pow_nonneg hpos b)
      _ ≤ (R₀ - r₀) ^ b * max M 0 := mul_le_mul_of_nonneg_right hle (le_max_right _ _)
  set Φ := sSup S with hΦ
  have hmem : ∀ t ∈ Set.Ico r₀ R₀, w t ≤ Φ := fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩
  -- Each weighted value is bounded by `θ 2^b Φ + 2^b A`.
  have hkey : ∀ t ∈ Set.Ico r₀ R₀, w t ≤ θ * 2 ^ b * Φ + 2 ^ b * A := by
    rintro t ⟨ht0, ht1⟩
    set R := (t + R₀) / 2 with hR
    have htR : t < R := by rw [hR]; linarith
    have hRR : R ≤ R₀ := by rw [hR]; linarith
    have hRmem : R ∈ Set.Ico r₀ R₀ := ⟨by linarith, by rw [hR]; linarith⟩
    have h1 := hstep t R ht0 htR hRR
    have hd : R₀ - t = 2 * (R - t) := by rw [hR]; ring
    have hd' : R₀ - R = R - t := by rw [hR]; ring
    have hRt : 0 < R - t := by linarith
    have hpow : 0 < (R - t) ^ b := pow_pos hRt b
    have hwR : (R₀ - R) ^ b * X R ≤ Φ := hmem R hRmem
    calc w t = (R₀ - t) ^ b * X t := rfl
      _ ≤ (R₀ - t) ^ b * (θ * X R + A / (R - t) ^ b) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) b)
      _ = θ * 2 ^ b * ((R₀ - R) ^ b * X R) + 2 ^ b * A := by
          rw [hd, hd', mul_pow]; field_simp
      _ ≤ θ * 2 ^ b * Φ + 2 ^ b * A := by
          gcongr
  have hΦle : Φ ≤ θ * 2 ^ b * Φ + 2 ^ b * A := csSup_le hne (by
    rintro _ ⟨t, ht, rfl⟩; exact hkey t ht)
  have hpos : 0 < 1 - θ * 2 ^ b := by linarith
  have hΦ' : Φ ≤ 2 ^ b / (1 - θ * 2 ^ b) * A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
  have hd0 : 0 < (R₀ - r₀) ^ b := pow_pos (by linarith) b
  have hw0 : (R₀ - r₀) ^ b * X r₀ ≤ Φ := hmem r₀ ⟨le_rfl, hr⟩
  rw [le_div_iff₀ hd0]
  linarith [mul_comm ((R₀ - r₀) ^ b) (X r₀)]

end ProjectiveFaces.Nested
