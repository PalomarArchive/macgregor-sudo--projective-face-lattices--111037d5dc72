module

public import ProjectiveFaces.Plancherel.Frozen
public import ProjectiveFaces.Nested.Calculus

/-!
# The frozen-coefficient argument for first differences

Let `A` be a constant symbol, injective on rank-one forms, and let `u : V → W` be `C²` with compact support
and `η` a `C²` cutoff with compact support. There is `ε > 0`, depending only on `A`, with the following
property. If on the support of `η` the first difference `δ_h D²u (y) = D²u (y + h) - D²u y` satisfies
`‖A δ_h D²u (y)‖ ≤ ε ‖δ_h D²u (y)‖ + κ ‖h‖` (this is what the equation gives near a point where the
coefficient is frozen), then `∫ ‖η δ_h D²u‖² ≤ K ‖h‖²` with `K` independent of `h`.

Proof: apply the frozen estimate `ProjectiveFaces.Plancherel.frozenL2_integral` to
`w = η (u (· + h) - u)`; the commutator `D²w - η δ_h D²u` is `O(‖h‖)` pointwise with a compactly
supported profile (`norm_hessian_smul_sub_le` and the mean value inequality), and the term
`ε ‖η δ_h D²u‖` is absorbed into the left side.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace ProjectiveFaces.Nested

variable {V W G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W] in
/-- Bound on the second derivative of a compactly supported `C²` map. -/
theorem hessian_norm_bound {u : V → W} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    ∃ K, 0 ≤ K ∧ ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ K := by
  have hc : Continuous fun y => ‖fderiv ℝ (fderiv ℝ u) y‖ :=
    (continuous_norm (E := V →L[ℝ] V →L[ℝ] W)).comp (Plancherel.continuous_hessian hu)
  have hs : HasCompactSupport fun y => ‖fderiv ℝ (fderiv ℝ u) y‖ :=
    (Plancherel.hasCompactSupport_hessian huc).comp_left
      (g := fun B : V →L[ℝ] V →L[ℝ] W => ‖B‖) (by simp [ContinuousLinearMap.opNorm_zero])
  obtain ⟨K, hK0, hK⟩ := exists_bound_of_compact (E := ℝ) hc hs
  exact ⟨K, hK0, fun y => by have := hK y; rw [Real.norm_eq_abs] at this; exact (le_abs_self _).trans this⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W] in
/-- Bound on the first derivative of a compactly supported `C¹` map. -/
theorem fderiv_norm_bound {u : V → W} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    ∃ K, 0 ≤ K ∧ ∀ y, ‖fderiv ℝ u y‖ ≤ K := by
  have hc : Continuous fun y => ‖fderiv ℝ u y‖ :=
    (continuous_norm (E := V →L[ℝ] W)).comp (hu.continuous_fderiv (by norm_num))
  have hs : HasCompactSupport fun y => ‖fderiv ℝ u y‖ :=
    (show HasCompactSupport fun y => fderiv ℝ u y from huc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun B : V →L[ℝ] W => ‖B‖) (by simp)
  obtain ⟨K, hK0, hK⟩ := exists_bound_of_compact (E := ℝ) hc hs
  exact ⟨K, hK0, fun y => by have := hK y; rw [Real.norm_eq_abs] at this; exact (le_abs_self _).trans this⟩

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1000000 in
/-- **Frozen-coefficient estimate for first differences.** -/
theorem firstOrder_core (A : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] G)
    (hA : ∀ ξ : V →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Injective fun c : W => A (ξ.smulRight (ξ.smulRight c))) :
    ∃ ε > 0, ∀ u : V → W, ContDiff ℝ 2 u → HasCompactSupport u →
    ∀ η : V → ℝ, ContDiff ℝ 2 η → HasCompactSupport η →
    ∀ κ : ℝ, 0 ≤ κ → ∃ K : ℝ, ∀ h : V,
      (∀ y, η y ≠ 0 → ‖A (fderiv ℝ (fderiv ℝ u) (y + h) - fderiv ℝ (fderiv ℝ u) y)‖ ≤
        ε * ‖fderiv ℝ (fderiv ℝ u) (y + h) - fderiv ℝ (fderiv ℝ u) y‖ + κ * ‖h‖) →
      ∫ y, ‖η y • (fderiv ℝ (fderiv ℝ u) (y + h) - fderiv ℝ (fderiv ℝ u) y)‖ ^ 2 ≤ K * ‖h‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := Plancherel.frozenL2_integral A hA
  set ε : ℝ := 1 / (4 * (C + 1)) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hCε : 6 * C * ε ^ 2 ≤ 1 / 2 := by
    rw [hε, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨ε, hεpos, fun u hu huc η hη hηc κ hκ => ?_⟩
  -- regularity and bounds on `u` and `η`
  set Du := fderiv ℝ u
  set Hu := fderiv ℝ (fderiv ℝ u)
  have hDu2 : ContDiff ℝ 1 Du := hu.fderiv_right (m := 1) (by norm_num)
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hDu1 : Differentiable ℝ Du := hDu2.differentiable one_ne_zero
  have hHu : Continuous Hu := hDu2.continuous_fderiv one_ne_zero
  have hDuc : Continuous Du := hu.continuous_fderiv (by norm_num)
  obtain ⟨K1, hK10, hK1⟩ := fderiv_norm_bound hu huc
  obtain ⟨K2, hK20, hK2⟩ := hessian_norm_bound hu huc
  set Dη := fderiv ℝ η
  set Hη := fderiv ℝ (fderiv ℝ η)
  have hDηc : Continuous fun y => ‖Dη y‖ :=
    (continuous_norm (E := V →L[ℝ] ℝ)).comp (hη.continuous_fderiv (by norm_num))
  have hHηc : Continuous fun y => ‖Hη y‖ :=
    (continuous_norm (E := V →L[ℝ] V →L[ℝ] ℝ)).comp
      ((hη.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
  have hDηs : HasCompactSupport fun y => ‖Dη y‖ :=
    (show HasCompactSupport fun y => fderiv ℝ η y from hηc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun B : V →L[ℝ] ℝ => ‖B‖) (by exact norm_zero)
  have hHηs : HasCompactSupport fun y => ‖Hη y‖ :=
    (show HasCompactSupport fun y => fderiv ℝ (fderiv ℝ η) y from
      (hηc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).comp_left
      (g := fun B : V →L[ℝ] V →L[ℝ] ℝ => ‖B‖) (by exact norm_zero)
  set ρ : V → ℝ := fun y => 2 * K2 * ‖Dη y‖ + K1 * ‖Hη y‖ with hρ
  have hρc : Continuous ρ := (continuous_const.mul hDηc).add (continuous_const.mul hHηc)
  have hρs : HasCompactSupport ρ :=
    (hDηs.mul_left (f := fun _ => 2 * K2)).add (hHηs.mul_left (f := fun _ => K1))
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => by rw [hρ]; positivity
  have hρint : Integrable (fun y => ρ y ^ 2) :=
    ((continuous_pow 2).comp hρc).integrable_of_hasCompactSupport
      (hρs.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  have hηint : Integrable (fun y => η y ^ 2) :=
    ((continuous_pow 2).comp hη.continuous).integrable_of_hasCompactSupport
      (hηc.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  set Iρ := ∫ y, ρ y ^ 2
  set Iη := ∫ y, η y ^ 2
  refine ⟨2 * (6 * C * κ ^ 2 * Iη + 6 * C * ‖A‖ ^ 2 * Iρ + 2 * Iρ), fun h hloc => ?_⟩
  -- the cut-off difference
  set f : V → W := fun z => u (z + h) - u z with hf
  have hfC : ContDiff ℝ 2 f := (hu.comp (contDiff_id.add contDiff_const)).sub hu
  have hDf : fderiv ℝ f = fun y => Du (y + h) - Du y := fderiv_fwdDiff_eq hu1 h
  have hHf : fderiv ℝ (fderiv ℝ f) = fun y => Hu (y + h) - Hu y := by
    rw [hDf]; exact fderiv_fwdDiff_eq hDu1 h
  have hfb : ∀ y, ‖f y‖ ≤ K1 * ‖h‖ := fun y => norm_sub_translate_le hu1 hK1 h y
  have hDfb : ∀ y, ‖fderiv ℝ f y‖ ≤ K2 * ‖h‖ := fun y => by
    rw [hDf]; exact norm_sub_translate_le hDu1 hK2 h y
  set w : V → W := fun y => η y • f y with hw
  have hwC : ContDiff ℝ 2 w := hη.smul hfC
  have hwc : HasCompactSupport w := hηc.smul_right
  set Hw := fderiv ℝ (fderiv ℝ w)
  set Q : V → (V →L[ℝ] V →L[ℝ] W) := fun y => η y • (Hu (y + h) - Hu y) with hQ
  -- pointwise commutator bound
  have hR : ∀ y, ‖Hw y - Q y‖ ≤ ‖h‖ * ρ y := by
    intro y
    have := norm_hessian_smul_sub_le hη hfC y
    rw [hHf] at this
    calc ‖Hw y - Q y‖ ≤ 2 * ‖Dη y‖ * ‖fderiv ℝ f y‖ + ‖Hη y‖ * ‖f y‖ := this
      _ ≤ 2 * ‖Dη y‖ * (K2 * ‖h‖) + ‖Hη y‖ * (K1 * ‖h‖) := by
        gcongr
        · exact hDfb y
        · exact hfb y
      _ = ‖h‖ * ρ y := by rw [hρ]; ring
  -- pointwise bounds
  have hQ1 : ∀ y, ‖Q y‖ ^ 2 ≤ 2 * ‖Hw y‖ ^ 2 + 2 * ‖h‖ ^ 2 * ρ y ^ 2 := by
    intro y
    have h1 : ‖Q y‖ ≤ ‖Hw y‖ + ‖h‖ * ρ y := by
      have := norm_sub_norm_le (Q y) (Hw y)
      rw [← norm_neg (Q y - Hw y), neg_sub] at this
      linarith [hR y]
    have h3 : ‖Q y‖ ^ 2 ≤ (‖Hw y‖ + ‖h‖ * ρ y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : (‖h‖ * ρ y) ^ 2 = ‖h‖ ^ 2 * ρ y ^ 2 := mul_pow _ _ _
    nlinarith [sq_nonneg (‖Hw y‖ - ‖h‖ * ρ y)]
  have hAQ : ∀ y, ‖A (Q y)‖ ≤ ε * ‖Q y‖ + κ * ‖h‖ * |η y| := by
    intro y
    by_cases hy : η y = 0
    · simp [hQ, hy]
    · have := hloc y hy
      rw [hQ]
      simp only [map_smul, norm_smul, Real.norm_eq_abs]
      calc |η y| * ‖A (Hu (y + h) - Hu y)‖
          ≤ |η y| * (ε * ‖Hu (y + h) - Hu y‖ + κ * ‖h‖) := by gcongr
        _ = ε * (|η y| * ‖Hu (y + h) - Hu y‖) + κ * ‖h‖ * |η y| := by ring
  have hAw : ∀ y, ‖A (Hw y)‖ ^ 2 ≤
      3 * ε ^ 2 * ‖Q y‖ ^ 2 + 3 * κ ^ 2 * ‖h‖ ^ 2 * η y ^ 2 + 3 * ‖A‖ ^ 2 * ‖h‖ ^ 2 * ρ y ^ 2 := by
    intro y
    have h1 : ‖A (Hw y)‖ ≤ ε * ‖Q y‖ + κ * ‖h‖ * |η y| + ‖A‖ * (‖h‖ * ρ y) := by
      have e : A (Hw y) = A (Q y) + A (Hw y - Q y) := by rw [map_sub]; abel
      rw [e]
      calc ‖A (Q y) + A (Hw y - Q y)‖ ≤ ‖A (Q y)‖ + ‖A (Hw y - Q y)‖ := norm_add_le _ _
        _ ≤ (ε * ‖Q y‖ + κ * ‖h‖ * |η y|) + ‖A‖ * ‖Hw y - Q y‖ := by
          gcongr
          · exact hAQ y
          · exact A.le_opNorm _
        _ ≤ _ := by gcongr; exact hR y
    have a0 : 0 ≤ ε * ‖Q y‖ := by positivity
    have b0 : 0 ≤ κ * ‖h‖ * |η y| := by positivity
    have c0 : 0 ≤ ‖A‖ * (‖h‖ * ρ y) := mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hρ0 y))
    have hsq : (ε * ‖Q y‖ + κ * ‖h‖ * |η y| + ‖A‖ * (‖h‖ * ρ y)) ^ 2 ≤
        3 * ((ε * ‖Q y‖) ^ 2 + (κ * ‖h‖ * |η y|) ^ 2 + (‖A‖ * (‖h‖ * ρ y)) ^ 2) := by
      nlinarith [sq_nonneg (ε * ‖Q y‖ - κ * ‖h‖ * |η y|),
        sq_nonneg (ε * ‖Q y‖ - ‖A‖ * (‖h‖ * ρ y)),
        sq_nonneg (κ * ‖h‖ * |η y| - ‖A‖ * (‖h‖ * ρ y))]
    have hsq' : ‖A (Hw y)‖ ^ 2 ≤ (ε * ‖Q y‖ + κ * ‖h‖ * |η y| + ‖A‖ * (‖h‖ * ρ y)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have : (κ * ‖h‖ * |η y|) ^ 2 = κ ^ 2 * ‖h‖ ^ 2 * η y ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    nlinarith [this]
  -- integrability
  have hQc : Continuous Q := by
    rw [hQ]
    exact hη.continuous.smul ((hHu.comp (continuous_id.add continuous_const)).sub hHu)
  have hQs : HasCompactSupport Q := hηc.smul_right
  have hQint : Integrable (fun y => ‖Q y‖ ^ 2) :=
    ((continuous_pow 2).comp hQc.norm).integrable_of_hasCompactSupport
      (hQs.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  have hHwc : Continuous Hw := Plancherel.continuous_hessian hwC
  have hHws : HasCompactSupport Hw := Plancherel.hasCompactSupport_hessian hwc
  have hHwint : Integrable (fun y => ‖Hw y‖ ^ 2) :=
    ((continuous_pow 2).comp ((continuous_norm (E := V →L[ℝ] V →L[ℝ] W)).comp hHwc)).integrable_of_hasCompactSupport
      ((hHws.comp_left (g := fun B : V →L[ℝ] V →L[ℝ] W => ‖B‖) (by simp)).comp_left
        (g := fun t : ℝ => t ^ 2) (by simp))
  have hAHwint : Integrable (fun y => ‖A (Hw y)‖ ^ 2) :=
    ((continuous_pow 2).comp (A.continuous.comp hHwc).norm).integrable_of_hasCompactSupport
      ((hHws.comp_left (g := A) (map_zero A)).norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  -- integrate the pointwise bounds
  set IQ := ∫ y, ‖Q y‖ ^ 2
  set IHw := ∫ y, ‖Hw y‖ ^ 2
  set IA := ∫ y, ‖A (Hw y)‖ ^ 2
  have hg1 : Integrable (fun y => 2 * ‖Hw y‖ ^ 2 + 2 * ‖h‖ ^ 2 * ρ y ^ 2) :=
    (hHwint.const_mul 2).add (hρint.const_mul _)
  have i1' : IQ ≤ ∫ y, (2 * ‖Hw y‖ ^ 2 + 2 * ‖h‖ ^ 2 * ρ y ^ 2) :=
    integral_mono hQint hg1 hQ1
  have e1 : (∫ y, (2 * ‖Hw y‖ ^ 2 + 2 * ‖h‖ ^ 2 * ρ y ^ 2)) = 2 * IHw + 2 * ‖h‖ ^ 2 * Iρ := by
    rw [integral_add (hHwint.const_mul 2) (hρint.const_mul _), integral_const_mul,
      integral_const_mul]
  have i1 : IQ ≤ 2 * IHw + 2 * ‖h‖ ^ 2 * Iρ := e1 ▸ i1'
  have hg2 : Integrable (fun y => 3 * ε ^ 2 * ‖Q y‖ ^ 2 + 3 * κ ^ 2 * ‖h‖ ^ 2 * η y ^ 2 +
      3 * ‖A‖ ^ 2 * ‖h‖ ^ 2 * ρ y ^ 2) :=
    ((hQint.const_mul _).add (hηint.const_mul _)).add (hρint.const_mul _)
  have i2' : IA ≤ ∫ y, (3 * ε ^ 2 * ‖Q y‖ ^ 2 + 3 * κ ^ 2 * ‖h‖ ^ 2 * η y ^ 2 +
      3 * ‖A‖ ^ 2 * ‖h‖ ^ 2 * ρ y ^ 2) := integral_mono hAHwint hg2 hAw
  have e2 : (∫ y, (3 * ε ^ 2 * ‖Q y‖ ^ 2 + 3 * κ ^ 2 * ‖h‖ ^ 2 * η y ^ 2 +
      3 * ‖A‖ ^ 2 * ‖h‖ ^ 2 * ρ y ^ 2)) =
      3 * ε ^ 2 * IQ + 3 * κ ^ 2 * ‖h‖ ^ 2 * Iη + 3 * ‖A‖ ^ 2 * ‖h‖ ^ 2 * Iρ := by
    have hqa : Integrable (fun y => 3 * ε ^ 2 * ‖Q y‖ ^ 2 + 3 * κ ^ 2 * ‖h‖ ^ 2 * η y ^ 2) :=
      (hQint.const_mul _).add (hηint.const_mul _)
    rw [integral_add hqa (hρint.const_mul _),
      integral_add (hQint.const_mul _) (hηint.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul]
  have i2 : IA ≤ 3 * ε ^ 2 * IQ + 3 * κ ^ 2 * ‖h‖ ^ 2 * Iη + 3 * ‖A‖ ^ 2 * ‖h‖ ^ 2 * Iρ :=
    e2 ▸ i2'
  have i3 : IHw ≤ C * IA := hC w hwC hwc
  have hIQ0 : 0 ≤ IQ := integral_nonneg fun y => by positivity
  have hIρ0 : 0 ≤ Iρ := integral_nonneg fun y => by positivity
  have hIη0 : 0 ≤ Iη := integral_nonneg fun y => by positivity
  -- absorb
  have key : IQ ≤ 6 * C * ε ^ 2 * IQ +
      ‖h‖ ^ 2 * (6 * C * κ ^ 2 * Iη + 6 * C * ‖A‖ ^ 2 * Iρ + 2 * Iρ) := by
    have := mul_le_mul_of_nonneg_left i2 hC0
    nlinarith
  have hh : 0 ≤ ‖h‖ ^ 2 * (6 * C * κ ^ 2 * Iη + 6 * C * ‖A‖ ^ 2 * Iρ + 2 * Iρ) := by positivity
  have : 6 * C * ε ^ 2 * IQ ≤ IQ / 2 := by nlinarith [mul_le_mul_of_nonneg_right hCε hIQ0]
  show IQ ≤ _
  nlinarith

end ProjectiveFaces.Nested
