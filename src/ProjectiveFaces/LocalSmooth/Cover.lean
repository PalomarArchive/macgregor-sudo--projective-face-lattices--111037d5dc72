module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ProjectiveFaces.LocalSmooth.Defs
public import ProjectiveFaces.LocalSmooth.Leibniz

/-!
# From local to uniform difference bounds on compact sets

If `g` is continuous on the open set `Ω` and satisfies `LocalDiffBound g Ω`, then for every compact
`K ⊆ Ω` and every order `l` there are `ρ > 0` and `C < ∞` with
`∫_K ‖δ_h^l g‖² ≤ C ‖h‖^(2l)` for `‖h‖ ≤ ρ` (`uniform_of_localDiffBound`); the proof covers `K` by
finitely many of the balls in the hypothesis. The bounds pass to `L ∘ g` for a continuous linear
map `L` (`uniform_comp_clm`).
-/

@[expose] public section

open MeasureTheory Metric Finset
open scoped ENNReal

namespace ProjectiveFaces.LocalSmooth

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform L² bounds of order `‖h‖^l` on `δ_h^l g` over the compact sets inside `Ω`. -/
def UniformDiffBound (g : V → G) (Ω : Set V) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∀ l : ℕ, ∃ ρ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : V, ‖h‖ ≤ ρ →
    ∫⁻ y in K, ‖(fwdDiff h)^[l] g y‖ₑ ^ 2 ≤ C * ‖h‖ₑ ^ (2 * l)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Iterated differences of a map continuous on `T` are continuous on `S` when all the points
`y + m h` (`y ∈ S`, `m ≤ j`) lie in `T`. -/
theorem continuousOn_fwdDiff_iter {f : V → G} {S T : Set V} (hf : ContinuousOn f T) (h : V)
    (j : ℕ) (hST : ∀ y ∈ S, ∀ m ≤ j, y + m • h ∈ T) : ContinuousOn ((fwdDiff h)^[j] f) S := by
  have e : (fwdDiff h)^[j] f = fun y => ∑ k ∈ range (j + 1),
      ((-1 : ℤ) ^ (j - k) * j.choose k) • f (y + k • h) := funext (fwdDiff_iter_eq_sum_shift h f j)
  rw [e]
  refine continuousOn_finsetSum _ fun k hk => ?_
  exact (hf.comp (continuousOn_id.add continuousOn_const)
    (fun y hy => hST y hy k (Nat.lt_succ_iff.1 (mem_range.1 hk)))).const_smul
    ((-1 : ℤ) ^ (j - k) * j.choose k)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem setLIntegral_biUnion_le_sum {ι : Type*} (t : Finset ι) (s : ι → Set V)
    (F : V → ℝ≥0∞) (μ : Measure V) :
    ∫⁻ y in ⋃ i ∈ t, s i, F y ∂μ ≤ ∑ i ∈ t, ∫⁻ y in s i, F y ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Points reached by small steps from a ball stay in the doubled ball. -/
theorem add_nsmul_mem_closedBall {z y h : V} {r : ℝ} {l m : ℕ} (hy : y ∈ closedBall z r)
    (hr : 0 ≤ r) (hh : ‖h‖ ≤ r / (l + 1)) (hm : m ≤ l) : y + m • h ∈ closedBall z (2 * r) := by
  rw [mem_closedBall, dist_eq_norm] at hy ⊢
  have h1 : ‖m • h‖ ≤ m * ‖h‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  have h2 : (m : ℝ) * ‖h‖ ≤ r := by
    have hl : (m : ℝ) ≤ l + 1 := by exact_mod_cast Nat.le_succ_of_le hm
    calc (m : ℝ) * ‖h‖ ≤ (l + 1) * (r / (l + 1)) := by gcongr
      _ = r := by field_simp
  calc ‖y + m • h - z‖ = ‖(y - z) + m • h‖ := by congr 1; abel
    _ ≤ ‖y - z‖ + ‖m • h‖ := norm_add_le _ _
    _ ≤ 2 * r := by linarith

/-- Local bounds give uniform bounds on compact subsets of `Ω`. -/
theorem uniform_of_localDiffBound {g : V → G} {Ω : Set V} (hg : ContinuousOn g Ω)
    (hD : LocalDiffBound g Ω) : UniformDiffBound g Ω := by
  intro K hKΩ hK l
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · -- order zero: `g` is bounded on `K`
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.mono hKΩ)
    refine ⟨1, one_pos, ENNReal.ofReal M ^ 2 * volume K, ?_, fun h _ => ?_⟩
    · exact ENNReal.mul_ne_top (by simp) hK.measure_lt_top.ne
    · simp only [Function.iterate_zero, id_eq, mul_zero, pow_zero, mul_one]
      calc ∫⁻ y in K, ‖g y‖ₑ ^ 2 ≤ ∫⁻ _ in K, ENNReal.ofReal M ^ 2 := by
            refine setLIntegral_mono' hK.measurableSet fun y hy => ?_
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hM y hy)
        _ = ENNReal.ofReal M ^ 2 * volume K := by simp
  -- positive order: cover `K` by the balls of the hypothesis
  have hloc : ∀ z ∈ K, ∃ r > 0, ∃ C : ℝ, closedBall z (2 * r) ⊆ Ω ∧
      ∀ h : V, ‖h‖ ≤ r → ∫ y in ball z r, ‖((fwdDiff h)^[l] g) y‖ ^ 2 ≤ C * ‖h‖ ^ (2 * l) :=
    fun z hz => hD l hl z (hKΩ hz)
  choose r hr C hsub hb using hloc
  classical
  let r' : V → ℝ := fun z => if hz : z ∈ K then r z hz else 1
  have hr' : ∀ z, 0 < r' z := fun z => by
    simp only [r']; split_ifs with hz
    · exact hr z hz
    · exact one_pos
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun z => ball z (r' z))
    (fun z _ => ball_mem_nhds z (hr' z))
  -- a common step size
  obtain ⟨ρ, hρ, hρt⟩ : ∃ ρ > 0, ∀ z ∈ t, ρ ≤ r' z / (l + 1) := by
    rcases t.eq_empty_or_nonempty with ht | ht
    · exact ⟨1, one_pos, by simp [ht]⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := t.exists_min_image (fun z => r' z / (l + 1)) ht
      exact ⟨r' z₀ / (l + 1), by have := hr' z₀; positivity, hmin⟩
  let C' : V → ℝ≥0∞ := fun z => if hz : z ∈ K then ENNReal.ofReal (max (C z hz) 0) else 0
  refine ⟨ρ, hρ, ∑ z ∈ t, C' z, ?_, fun h hh => ?_⟩
  · refine ENNReal.sum_ne_top.2 fun z _ => ?_
    simp only [C']; split_ifs <;> simp
  have hball : ∀ z ∈ t, ∫⁻ y in ball z (r' z), ‖(fwdDiff h)^[l] g y‖ₑ ^ 2 ≤
      C' z * ‖h‖ₑ ^ (2 * l) := by
    intro z hzt
    have hzK := htK z hzt
    have hρz := hρt z hzt
    simp only [r', C', dite_eq_left hzK] at hρz ⊢
    have hhz : ‖h‖ ≤ r z hzK / (l + 1) := hh.trans hρz
    have hcont : ContinuousOn (fun y => ‖(fwdDiff h)^[l] g y‖ ^ 2) (closedBall z (r z hzK)) :=
      ((continuousOn_fwdDiff_iter hg h l fun y hy m hm => hsub z hzK
        (add_nsmul_mem_closedBall hy (hr z hzK).le hhz hm)).norm).pow 2
    have hint : IntegrableOn (fun y => ‖(fwdDiff h)^[l] g y‖ ^ 2) (ball z (r z hzK)) :=
      (hcont.integrableOn_compact (isCompact_closedBall z _)).mono_set ball_subset_closedBall
    have hle : ‖h‖ ≤ r z hzK := hhz.trans (div_le_self (hr z hzK).le (by linarith))
    calc ∫⁻ y in ball z (r z hzK), ‖(fwdDiff h)^[l] g y‖ₑ ^ 2
        = ∫⁻ y in ball z (r z hzK), ENNReal.ofReal (‖(fwdDiff h)^[l] g y‖ ^ 2) := by
          refine lintegral_congr fun y => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ = ENNReal.ofReal (∫ y in ball z (r z hzK), ‖(fwdDiff h)^[l] g y‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun y => by positivity)).symm
      _ ≤ ENNReal.ofReal (max (C z hzK) 0 * ‖h‖ ^ (2 * l)) := by
          apply ENNReal.ofReal_le_ofReal
          exact (hb z hzK h hle).trans (by gcongr; exact le_max_left _ _)
      _ = ENNReal.ofReal (max (C z hzK) 0) * ‖h‖ₑ ^ (2 * l) := by
          rw [ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_pow (norm_nonneg _),
            ofReal_norm]
  calc ∫⁻ y in K, ‖(fwdDiff h)^[l] g y‖ₑ ^ 2
      ≤ ∫⁻ y in ⋃ z ∈ t, ball z (r' z), ‖(fwdDiff h)^[l] g y‖ₑ ^ 2 := lintegral_mono_set hcov
    _ ≤ ∑ z ∈ t, ∫⁻ y in ball z (r' z), ‖(fwdDiff h)^[l] g y‖ₑ ^ 2 :=
        setLIntegral_biUnion_le_sum _ _ _ _
    _ ≤ ∑ z ∈ t, C' z * ‖h‖ₑ ^ (2 * l) := sum_le_sum hball
    _ = (∑ z ∈ t, C' z) * ‖h‖ₑ ^ (2 * l) := by rw [sum_mul]

/-- Uniform bounds pass to the composition with a continuous linear map. -/
theorem uniform_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : V → G} {Ω : Set V} (hD : UniformDiffBound g Ω) (L : G →L[ℝ] F) :
    UniformDiffBound (fun y => L (g y)) Ω := by
  intro K hKΩ hK l
  obtain ⟨ρ, hρ, C, hC, hb⟩ := hD K hKΩ hK l
  refine ⟨ρ, hρ, ‖L‖ₑ ^ 2 * C, ENNReal.mul_ne_top (by simp) hC, fun h hh => ?_⟩
  have e : ∀ y, (fwdDiff h)^[l] (fun y => L (g y)) y = L ((fwdDiff h)^[l] g y) :=
    fun y => fwdDiff_iter_comp_linear L h g l y
  calc ∫⁻ y in K, ‖(fwdDiff h)^[l] (fun y => L (g y)) y‖ₑ ^ 2
      ≤ ∫⁻ y in K, ‖L‖ₑ ^ 2 * ‖(fwdDiff h)^[l] g y‖ₑ ^ 2 := by
        refine lintegral_mono fun y => ?_
        rw [e, ← mul_pow]
        gcongr
        exact L.le_opENorm _
    _ = ‖L‖ₑ ^ 2 * ∫⁻ y in K, ‖(fwdDiff h)^[l] g y‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ ‖L‖ₑ ^ 2 * (C * ‖h‖ₑ ^ (2 * l)) := by gcongr; exact hb h hh
    _ = _ := by ring

end ProjectiveFaces.LocalSmooth
