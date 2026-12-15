module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Group.LIntegral
public import ProjectiveFaces.LocalSmooth.Fourier
public import ProjectiveFaces.LocalSmooth.Cover
public import ProjectiveFaces.LocalSmooth.Leibniz

/-!
# Localization with a smooth cutoff

For `f : V → ℝ` continuous on the open set `Ω` with uniform difference bounds on the compact
subsets of `Ω`, and a smooth cutoff `φ` supported in a small ball around `x`, the product `φ f`
satisfies global difference bounds `∫ ‖δ_h^j (φ f)‖² ≤ C ‖h‖^(2j)` (`cutoff_bound`; Leibniz rule
for differences and `|δ_h^i φ| ≤ A_i ‖h‖^i`). Hence `φ f` is smooth, and so is `f` near `x`
(`contDiffOn_of_uniform`).
-/

@[expose] public section

open MeasureTheory Metric Finset Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace ProjectiveFaces.LocalSmooth

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `(∑ b)² ≤ 2 · #s · ∑ b²` in `ℝ≥0∞`. -/
theorem sq_sum_le_two_card_mul {ι : Type*} (s : Finset ι) (b : ι → ℝ≥0∞) :
    (∑ i ∈ s, b i) ^ 2 ≤ 2 * s.card * ∑ i ∈ s, b i ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  calc ∑ i ∈ s, ∑ k ∈ s, b i * b k ≤ ∑ i ∈ s, ∑ k ∈ s, (b i ^ 2 + b k ^ 2) := by
        gcongr with i _ k _
        rcases le_total (b i) (b k) with h | h
        · calc b i * b k ≤ b k * b k := by gcongr
            _ = b k ^ 2 := (sq _).symm
            _ ≤ _ := le_add_self
        · calc b i * b k ≤ b i * b i := by gcongr
            _ = b i ^ 2 := (sq _).symm
            _ ≤ _ := le_self_add
    _ = 2 * s.card * ∑ i ∈ s, b i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The `i`-th difference of the cutoff vanishes at `y` once `y + i h` is far from `x`. -/
theorem fwdDiff_iter_cutoff_eq_zero {φ : V → ℝ} {x y h : V} {ε : ℝ} {i j : ℕ} (hε : 0 ≤ ε)
    (hφs : ∀ z, ε ≤ ‖z - x‖ → φ z = 0) (hi : i ≤ j) (hjh : (j : ℝ) * ‖h‖ ≤ ε / 2)
    (hz : y + i • h ∉ closedBall x (2 * ε)) : (fwdDiff h)^[i] φ y = 0 := by
  refine fwdDiff_iter_eq_zero_of_forall h φ i y fun m hm => hφs _ ?_
  rw [mem_closedBall, dist_eq_norm, not_le] at hz
  have hih : i • h = (i - m) • h + m • h := by rw [← add_nsmul, Nat.sub_add_cancel hm]
  have e : y + m • h - x = (y + i • h - x) - (i - m) • h := by rw [hih]; abel
  have h1 : ‖(i - m) • h‖ ≤ ε / 2 := by
    calc ‖(i - m) • h‖ ≤ ((i - m : ℕ) : ℝ) * ‖h‖ := norm_nsmul_le
      _ ≤ (j : ℝ) * ‖h‖ := by gcongr; exact_mod_cast (Nat.sub_le i m).trans hi
      _ ≤ ε / 2 := hjh
  have h2 := norm_sub_norm_le (y + i • h - x) ((i - m) • h)
  rw [e]
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- One term of the Leibniz expansion, bounded by the restriction of `δ_h^l f` to the double
ball. -/
theorem term_bound {φ f : V → ℝ} {x y h : V} {ε A : ℝ} {i j l : ℕ} (hε : 0 ≤ ε)
    (hφs : ∀ z, ε ≤ ‖z - x‖ → φ z = 0) (hi : i ≤ j) (hjh : (j : ℝ) * ‖h‖ ≤ ε / 2)
    (hA : ∀ y, ‖(fwdDiff h)^[i] φ y‖ ≤ A * ‖h‖ ^ i) :
    ‖(fwdDiff h)^[i] φ y * (fwdDiff h)^[l] f (y + i • h)‖ₑ ^ 2 ≤
      ENNReal.ofReal (max A 0) ^ 2 * ‖h‖ₑ ^ (2 * i) *
        (closedBall x (2 * ε)).indicator (fun z => ‖(fwdDiff h)^[l] f z‖ₑ ^ 2) (y + i • h) := by
  by_cases hz : y + i • h ∈ closedBall x (2 * ε)
  · rw [Set.indicator_of_mem hz, eNorm_mul, mul_pow]
    gcongr
    have hle : ‖(fwdDiff h)^[i] φ y‖ₑ ≤ ENNReal.ofReal (max A 0) * ‖h‖ₑ ^ i := by
      have e1 : ‖(fwdDiff h)^[i] φ y‖ₑ = ENNReal.ofReal ‖(fwdDiff h)^[i] φ y‖ :=
        (ofReal_norm _).symm
      have e2 : ‖h‖ₑ ^ i = ENNReal.ofReal (‖h‖ ^ i) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [e1, e2, ← ENNReal.ofReal_mul (le_max_right _ _)]
      exact ENNReal.ofReal_le_ofReal ((hA y).trans (by gcongr; exact le_max_left _ _))
    calc ‖(fwdDiff h)^[i] φ y‖ₑ ^ 2 ≤ (ENNReal.ofReal (max A 0) * ‖h‖ₑ ^ i) ^ 2 := by gcongr
      _ = ENNReal.ofReal (max A 0) ^ 2 * ‖h‖ₑ ^ (2 * i) := by rw [mul_pow, ← pow_mul, mul_comm i]
  · rw [fwdDiff_iter_cutoff_eq_zero hε hφs hi hjh hz]
    simp

/-- Global difference bounds for the product of a cutoff with a function satisfying uniform
difference bounds on compact sets. -/
theorem cutoff_bound {f φ : V → ℝ} {Ω : Set V} {x : V} {ε : ℝ} (hε : 0 < ε)
    (hf : ContinuousOn f Ω) (hK3 : closedBall x (3 * ε) ⊆ Ω) (hU : UniformDiffBound f Ω)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : ∀ z, ε ≤ ‖z - x‖ → φ z = 0)
    (j : ℕ) :
    ∃ ρ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : V, ‖h‖ ≤ ρ →
      ∫⁻ y, ‖(fwdDiff h)^[j] (fun y => φ y * f y) y‖ₑ ^ 2 ≤ C * ‖h‖ₑ ^ (2 * j) := by
  set K := closedBall x (2 * ε) with hK_def
  have hKc : IsCompact K := isCompact_closedBall x _
  have hKm : MeasurableSet K := measurableSet_closedBall
  have hKΩ : K ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hK3
  choose ρ hρ C hC hb using fun l => hU K hKΩ hKc l
  choose A hA using fun i => exists_norm_fwdDiff_iter_le hφ hφc i
  set ρs : ℝ := min (ε / (2 * (j + 1))) ((range (j + 1)).inf' nonempty_range_add_one ρ)
    with hρs_def
  have hρs : 0 < ρs := lt_min (by positivity) ((Finset.lt_inf'_iff _).2 fun l _ => hρ l)
  set c : ℕ × ℕ → ℝ≥0∞ := fun ij => 2 * ((j + 1 : ℕ) : ℝ≥0∞) *
    ((j.choose ij.1 : ℝ≥0∞) ^ 2 * ENNReal.ofReal (max (A ij.1) 0) ^ 2) with hc
  have hcne : ∀ ij, c ij ≠ ⊤ := fun ij => by simp [c, ENNReal.mul_eq_top]
  refine ⟨ρs, hρs, ∑ ij ∈ antidiagonal j, c ij * C ij.2, ?_, fun h hh => ?_⟩
  · exact ENNReal.sum_ne_top.2 fun ij _ => ENNReal.mul_ne_top (hcne ij) (hC _)
  have hh1 : ‖h‖ ≤ ε / (2 * (j + 1)) := hh.trans (min_le_left _ _)
  have hhl : ∀ l ≤ j, ‖h‖ ≤ ρ l := fun l hl =>
    hh.trans ((min_le_right _ _).trans (inf'_le _ (mem_range.2 (Nat.lt_succ_of_le hl))))
  have hjh : (j : ℝ) * ‖h‖ ≤ ε / 2 := by
    have h2 : ((j : ℝ) + 1) * ‖h‖ ≤ ε / 2 := by
      calc ((j : ℝ) + 1) * ‖h‖ ≤ (j + 1) * (ε / (2 * (j + 1))) := by gcongr
        _ = ε / 2 := by field_simp
    nlinarith [norm_nonneg h]
  set H : ℕ → V → ℝ≥0∞ := fun l => K.indicator (fun z => ‖(fwdDiff h)^[l] f z‖ₑ ^ 2) with hH
  have hHm : ∀ l ≤ j, AEMeasurable (H l) := by
    intro l hl
    refine (aemeasurable_indicator_iff hKm).2 ?_
    have hc' : ContinuousOn ((fwdDiff h)^[l] f) K := by
      refine continuousOn_fwdDiff_iter hf h l fun z hz m hm => hK3 ?_
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      have hmh : ‖m • h‖ ≤ ε / 2 := by
        calc ‖m • h‖ ≤ (m : ℝ) * ‖h‖ := norm_nsmul_le
          _ ≤ (j : ℝ) * ‖h‖ := by gcongr; exact_mod_cast hm.trans hl
          _ ≤ ε / 2 := hjh
      calc ‖z + m • h - x‖ = ‖(z - x) + m • h‖ := by congr 1; abel
        _ ≤ ‖z - x‖ + ‖m • h‖ := norm_add_le _ _
        _ ≤ 3 * ε := by linarith
    exact ((ENNReal.continuous_pow 2).comp_continuousOn hc'.eNorm).aemeasurable hKm
  have hpt : ∀ y, ‖(fwdDiff h)^[j] (fun y => φ y * f y) y‖ₑ ^ 2 ≤
      ∑ ij ∈ antidiagonal j, c ij * ‖h‖ₑ ^ (2 * ij.1) * H ij.2 (y + ij.1 • h) := by
    intro y
    rw [fwdDiff_iter_mul]
    refine (pow_le_pow_left₀ (by simp) (eNorm_sum_le _ _) 2).trans
      ((sq_sum_le_two_card_mul _ _).trans ?_)
    rw [Finset.Nat.card_antidiagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    have hterm := term_bound (f := f) (y := y) (l := ij.2) hε.le hφs (i := ij.1) (by omega) hjh
      (hA ij.1 h)
    rw [eNorm_mul, mul_pow]
    calc 2 * ((j + 1 : ℕ) : ℝ≥0∞) * (‖(j.choose ij.1 : ℝ)‖ₑ ^ 2 *
          ‖(fwdDiff h)^[ij.1] φ y * (fwdDiff h)^[ij.2] f (y + ij.1 • h)‖ₑ ^ 2)
        ≤ 2 * ((j + 1 : ℕ) : ℝ≥0∞) * ((j.choose ij.1 : ℝ≥0∞) ^ 2 *
          (ENNReal.ofReal (max (A ij.1) 0) ^ 2 * ‖h‖ₑ ^ (2 * ij.1) * H ij.2 (y + ij.1 • h))) := by
          gcongr
          all_goals first | exact hterm | simp
      _ = c ij * ‖h‖ₑ ^ (2 * ij.1) * H ij.2 (y + ij.1 • h) := by simp only [c]; ring
  calc ∫⁻ y, ‖(fwdDiff h)^[j] (fun y => φ y * f y) y‖ₑ ^ 2
      ≤ ∫⁻ y, ∑ ij ∈ antidiagonal j, c ij * ‖h‖ₑ ^ (2 * ij.1) * H ij.2 (y + ij.1 • h) :=
        lintegral_mono hpt
    _ = ∑ ij ∈ antidiagonal j, c ij * ‖h‖ₑ ^ (2 * ij.1) * ∫⁻ y, H ij.2 (y + ij.1 • h) := by
        rw [lintegral_finsetSum']
        · refine sum_congr rfl fun ij _ => lintegral_const_mul' _ _ ?_
          exact ENNReal.mul_ne_top (hcne ij) (by simp)
        · intro ij hij
          rw [mem_antidiagonal] at hij
          exact ((hHm ij.2 (by omega)).comp_quasiMeasurePreserving
            (measurePreserving_add_right volume (ij.1 • h)).quasiMeasurePreserving).const_mul _
    _ = ∑ ij ∈ antidiagonal j, c ij * ‖h‖ₑ ^ (2 * ij.1) *
          ∫⁻ y in K, ‖(fwdDiff h)^[ij.2] f y‖ₑ ^ 2 := by
        refine sum_congr rfl fun ij _ => ?_
        rw [lintegral_add_right_eq_self (H ij.2) (ij.1 • h), lintegral_indicator hKm]
    _ ≤ ∑ ij ∈ antidiagonal j, c ij * ‖h‖ₑ ^ (2 * ij.1) * (C ij.2 * ‖h‖ₑ ^ (2 * ij.2)) := by
        gcongr with ij hij
        rw [mem_antidiagonal] at hij
        exact hb ij.2 h (hhl ij.2 (by omega))
    _ = (∑ ij ∈ antidiagonal j, c ij * C ij.2) * ‖h‖ₑ ^ (2 * j) := by
        rw [sum_mul]
        refine sum_congr rfl fun ij hij => ?_
        rw [mem_antidiagonal] at hij
        rw [← hij, mul_add, pow_add]
        ring

/-- A real function continuous on the open set `Ω` with uniform difference bounds on the compact
subsets of `Ω` is `C^∞` on `Ω`. -/
theorem contDiffOn_of_uniform {f : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hU : UniformDiffBound f Ω) : ContDiffOn ℝ ∞ f Ω := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  set ε := δ / 4 with hε_def
  have hε : 0 < ε := by positivity
  have hK3 : closedBall x (3 * ε) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hball
  let φ : ContDiffBump x := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hφs : ∀ z, ε ≤ ‖z - x‖ → φ z = 0 := by
    intro z hz
    apply φ.zero_of_le_dist
    rw [dist_eq_norm]; exact hz
  set g : V → ℝ := fun y => φ y * f y with hg
  have hgc : Continuous g := by
    refine continuous_of_tsupport fun y hy => ?_
    have hy' : y ∈ Ω := by
      have h1 : y ∈ tsupport (φ : V → ℝ) := tsupport_mul_subset_left hy
      rw [φ.tsupport_eq] at h1
      exact hK3 (closedBall_subset_closedBall (by simp only [φ]; linarith) h1)
    exact φ.continuous.continuousAt.mul (hf.continuousAt (hΩ.mem_nhds hy'))
  have hgcs : HasCompactSupport g := φ.hasCompactSupport.mul_right
  have hsmooth : ContDiff ℝ ∞ g := by
    have hu : ContDiff ℝ ∞ (fun y => Complex.ofRealCLM (g y)) := by
      refine contDiff_of_fwdDiff_bound (Complex.ofRealCLM.continuous.comp hgc)
        (hgcs.comp_left (map_zero _)) fun j => ?_
      obtain ⟨ρ, hρ, C, hC, hb⟩ := cutoff_bound hε hf hK3 hU φ.contDiff φ.hasCompactSupport hφs j
      refine ⟨ρ, hρ, C, hC, fun h hh => ?_⟩
      refine le_trans (le_of_eq ?_) (hb h hh)
      refine lintegral_congr fun y => ?_
      rw [fwdDiff_iter_comp_linear Complex.ofRealCLM h g j y, Complex.ofRealCLM_apply,
        ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    have := Complex.reCLM.contDiff.comp hu
    simpa [Function.comp_def] using this
  have heq : g =ᶠ[𝓝 x] f := by
    filter_upwards [ball_mem_nhds x (half_pos hε)] with y hy
    simp only [g]
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  exact (hsmooth.contDiffAt.congr_of_eventuallyEq heq.symm).contDiffWithinAt

end ProjectiveFaces.LocalSmooth
