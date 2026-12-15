module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import ProjectiveFaces.LocalSmooth.Leibniz

/-!
# Cutoffs between nested balls, with scaled derivative bounds

* `norm_fwdDiff_iter_le_of_iteratedFDeriv`: the iterated mean value inequality
  `‖δ_h^k f₀ (y)‖ ≤ ‖h‖^k sup ‖D^k f₀‖` for a smooth map.
* `exists_scaled_cutoff`: near a ball of radius between `ρ` and `2ρ`, a smooth cutoff
  `χ = σ((R'² - ‖y - x₀‖²)/(R'² - r'²))`, with `σ` the smooth transition function, equal to `1` on
  `closedBall x₀ r'`, supported in `closedBall x₀ R'`, with values in `[0, 1]` and
  `‖D^a χ‖ ≤ C (R' - r')^(-a)` for `a ≤ m`, where `C` depends only on `x₀`, `ρ` and `m`.
-/

@[expose] public section

open Metric
open scoped ContDiff Nat

namespace ProjectiveFaces.Nested

section MeanValue

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Iterated mean value inequality.** If `‖D^k f₀‖ ≤ M` everywhere, then
`‖δ_h^k f₀ (y)‖ ≤ M ‖h‖^k`. -/
theorem norm_fwdDiff_iter_le_of_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : V → E} (hf : ContDiff ℝ ∞ f₀) (k : ℕ) {M : ℝ}
    (hM : ∀ y, ‖iteratedFDeriv ℝ k f₀ y‖ ≤ M) (h y : V) :
    ‖(fwdDiff h)^[k] f₀ y‖ ≤ M * ‖h‖ ^ k := by
  -- the same bound for all derivatives, by induction on the order of the difference
  suffices H : ∀ k j : ℕ, ∀ M : ℝ, (∀ y, ‖iteratedFDeriv ℝ (j + k) f₀ y‖ ≤ M) →
      ∀ y, ‖(fwdDiff h)^[k] (iteratedFDeriv ℝ j f₀) y‖ ≤ M * ‖h‖ ^ k by
    have := H k 0 M (fun y => by rw [zero_add]; exact hM y) y
    have e : (fwdDiff h)^[k] (iteratedFDeriv ℝ 0 f₀) y =
        (continuousMultilinearCurryFin0 ℝ V E).symm.toLinearEquiv ((fwdDiff h)^[k] f₀ y) := by
      have : iteratedFDeriv ℝ 0 f₀ =
          fun z => (continuousMultilinearCurryFin0 ℝ V E).symm.toLinearEquiv (f₀ z) := by
        funext z; ext m; simp
      rw [this, LocalSmooth.fwdDiff_iter_comp_linear]
    rw [e] at this
    erw [LinearIsometryEquiv.norm_map] at this
    exact this
  intro k
  induction k with
  | zero => intro j M hM y; simpa using hM y
  | succ k ih =>
    intro j M hM y
    have hd : Differentiable ℝ (iteratedFDeriv ℝ j f₀) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
    set L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => V) E
    have hfd : fderiv ℝ (iteratedFDeriv ℝ j f₀) =
        fun z => L.toLinearEquiv (iteratedFDeriv ℝ (j + 1) f₀ z) := by
      rw [iteratedFDeriv_succ_eq_comp_left]; funext z; exact (L.apply_symm_apply _).symm
    have hb : ∀ z, ‖(fwdDiff h)^[k] (fderiv ℝ (iteratedFDeriv ℝ j f₀)) z‖ ≤ M * ‖h‖ ^ k := by
      intro z
      rw [hfd, LocalSmooth.fwdDiff_iter_comp_linear]
      show ‖L _‖ ≤ _
      rw [L.norm_map]
      exact ih (j + 1) M (fun y => by rw [show j + 1 + k = j + (k + 1) by ring]; exact hM y) z
    have := LocalSmooth.norm_fwdDiff_iter_succ_le hd h k hb y
    calc ‖(fwdDiff h)^[k + 1] (iteratedFDeriv ℝ j f₀) y‖ ≤ M * ‖h‖ ^ k * ‖h‖ := this
      _ = M * ‖h‖ ^ (k + 1) := by ring

end MeanValue

/-- A function that agrees with a constant near `x` has vanishing derivatives of positive order
at `x`. -/
theorem iteratedFDeriv_eq_zero_of_eventuallyEq_const {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {c : F}
    (hf : f =ᶠ[nhds x] fun _ => c) {n : ℕ} (hn : n ≠ 0) : iteratedFDeriv ℝ n f x = 0 := by
  rw [(hf.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_of_ne hn]; rfl

/-- Every derivative of the smooth transition function is bounded. -/
theorem smoothTransition_iteratedFDeriv_bound (m : ℕ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ i ≤ m, ∀ t : ℝ, ‖iteratedFDeriv ℝ i Real.smoothTransition t‖ ≤ S := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  -- a bound on `[0, 1]` for each order
  have hb : ∀ i : ℕ, ∃ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i Real.smoothTransition t‖ ≤ S :=
    fun i => isCompact_Icc.exists_bound_of_continuousOn
      (hσ.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  choose S hS using hb
  refine ⟨1 + ∑ i ∈ Finset.range (m + 1), |S i|, by
    have : 0 ≤ ∑ i ∈ Finset.range (m + 1), |S i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith, fun i hi t => ?_⟩
  have hSi : S i ≤ ∑ i ∈ Finset.range (m + 1), |S i| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |S i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), |S i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases lt_or_ge t 0 with ht | ht
  · -- constant zero near `t`
    have hev : Real.smoothTransition =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero, Real.smoothTransition.zero_of_nonpos ht.le, norm_zero]
      linarith
    · rw [iteratedFDeriv_eq_zero_of_eventuallyEq_const hev hi0.ne', norm_zero]; linarith
  rcases le_or_gt t 1 with ht1 | ht1
  · linarith [hS i t ⟨ht, ht1⟩]
  · have hev : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht1] with s hs
      exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero, Real.smoothTransition.one_of_one_le ht1.le, norm_one]
      linarith
    · rw [iteratedFDeriv_eq_zero_of_eventuallyEq_const hev hi0.ne', norm_zero]; linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Cutoffs with scaled derivative bounds.** For `x₀`, `ρ > 0` and an order `m` there is `C` such
that for all radii `ρ ≤ r' < R' ≤ 2ρ` with `R' - r' ≤ 1` there is a smooth `χ` with values in
`[0, 1]`, equal to `1` on `closedBall x₀ r'`, with closed support in `closedBall x₀ R'`, and
`‖D^a χ‖ ≤ C / (R' - r')^a` for `a ≤ m`. -/
theorem exists_scaled_cutoff (x₀ : V) {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r' R' : ℝ, ρ ≤ r' → r' < R' → R' ≤ 2 * ρ → R' - r' ≤ 1 →
      ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
        (∀ y ∈ closedBall x₀ r', χ y = 1) ∧ tsupport χ ⊆ closedBall x₀ R' ∧
        ∀ a ≤ m, ∀ y, ‖iteratedFDeriv ℝ a χ y‖ ≤ C / (R' - r') ^ a := by
  obtain ⟨S, hS1, hS⟩ := smoothTransition_iteratedFDeriv_bound m
  set q : V → ℝ := fun y => ‖y - x₀‖ ^ 2 with hq
  have hqC : ContDiff ℝ ∞ q := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  -- bounds on the derivatives of `q` on `closedBall x₀ (2ρ)`
  have hqb : ∀ i : ℕ, ∃ M, ∀ y ∈ closedBall x₀ (2 * ρ), ‖iteratedFDeriv ℝ i q y‖ ≤ M :=
    fun i => (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hqC.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  choose Mq hMq using hqb
  set M : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), |Mq i| with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i ∈ Finset.range (m + 1), |Mq i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hMqM : ∀ i ≤ m, ∀ y ∈ closedBall x₀ (2 * ρ), ‖iteratedFDeriv ℝ i q y‖ ≤ M := by
    intro i hi y hy
    have : Mq i ≤ ∑ i ∈ Finset.range (m + 1), |Mq i| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |Mq i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    linarith [hMq i y hy]
  set K : ℝ := (1 + 1 / (2 * ρ)) * M with hK
  have hK1 : 1 ≤ K := by
    rw [hK]; nlinarith [show (0 : ℝ) ≤ 1 / (2 * ρ) by positivity]
  refine ⟨(m ! : ℝ) * S * K ^ m, by positivity, fun r' R' hr' hrR hR' hd1 => ?_⟩
  set d := R' - r' with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hr'0 : 0 < r' := lt_of_lt_of_le hρ hr'
  set β : ℝ := 1 / (R' ^ 2 - r' ^ 2) with hβ
  have hden : 0 < R' ^ 2 - r' ^ 2 := by nlinarith
  have hβ0 : 0 < β := by rw [hβ]; positivity
  set α : ℝ := R' ^ 2 / (R' ^ 2 - r' ^ 2) with hα
  set g : ℝ → ℝ := fun t => Real.smoothTransition (α + t) with hg
  set f : V → ℝ := (-β) • q with hf
  set χ : V → ℝ := g ∘ f with hχ
  have hgC : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  have hfC : ContDiff ℝ ∞ f := contDiff_const.smul hqC
  have hχC : ContDiff ℝ ∞ χ := hgC.comp hfC
  have hχval : ∀ y, χ y = Real.smoothTransition ((R' ^ 2 - ‖y - x₀‖ ^ 2) / (R' ^ 2 - r' ^ 2)) := by
    intro y
    simp only [hχ, hg, hf, hα, hβ, hq, Function.comp, Pi.smul_apply, smul_eq_mul]
    congr 1; field_simp; ring
  have hzero : ∀ y, R' ≤ ‖y - x₀‖ → χ y = 0 := by
    intro y hy
    rw [hχval]
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hden.le
    nlinarith
  have hsupp : tsupport χ ⊆ closedBall x₀ R' := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    exact hy (hzero y (le_of_lt (not_le.1 h)))
  have hdβ : d * β ≤ 1 / (2 * ρ) := by
    rw [hβ, hd, mul_one_div, div_le_div_iff₀ hden (by positivity)]
    have : R' ^ 2 - r' ^ 2 = (R' - r') * (R' + r') := by ring
    rw [this]
    have hRr : 2 * ρ ≤ R' + r' := by linarith
    have hpos : 0 ≤ R' - r' := by linarith
    nlinarith
  refine ⟨χ, hχC, ?_, fun y => ?_, fun y hy => ?_, hsupp, fun a ha y => ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R')
      (subset_tsupport _ |>.trans hsupp)
  · rw [hχval]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rw [hχval]
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hden]
    have : ‖y - x₀‖ ≤ r' := by rw [← dist_eq_norm]; exact hy
    nlinarith [norm_nonneg (y - x₀)]
  · by_cases hy : y ∈ tsupport χ
    · have hy2 : y ∈ closedBall x₀ (2 * ρ) := closedBall_subset_closedBall hR' (hsupp hy)
      have hgb : ∀ i ≤ a, ‖iteratedFDeriv ℝ i g (f y)‖ ≤ S := by
        intro i hi
        have e : iteratedFDeriv ℝ i g (f y) = iteratedFDeriv ℝ i Real.smoothTransition (α + f y) :=
          iteratedFDeriv_comp_add_left i α (f y)
        rw [e]; exact hS i (hi.trans ha) _
      have hfb : ∀ i, 1 ≤ i → i ≤ a → ‖iteratedFDeriv ℝ i f y‖ ≤ (K / d) ^ i := by
        intro i hi1 hia
        have e : iteratedFDeriv ℝ i f y = (-β) • iteratedFDeriv ℝ i q y :=
          iteratedFDeriv_const_smul_apply (hqC.contDiffAt.of_le (by simp))
        rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hβ0]
        have h1 : β * ‖iteratedFDeriv ℝ i q y‖ ≤ β * M :=
          mul_le_mul_of_nonneg_left (hMqM i (hia.trans ha) y hy2) hβ0.le
        have h2 : β * M ≤ K / d := by
          rw [hK, le_div_iff₀ hd0]
          have : β * d ≤ 1 + 1 / (2 * ρ) := by
            have : (0 : ℝ) ≤ 1 := zero_le_one
            nlinarith [hdβ]
          nlinarith
        have h3 : K / d ≤ (K / d) ^ i := by
          have : 1 ≤ K / d := by
            rw [le_div_iff₀ hd0]; linarith
          calc K / d = (K / d) ^ 1 := (pow_one _).symm
            _ ≤ (K / d) ^ i := pow_le_pow_right₀ this hi1
        linarith
      have hc := norm_iteratedFDeriv_comp_le (N := ∞) hgC hfC (by simp) y hgb hfb
      calc ‖iteratedFDeriv ℝ a χ y‖ ≤ (a ! : ℝ) * S * (K / d) ^ a := hc
        _ ≤ (m ! : ℝ) * S * (K ^ m / d ^ a) := by
          rw [div_pow]
          gcongr
        _ = (m ! : ℝ) * S * K ^ m / d ^ a := by ring
    · have : iteratedFDeriv ℝ a χ y = 0 := by
        by_contra h
        exact hy (support_iteratedFDeriv_subset a (Function.mem_support.2 h))
      rw [this, norm_zero]; positivity

end ProjectiveFaces.Nested
