module

public import ProjectiveFaces.Nested.ShiftLeibniz
public import ProjectiveFaces.Interpolation
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Products of differences in `L^(2j/n)`

If nonnegative functions `qᵢ` (`0 ≤ i ≤ j`) satisfy `‖qᵢ‖_{2j/i} ≤ Λ^(1 - i/j) Y^(i/j)` (with
`2j/0 = ∞`), then the sum `tupleWeight q k n` of products `q_{c₁} ⋯ q_{c_k}` over `c₁ + ⋯ + c_k = n`
satisfies `‖tupleWeight q k n‖_{2j/n} ≤ (j + 1)^k Λ^(k - n/j) Y^(n/j)`. This is Hölder's inequality
with the exponents `2j/a` and `2j/(n - a)`, applied once per factor. Combined with the discrete
interpolation inequality (`ProjectiveFaces.Interpolation.stepNorm_le_interpolate`), it is the
Gagliardo–Nirenberg product estimate behind L. Nirenberg's difference-quotient method
(*On elliptic partial differential equations*, Ann. Sc. Norm. Pisa 13 (1959), Lecture II).
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProjectiveFaces.Nested

open ProjectiveFaces.Interpolation

theorem holderTriple_stepExponent {j : ℕ} (hj : j ≠ 0) (a b : ℕ) :
    ENNReal.HolderTriple (stepExponent j a) (stepExponent j b) (stepExponent j (a + b)) := by
  constructor
  have h2j : (2 * (j : ℝ≥0∞)) ≠ 0 := by simp [hj]
  have h2j' : (2 * (j : ℝ≥0∞)) ≠ ⊤ := by simp [ENNReal.mul_eq_top]
  simp only [stepExponent]
  rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inr h2j), ENNReal.inv_div (Or.inl (by simp))
    (Or.inr h2j), ENNReal.inv_div (Or.inl (by simp)) (Or.inr h2j), ENNReal.div_add_div_same]
  push_cast; rfl

theorem one_le_stepExponent {j n : ℕ} (hj : j ≠ 0) (hn : n ≤ j) : 1 ≤ stepExponent j n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [stepExponent, Nat.cast_zero, ENNReal.div_zero (by simp [hj])]; exact le_top
  · rw [stepExponent, ENNReal.le_div_iff_mul_le (Or.inl (by simp; omega)) (Or.inl (by simp))]
    rw [one_mul]
    calc (n : ℝ≥0∞) ≤ j := by exact_mod_cast hn
      _ ≤ 2 * j := by
          calc (j : ℝ≥0∞) = 1 * j := (one_mul _).symm
            _ ≤ 2 * j := by gcongr; norm_num

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem aestronglyMeasurable_tupleWeight (q : ℕ → α → ℝ)
    (hqm : ∀ i, AEStronglyMeasurable (q i) μ) (k n : ℕ) :
    AEStronglyMeasurable (fun x => tupleWeight (fun i => q i x) k n) μ := by
  induction k generalizing n with
  | zero => simp only [tupleWeight]; exact aestronglyMeasurable_const
  | succ k ih =>
    simp only [tupleWeight]
    exact Finset.aestronglyMeasurable_fun_sum _ fun a _ => (ih a).mul (hqm _)

theorem tupleWeight_one (q : ℕ → ℝ) (n : ℕ) : tupleWeight q 1 n = q n := by
  simp only [tupleWeight]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; simp at h

/-- **Hölder bound for sums of products of differences.** -/
theorem eLpNorm_tupleWeight_le {j : ℕ} (hj : 1 ≤ j) (q : ℕ → α → ℝ)
    (hqm : ∀ i, AEStronglyMeasurable (q i) μ) {Λ Y : ℝ≥0∞}
    (hi : ∀ i ≤ j, eLpNorm (q i) (stepExponent j i) μ ≤
      Λ ^ (1 - (i : ℝ) / j) * Y ^ ((i : ℝ) / j)) :
    ∀ k n, 1 ≤ k → n ≤ j →
      eLpNorm (fun x => tupleWeight (fun i => q i x) k n) (stepExponent j n) μ ≤
        ((j : ℝ≥0∞) + 1) ^ k * Λ ^ ((k : ℝ) - n / j) * Y ^ ((n : ℝ) / j) := by
  have hj0 : j ≠ 0 := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  intro k
  induction k with
  | zero => intro n hk; omega
  | succ k ih =>
    intro n _ hn
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- one factor
      show eLpNorm (fun x => tupleWeight (fun i => q i x) 1 n) _ μ ≤ _
      simp only [tupleWeight_one]
      refine (hi n hn).trans ?_
      simp only [Nat.cast_zero, zero_add, pow_one, Nat.cast_one]
      calc Λ ^ (1 - (n : ℝ) / j) * Y ^ ((n : ℝ) / j)
          = 1 * (Λ ^ (1 - (n : ℝ) / j) * Y ^ ((n : ℝ) / j)) := (one_mul _).symm
        _ ≤ ((j : ℝ≥0∞) + 1) * (Λ ^ (1 - (n : ℝ) / j) * Y ^ ((n : ℝ) / j)) := by
            gcongr; exact le_add_self
        _ = _ := by ring
    · simp only [tupleWeight]
      have hsum := eLpNorm_sum_le (μ := μ) (s := range (n + 1))
        (f := fun a x => tupleWeight (fun i => q i x) k a * q (n - a) x)
        (one_le_stepExponent hj0 hn)
      have hfun : (fun x => ∑ a ∈ range (n + 1), tupleWeight (fun i => q i x) k a * q (n - a) x) =
          ∑ a ∈ range (n + 1), fun x => tupleWeight (fun i => q i x) k a * q (n - a) x := by
        funext x; simp
      rw [hfun]
      refine hsum.trans ?_
      have hterm : ∀ a ∈ range (n + 1),
          eLpNorm (fun x => tupleWeight (fun i => q i x) k a * q (n - a) x) (stepExponent j n) μ ≤
            ((j : ℝ≥0∞) + 1) ^ k * Λ ^ ((k + 1 : ℕ) - (n : ℝ) / j) * Y ^ ((n : ℝ) / j) := by
        intro a ha
        have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        have hH := holderTriple_stepExponent hj0 a (n - a)
        rw [Nat.add_sub_cancel' ha'] at hH
        have hHo := eLpNorm_smul_le_mul_eLpNorm (μ := μ)
          (aestronglyMeasurable_tupleWeight q hqm k a) (hqm (n - a)) (hpqr := hH)
        have e : (fun x => tupleWeight (fun i => q i x) k a * q (n - a) x) =
            (fun x => tupleWeight (fun i => q i x) k a) • q (n - a) := by
          funext x; simp
        rw [e]
        refine hHo.trans ?_
        refine (mul_le_mul' (ih a hk (ha'.trans hn)) (hi (n - a) (by omega))).trans (le_of_eq ?_)
        -- combine the powers
        have e1 : ((k + 1 : ℕ) : ℝ) - (n : ℝ) / j = ((k : ℝ) - a / j) + (1 - ((n - a : ℕ) : ℝ) / j) := by
          rw [Nat.cast_sub ha']; push_cast; field_simp; ring
        have e2 : (n : ℝ) / j = a / j + ((n - a : ℕ) : ℝ) / j := by
          rw [Nat.cast_sub ha']; field_simp; ring
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hnj : (n : ℝ) / j ≤ 1 := (div_le_one hjr).2 (by exact_mod_cast hn)
        have haj : (a : ℝ) / j ≤ 1 := (div_le_one hjr).2 (by exact_mod_cast ha'.trans hn)
        have hnaj : ((n - a : ℕ) : ℝ) / j ≤ 1 :=
          (div_le_one hjr).2 (by exact_mod_cast (Nat.sub_le n a).trans hn)
        rw [e1, e2, ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith),
          ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        ring
      calc ∑ a ∈ range (n + 1),
            eLpNorm (fun x => tupleWeight (fun i => q i x) k a * q (n - a) x) (stepExponent j n) μ
          ≤ ∑ a ∈ range (n + 1),
              ((j : ℝ≥0∞) + 1) ^ k * Λ ^ ((k + 1 : ℕ) - (n : ℝ) / j) * Y ^ ((n : ℝ) / j) :=
            Finset.sum_le_sum hterm
        _ = (n + 1 : ℕ) * (((j : ℝ≥0∞) + 1) ^ k * Λ ^ ((k + 1 : ℕ) - (n : ℝ) / j) *
              Y ^ ((n : ℝ) / j)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((j : ℝ≥0∞) + 1) * (((j : ℝ≥0∞) + 1) ^ k * Λ ^ ((k + 1 : ℕ) - (n : ℝ) / j) *
              Y ^ ((n : ℝ) / j)) := by
            gcongr; push_cast; gcongr
        _ = _ := by push_cast; ring

end ProjectiveFaces.Nested
