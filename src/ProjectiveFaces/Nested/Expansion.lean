module

public import ProjectiveFaces.Nested.ShiftLeibniz
public import ProjectiveFaces.Nested.Taylor

/-!
# Forward differences of a composition: the leading term and the rest

Let `Φ` be of class `C^(j+1)` with derivatives of order `≤ j + 1` bounded by `B`, and let `U` be any map
with `δ_h^j (Φ ∘ U) (x) = 0`. Expanding `Φ` by Taylor's formula at `U x` to order `j` and applying the
multilinear Leibniz bound to each term of degree `k ≥ 2` bounds the leading term
`DΦ(U x)(δ_h^j U (x))` by sums of products of lower differences of `U` at the points `x + s h`,
`s ≤ j`; see `norm_fderiv_fwdDiff_le`. No property of `U` is used.
-/

@[expose] public section

open Finset
open scoped Nat

namespace ProjectiveFaces.Nested

variable {V : Type*} [AddCommGroup V] {E G' : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- `expWeight U h x j i = ∑_{s ≤ j} ‖δ_h^i (U - U x) (x + s h)‖`. -/
noncomputable def expWeight (U : V → E) (h x : V) (j i : ℕ) : ℝ :=
  ∑ s ∈ range (j + 1), ‖(fwdDiff h)^[i] (fun y => U y - U x) (x + s • h)‖

theorem fwdDiff_iter_sub_const (U : V → E) (c : E) (h : V) {n : ℕ} (hn : 1 ≤ n) :
    (fwdDiff h)^[n] (fun y => U y - c) = (fwdDiff h)^[n] U := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  congr 1
  funext y; simp [fwdDiff]

theorem fwdDiff_iter_finset_sum {ι : Type*} (s : Finset ι) (g : ι → V → E) (h : V) (n : ℕ)
    (x : V) : (fwdDiff h)^[n] (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, (fwdDiff h)^[n] (g i) x := by
  simp only [fwdDiff_iter_eq_sum_shift, Finset.smul_sum]
  exact Finset.sum_comm

theorem fwdDiff_iter_add' (g₁ g₂ : V → E) (h : V) (n : ℕ) (x : V) :
    (fwdDiff h)^[n] (fun y => g₁ y + g₂ y) x = (fwdDiff h)^[n] g₁ x + (fwdDiff h)^[n] g₂ x := by
  simp only [fwdDiff_iter_eq_sum_shift, smul_add, Finset.sum_add_distrib]

/-- Telescoping: `g (x + m h) - g x = ∑_{l < m} δ_h g (x + l h)`. -/
theorem sub_eq_sum_fwdDiff (g : V → E) (h x : V) (m : ℕ) :
    g (x + m • h) - g x = ∑ l ∈ range m, fwdDiff h g (x + l • h) := by
  have e := Finset.sum_range_sub (fun l => g (x + l • h)) m
  simp only [zero_smul, add_zero] at e
  rw [← e]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [fwdDiff, succ_nsmul, add_assoc]

variable [NormedSpace ℝ E]

/-- **Leading term of the `j`-th difference of a composition.** -/
theorem norm_fderiv_fwdDiff_le {Φ : E → G'} {j : ℕ} (hj : 1 ≤ j) (hΦ : ContDiff ℝ (j + 1) Φ)
    {B : ℝ} (hB : ∀ k ≤ j + 1, ∀ z, ‖iteratedFDeriv ℝ k Φ z‖ ≤ B) (U : V → E) (h x : V)
    (hzero : (fwdDiff h)^[j] (fun y => Φ (U y)) x = 0) :
    ‖fderiv ℝ Φ (U x) ((fwdDiff h)^[j] U x)‖ ≤
      B * 2 ^ (j * j) * ∑ k ∈ range (j - 1), tupleWeight (expWeight U h x j) (k + 2) j +
        B * 2 ^ j * (expWeight U h x j 0 * tupleWeight (expWeight U h x j) j j) := by
  set f : V → E := fun y => U y - U x with hf
  set q := expWeight U h x j with hqdef
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hq : ∀ i ≤ j, ∀ s ≤ j, ‖(fwdDiff h)^[i] f (x + s • h)‖ ≤ q i := fun i _ s hs =>
    Finset.single_le_sum (f := fun s => ‖(fwdDiff h)^[i] f (x + s • h)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hs))
  have hq0 : ∀ i ≤ j, 0 ≤ q i := fun i hi => (norm_nonneg _).trans (hq i hi 0 (Nat.zero_le _))
  -- Taylor terms
  let M : (k : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) G' := fun k =>
    (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k Φ (U x)
  have hM : ∀ k ≤ j + 1, ‖M k‖ ≤ B := by
    intro k hk
    have hfac : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    calc ‖M k‖ = (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k Φ (U x)‖ := by
          simp only [M, norm_smul, norm_inv, Real.norm_natCast]
      _ ≤ 1 * B := mul_le_mul (inv_le_one_of_one_le₀ hfac) (hB k hk _) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  let T : ℕ → V → G' := fun k y => M k (fun _ => f y)
  let R : V → G' := fun y => Φ (U y) - ∑ k ∈ range (j + 1), T k y
  have hdecomp : (fun y => Φ (U y)) = fun y => ∑ k ∈ range (j + 1), T k y + R y := by
    funext y; simp [R]
  have hsplit := hzero
  rw [hdecomp, fwdDiff_iter_add', fwdDiff_iter_finset_sum] at hsplit
  -- write `range (j + 1)` as `2 + (j - 1)` terms
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsplit
  simp only [Nat.add_sub_cancel] at *
  -- the linear term
  have hT1 : (fwdDiff h)^[m + 1] (T (0 + 1)) x = fderiv ℝ Φ (U x) ((fwdDiff h)^[m + 1] U x) := by
    have e : T (0 + 1) = fun y => fderiv ℝ Φ (U x) (f y) := by
      funext y
      simp only [T, M, smul_apply, zero_add, Nat.factorial_one,
        Nat.cast_one, inv_one, one_smul, iteratedFDeriv_one_apply]
    rw [e, fwdDiff_iter_comp_additive (fderiv ℝ Φ (U x)) h f (m + 1) x,
      fwdDiff_iter_sub_const U (U x) h (by omega)]
  -- bounds for the other Taylor terms
  have hTk : ∀ k ≤ m + 2, ‖(fwdDiff h)^[m + 1] (T k) x‖ ≤
      B * 2 ^ ((m + 1) * k) * tupleWeight q k (m + 1) := by
    intro k hk
    have := norm_fwdDiff_iter_multilinear_le' f h x (m + 1) q hq k (M k) (m + 1) 0 (by omega)
    simp only [zero_smul, add_zero] at this
    refine this.trans ?_
    have hTw : 0 ≤ tupleWeight q k (m + 1) := tupleWeight_nonneg hq0 k le_rfl
    gcongr
    exact hM k (by omega)
  have hT0 : ‖(fwdDiff h)^[m + 1] (T 0) x‖ ≤ 0 := by
    refine (hTk 0 (by omega)).trans (le_of_eq ?_)
    simp [tupleWeight]
  -- the remainder
  have hRpt : ∀ y, ‖R y‖ ≤ B * ‖f y‖ ^ (m + 1 + 1) := by
    intro y
    have := taylor_remainder_le (n := m + 1) hΦ (hB (m + 1 + 1) le_rfl) (U x) (f y)
    simpa [R, T, M, hf, smul_apply] using this
  have hfpt : ∀ l ≤ m + 1, ‖f (x + l • h)‖ ^ (m + 1 + 1) ≤
      q 0 * tupleWeight q (m + 1) (m + 1) := by
    intro l hl
    have h0 : ‖f (x + l • h)‖ ≤ q 0 := by simpa using hq 0 (by omega) l hl
    have h1 : ‖f (x + l • h)‖ ≤ q 1 := by
      have hfx : f x = 0 := by simp [hf]
      have e := sub_eq_sum_fwdDiff f h x l
      rw [hfx, sub_zero] at e
      rw [e]
      refine (norm_sum_le _ _).trans ?_
      have hsub : range l ⊆ range (m + 1 + 1) := Finset.range_subset_range.2 (by omega)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans ?_
      simp only [q, expWeight]
      refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
      rw [Function.iterate_one]
    have hpow := pow_le_tupleWeight hq0 (k := m + 1) le_rfl
    calc ‖f (x + l • h)‖ ^ (m + 1 + 1) = ‖f (x + l • h)‖ * ‖f (x + l • h)‖ ^ (m + 1) := by ring
      _ ≤ q 0 * q 1 ^ (m + 1) := mul_le_mul h0 (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            (by positivity) (hq0 0 (by omega))
      _ ≤ q 0 * tupleWeight q (m + 1) (m + 1) := mul_le_mul_of_nonneg_left hpow (hq0 0 (by omega))
  have hR : ‖(fwdDiff h)^[m + 1] R x‖ ≤ B * 2 ^ (m + 1) * (q 0 * tupleWeight q (m + 1) (m + 1)) := by
    rw [fwdDiff_iter_eq_sum_shift]
    refine (norm_sum_le _ _).trans ?_
    have hS : 0 ≤ q 0 * tupleWeight q (m + 1) (m + 1) :=
      mul_nonneg (hq0 0 (by omega)) (tupleWeight_nonneg hq0 _ le_rfl)
    calc ∑ l ∈ range (m + 1 + 1), ‖((-1 : ℤ) ^ (m + 1 - l) * ((m + 1).choose l : ℤ)) •
            R (x + l • h)‖
        ≤ ∑ l ∈ range (m + 1 + 1), ((m + 1).choose l : ℝ) *
            (B * (q 0 * tupleWeight q (m + 1) (m + 1))) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hl' : l ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul]
          have hc : ‖(((-1 : ℤ) ^ (m + 1 - l) * ((m + 1).choose l : ℤ) : ℤ) : ℝ)‖ =
              ((m + 1).choose l : ℝ) := by
            push_cast; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
              Real.norm_natCast]
          rw [hc]
          exact mul_le_mul_of_nonneg_left ((hRpt _).trans
            (mul_le_mul_of_nonneg_left (hfpt l hl') hB0)) (by positivity)
      _ = B * 2 ^ (m + 1) * (q 0 * tupleWeight q (m + 1) (m + 1)) := by
          rw [← Finset.sum_mul]
          have := Nat.sum_range_choose (m + 1)
          rw [show (∑ l ∈ range (m + 1 + 1), ((m + 1).choose l : ℝ)) = 2 ^ (m + 1) by
            exact_mod_cast this]
          ring
  -- assemble
  have hlin : fderiv ℝ Φ (U x) ((fwdDiff h)^[m + 1] U x) =
      -((∑ k ∈ range m, (fwdDiff h)^[m + 1] (T (k + 1 + 1)) x) +
        (fwdDiff h)^[m + 1] (T 0) x + (fwdDiff h)^[m + 1] R x) := by
    rw [← hT1]
    rw [eq_neg_iff_add_eq_zero, ← hsplit]
    abel
  rw [hlin, norm_neg]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ hR
  refine (norm_add_le _ _).trans ?_
  rw [← add_zero (B * 2 ^ ((m + 1) * (m + 1)) * _)]
  refine add_le_add ?_ hT0
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k < m := Finset.mem_range.1 hk
  refine (hTk (k + 1 + 1) (by omega)).trans ?_
  have hTw : 0 ≤ tupleWeight q (k + 2) (m + 1) := tupleWeight_nonneg hq0 _ le_rfl
  have h2 : (2 : ℝ) ^ ((m + 1) * (k + 1 + 1)) ≤ 2 ^ ((m + 1) * (m + 1)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  calc B * 2 ^ ((m + 1) * (k + 1 + 1)) * tupleWeight q (k + 1 + 1) (m + 1)
      ≤ B * 2 ^ ((m + 1) * (m + 1)) * tupleWeight q (k + 1 + 1) (m + 1) := by gcongr
    _ = _ := rfl

end ProjectiveFaces.Nested
