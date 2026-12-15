module

public import ProjectiveFaces.Nested.Expansion
public import ProjectiveFaces.Nested.Segment
public import ProjectiveFaces.LocalSmooth.Leibniz

/-!
# Pointwise ingredients of the one-step inequality

* Differences of the graph map `y ↦ (y, H y)`: of order `n ≥ 2` they are `(0, δ_h^n H)`, of order
  `n ≥ 1` they have norm at most `‖h‖ + ‖δ_h^n H‖`.
* `norm_leading_le`: if `Φ (y, H y) = 0` along the stencil of `x` and `DΦ` at `(x, H x)` is within
  `ε` of `L`, then `‖L (0, δ_h^j H x)‖ ≤ ε ‖δ_h^j H x‖ + B 2^(j²) P(x)`, where `P` is the sum of products
  of lower differences produced by `norm_fderiv_fwdDiff_le`.
-/

@[expose] public section

open Finset

namespace ProjectiveFaces.Nested

section Groups

variable {M E F : Type*} [AddCommMonoid M] [AddCommGroup E] [AddCommGroup F]

theorem fwdDiff_iter_prod (f : M → E) (g : M → F) (h : M) (n : ℕ) (x : M) :
    (fwdDiff h)^[n] (fun y => (f y, g y)) x = ((fwdDiff h)^[n] f x, (fwdDiff h)^[n] g x) := by
  have e1 := fwdDiff_iter_comp_additive (AddMonoidHom.fst E F) h (fun y => (f y, g y)) n x
  have e2 := fwdDiff_iter_comp_additive (AddMonoidHom.snd E F) h (fun y => (f y, g y)) n x
  simp only [AddMonoidHom.coe_fst, AddMonoidHom.coe_snd] at e1 e2
  exact Prod.ext e1.symm e2.symm

theorem fwdDiff_iter_const (c : E) (h : M) {n : ℕ} (hn : 1 ≤ n) (x : M) :
    (fwdDiff h)^[n] (fun _ => c) x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have : fwdDiff h (fun _ : M => c) = fun _ => 0 := by funext y; simp [fwdDiff]
  rw [this]
  have h0 : fwdDiff h (fun _ : M => (0 : E)) = fun _ => 0 := by funext y; simp [fwdDiff]
  rw [Function.iterate_fixed h0]

end Groups

section Graph

variable {V F : Type*} [AddCommGroup V] [AddCommGroup F]

theorem fwdDiff_iter_id (h : V) {n : ℕ} (hn : 1 ≤ n) (x : V) :
    (fwdDiff h)^[n] (fun y : V => y) x = if n = 1 then h else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have : fwdDiff h (fun y : V => y) = fun _ => h := by funext y; simp [fwdDiff]
  rw [this]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [fwdDiff_iter_const h h hm x]; simp; omega

theorem fwdDiff_iter_graph (H : V → F) (h : V) {n : ℕ} (hn : 2 ≤ n) (x : V) :
    (fwdDiff h)^[n] (fun y => (y, H y)) x = (0, (fwdDiff h)^[n] H x) := by
  rw [fwdDiff_iter_prod, fwdDiff_iter_id h (by omega)]
  simp; omega

end Graph

section Norms

variable {V F : Type*} [NormedAddCommGroup V] [NormedAddCommGroup F]

theorem norm_fwdDiff_iter_graph_sub_le (H : V → F) (c : V × F) (h : V) {n : ℕ} (hn : 1 ≤ n)
    (x : V) :
    ‖(fwdDiff h)^[n] (fun y => (y, H y) - c) x‖ ≤ ‖h‖ ^ n + ‖(fwdDiff h)^[n] H x‖ := by
  rw [fwdDiff_iter_sub_const _ c h hn, fwdDiff_iter_prod, fwdDiff_iter_id h hn, Prod.norm_def]
  refine max_le ?_ (le_add_of_nonneg_left (by positivity))
  split_ifs with h1
  · subst h1; simp
  · simp; positivity

variable [NormedSpace ℝ V]

/-- The weights `expWeight U h x j i` depend continuously on `x`. -/
theorem continuous_expWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : V → E}
    (hU : Continuous U) (h : V) (j i : ℕ) : Continuous fun x => expWeight U h x j i := by
  unfold expWeight
  refine continuous_finsetSum _ fun s _ => ?_
  have e : ∀ x, (fwdDiff h)^[i] (fun y => U y - U x) (x + s • h) =
      ∑ k ∈ range (i + 1), ((-1 : ℤ) ^ (i - k) * (i.choose k : ℤ)) •
        (U (x + s • h + k • h) - U x) := fun x => fwdDiff_iter_eq_sum_shift h _ i _
  simp only [e]
  refine (continuous_finsetSum _ fun k _ => ?_).norm
  have hk : Continuous fun x => U (x + s • h + k • h) - U x :=
    (hU.comp ((continuous_id.add continuous_const).add continuous_const)).sub hU
  exact hk.const_smul ((-1 : ℤ) ^ (i - k) * (i.choose k : ℤ))

end Norms

section Leading

variable {V W G : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The sum of products of lower differences that bounds the nonlinear part of `δ_h^j (Φ ∘ U)`. -/
noncomputable def prodWeight {E : Type*} [NormedAddCommGroup E] (U : V → E) (h x : V) (j : ℕ) : ℝ :=
  ∑ k ∈ range (j - 1), tupleWeight (expWeight U h x j) (k + 2) j +
    expWeight U h x j 0 * tupleWeight (expWeight U h x j) j j

omit [NormedSpace ℝ V] in
theorem prodWeight_nonneg {E : Type*} [NormedAddCommGroup E] (U : V → E) (h x : V) (j : ℕ) :
    0 ≤ prodWeight U h x j := by
  have hq : ∀ i ≤ j, 0 ≤ expWeight U h x j i := fun i _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold prodWeight
  exact add_nonneg (Finset.sum_nonneg fun k _ => tupleWeight_nonneg hq _ le_rfl)
    (mul_nonneg (hq 0 (Nat.zero_le _)) (tupleWeight_nonneg hq _ le_rfl))

/-- **Pointwise leading-term inequality.** -/
theorem norm_leading_le {Φ : V × W → G} {j : ℕ} (hj : 2 ≤ j) (hΦ : ContDiff ℝ (j + 1) Φ)
    {B : ℝ} (hB : ∀ k ≤ j + 1, ∀ z, ‖iteratedFDeriv ℝ k Φ z‖ ≤ B) (L : V × W →L[ℝ] G) {ε : ℝ}
    (H : V → W) (h x : V) (hzero : ∀ m ≤ j, Φ (x + m • h, H (x + m • h)) = 0)
    (hL : ‖fderiv ℝ Φ (x, H x) - L‖ ≤ ε) :
    ‖L (0, (fwdDiff h)^[j] H x)‖ ≤
      ε * ‖(fwdDiff h)^[j] H x‖ + B * 2 ^ (j * j) * prodWeight (fun y => (y, H y)) h x j := by
  set U : V → V × W := fun y => (y, H y) with hU
  have hz : (fwdDiff h)^[j] (fun y => Φ (U y)) x = 0 :=
    LocalSmooth.fwdDiff_iter_eq_zero_of_forall h _ j x fun m hm => hzero m hm
  have hmain := norm_fderiv_fwdDiff_le (by omega) hΦ hB U h x hz
  have hgr : (fwdDiff h)^[j] U x = (0, (fwdDiff h)^[j] H x) := fwdDiff_iter_graph H h hj x
  rw [hgr] at hmain
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hq : ∀ i ≤ j, 0 ≤ expWeight U h x j i := fun i _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hT : 0 ≤ expWeight U h x j 0 * tupleWeight (expWeight U h x j) j j :=
    mul_nonneg (hq 0 (Nat.zero_le _)) (tupleWeight_nonneg hq _ le_rfl)
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ (j * j) := pow_le_pow_right₀ (by norm_num) (Nat.le_mul_self j)
  have hsplit : L (0, (fwdDiff h)^[j] H x) =
      (L - fderiv ℝ Φ (U x)) (0, (fwdDiff h)^[j] H x) +
        fderiv ℝ Φ (U x) (0, (fwdDiff h)^[j] H x) := by simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(L - fderiv ℝ Φ (U x)) (0, (fwdDiff h)^[j] H x)‖ ≤ ε * ‖(fwdDiff h)^[j] H x‖ := by
    refine ((L - fderiv ℝ Φ (U x)).le_opNorm _).trans ?_
    rw [norm_sub_rev] at hL
    have : ‖((0 : V), (fwdDiff h)^[j] H x)‖ = ‖(fwdDiff h)^[j] H x‖ := by simp [Prod.norm_def]
    rw [this]
    exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  have h2' : B * 2 ^ j * (expWeight U h x j 0 * tupleWeight (expWeight U h x j) j j) ≤
      B * 2 ^ (j * j) * (expWeight U h x j 0 * tupleWeight (expWeight U h x j) j j) := by
    gcongr
  have : B * 2 ^ (j * j) * prodWeight U h x j =
      B * 2 ^ (j * j) * ∑ k ∈ range (j - 1), tupleWeight (expWeight U h x j) (k + 2) j +
        B * 2 ^ (j * j) * (expWeight U h x j 0 * tupleWeight (expWeight U h x j) j j) := by
    unfold prodWeight; ring
  rw [this]
  linarith

end Leading

end ProjectiveFaces.Nested
