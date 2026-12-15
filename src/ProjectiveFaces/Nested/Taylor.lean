module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Taylor's formula with a remainder bound in a normed space

For a map `Φ : E → G` of class `C^(n+1)` whose `(n+1)`-st derivative is bounded by `B`,
`‖Φ (a + z) - ∑_{k ≤ n} D^kΦ(a)(z, …, z)/k!‖ ≤ B ‖z‖^(n+1)`. The proof restricts `Φ` to the segment
`t ↦ a + t z` and applies the one-variable estimate `taylor_mean_remainder_bound`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace ProjectiveFaces.Nested

variable {E G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- The derivatives of `t ↦ Φ (a + t z)` are the iterated derivatives of `Φ` on the diagonal `z`. -/
theorem iteratedDeriv_comp_line {Φ : E → G'} {N : ℕ} (hΦ : ContDiff ℝ N Φ) (a z : E) {k : ℕ}
    (hk : k ≤ N) (t : ℝ) :
    iteratedDeriv k (fun t : ℝ => Φ (a + t • z)) t = iteratedFDeriv ℝ k Φ (a + t • z) (fun _ => z) := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  have hL : ∀ t, L t = t • z := fun t => rfl
  have hf : ContDiff ℝ N (fun w => Φ (a + w)) := hΦ.comp (contDiff_const.add contDiff_id)
  have e : (fun t : ℝ => Φ (a + t • z)) = (fun w => Φ (a + w)) ∘ L := by
    funext t; simp [hL]
  rw [iteratedDeriv_eq_iteratedFDeriv, e, L.iteratedFDeriv_comp_right hf t (by exact_mod_cast hk),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [hL]

/-- **Taylor's formula** with remainder bound for maps between normed spaces. -/
theorem taylor_remainder_le {Φ : E → G'} {n : ℕ} (hΦ : ContDiff ℝ (n + 1) Φ) {B : ℝ}
    (hB : ∀ z, ‖iteratedFDeriv ℝ (n + 1) Φ z‖ ≤ B) (a z : E) :
    ‖Φ (a + z) - ∑ k ∈ range (n + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k Φ a (fun _ => z)‖ ≤
      B * ‖z‖ ^ (n + 1) := by
  set ϕ : ℝ → G' := fun t => Φ (a + t • z) with hϕ
  have hϕc : ContDiff ℝ (n + 1) ϕ :=
    hΦ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hwithin : ∀ k ≤ n + 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k ϕ (Set.Icc 0 1) t = iteratedFDeriv ℝ k Φ (a + t • z) (fun _ => z) := by
    intro k hk t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hϕc.contDiffAt.of_le (by exact_mod_cast hk)) ht,
      iteratedDeriv_comp_line hΦ a z hk t]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hC : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (n + 1) ϕ (Set.Icc 0 1) y‖ ≤ B * ‖z‖ ^ (n + 1) := by
    intro y hy
    rw [hwithin (n + 1) le_rfl y hy]
    refine ((iteratedFDeriv ℝ (n + 1) Φ (a + y • z)).le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
  have hT := taylor_mean_remainder_bound (f := ϕ) (a := 0) (b := 1) (x := 1) (n := n)
    (hϕc.contDiffOn) ⟨zero_le_one, le_rfl⟩ hC
  rw [taylor_within_apply] at hT
  have hsum : ∑ k ∈ range (n + 1), ((k ! : ℝ)⁻¹ * (1 - 0) ^ k) •
      iteratedDerivWithin k ϕ (Set.Icc 0 1) 0 =
      ∑ k ∈ range (n + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k Φ a (fun _ => z) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hwithin k (by have := Finset.mem_range.1 hk; omega) 0 ⟨le_rfl, zero_le_one⟩]
    simp
  rw [hsum] at hT
  have h1 : ϕ 1 = Φ (a + z) := by simp [hϕ]
  rw [h1] at hT
  refine hT.trans ?_
  have hfac : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [sub_zero, one_pow, mul_one]
  exact div_le_self (by positivity) hfac

end ProjectiveFaces.Nested
