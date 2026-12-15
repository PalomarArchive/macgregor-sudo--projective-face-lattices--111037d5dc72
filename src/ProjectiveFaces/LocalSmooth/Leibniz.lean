module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Forward differences of products and of smooth compactly supported functions

* `fwdDiff_iter_mul`: the Leibniz rule
  `δ_h^n (φ f) (y) = ∑_{i + l = n} (n choose i) δ_h^i φ (y) · δ_h^l f (y + i h)`.
* `fwdDiff_iter_eq_zero_of_forall`: `δ_h^n φ (y) = 0` if `φ` vanishes at `y, y + h, …, y + n h`.
* `exists_norm_fwdDiff_iter_le`: for a smooth compactly supported `φ`, `|δ_h^k φ| ≤ A_k ‖h‖^k`
  (mean value theorem, by induction on `k` over all iterated derivatives of `φ`).
-/

@[expose] public section

open Finset
open scoped ContDiff

namespace ProjectiveFaces.LocalSmooth

section Algebra

variable {M R : Type*} [AddCommMonoid M] [CommRing R]

/-- **Leibniz rule for forward differences**. -/
theorem fwdDiff_iter_mul (h : M) (φ f : M → R) (n : ℕ) (y : M) :
    (fwdDiff h)^[n] (fun z => φ z * f z) y =
      ∑ ij ∈ antidiagonal n, (n.choose ij.1 : R) *
        ((fwdDiff h)^[ij.1] φ y * (fwdDiff h)^[ij.2] f (y + ij.1 • h)) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (fwdDiff h)^[n] (fun z => φ z * f z) (y + h) -
      (fwdDiff h)^[n] (fun z => φ z * f z) y = _
    rw [ih, ih, ← Finset.sum_sub_distrib, Finset.sum_antidiagonal_choose_succ_mul
      (fun i l => (fwdDiff h)^[i] φ y * (fwdDiff h)^[l] f (y + i • h)) n,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    rw [Nat.choose_symm_of_eq_add hij.symm]
    have hφ : (fwdDiff h)^[ij.1] φ (y + h) =
        (fwdDiff h)^[ij.1 + 1] φ y + (fwdDiff h)^[ij.1] φ y := by
      rw [Function.iterate_succ_apply']; simp [fwdDiff]
    have hf : (fwdDiff h)^[ij.2] f (y + h + ij.1 • h) =
        (fwdDiff h)^[ij.2] f (y + (ij.1 + 1) • h) := by
      rw [succ_nsmul, add_assoc, add_comm h]
    have hf' : (fwdDiff h)^[ij.2 + 1] f (y + ij.1 • h) =
        (fwdDiff h)^[ij.2] f (y + ij.1 • h + h) - (fwdDiff h)^[ij.2] f (y + ij.1 • h) := by
      rw [Function.iterate_succ_apply']; rfl
    rw [hφ, hf, hf', show y + ij.1 • h + h = y + (ij.1 + 1) • h by
      rw [succ_nsmul, add_assoc]]
    ring

end Algebra

theorem fwdDiff_iter_eq_zero_of_forall {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (h : M) (φ : M → G) (n : ℕ) (y : M) (hz : ∀ m ≤ n, φ (y + m • h) = 0) :
    (fwdDiff h)^[n] φ y = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [hz k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), smul_zero]

theorem fwdDiff_iter_comp_linear {M E F L' : Type*} [AddCommMonoid M] [AddCommGroup E]
    [AddCommGroup F] [FunLike L' E F] [AddMonoidHomClass L' E F] (L : L') (h : M) (g : M → E) (n : ℕ) (y : M) :
    (fwdDiff h)^[n] (fun z => L (g z)) y = L ((fwdDiff h)^[n] g y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change (fwdDiff h)^[n] (fun z => L (g z)) (y + h) - (fwdDiff h)^[n] (fun z => L (g z)) y =
      L ((fwdDiff h)^[n] g (y + h) - (fwdDiff h)^[n] g y)
    rw [ih, ih, map_sub]

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differences of a differentiable map are differentiable, and differencing commutes with the
derivative. -/
theorem fderiv_fwdDiff_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V → E} (hg : Differentiable ℝ g) (h : V) (n : ℕ) :
    Differentiable ℝ ((fwdDiff h)^[n] g) ∧
      fderiv ℝ ((fwdDiff h)^[n] g) = (fwdDiff h)^[n] (fderiv ℝ g) := by
  induction n with
  | zero => exact ⟨hg, rfl⟩
  | succ n ih =>
    obtain ⟨hd, hf⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hshift : Differentiable ℝ fun y => (fwdDiff h)^[n] g (y + h) :=
      hd.comp (differentiable_id.add_const h)
    refine ⟨hshift.sub hd, ?_⟩
    funext y
    change fderiv ℝ (fun y => (fwdDiff h)^[n] g (y + h) - (fwdDiff h)^[n] g y) y =
      (fwdDiff h)^[n] (fderiv ℝ g) (y + h) - (fwdDiff h)^[n] (fderiv ℝ g) y
    rw [fderiv_fun_sub (hshift y) (hd y), fderiv_comp_add_right, hf]

/-- One step of the mean value estimate: a bound on `δ_h^k (Dg)` gives a bound on
`δ_h^{k+1} g`. -/
theorem norm_fwdDiff_iter_succ_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V → E} (hg : Differentiable ℝ g) (h : V) (k : ℕ) {B : ℝ}
    (hB : ∀ z, ‖(fwdDiff h)^[k] (fderiv ℝ g) z‖ ≤ B) (y : V) :
    ‖(fwdDiff h)^[k + 1] g y‖ ≤ B * ‖h‖ := by
  obtain ⟨hd, hf⟩ := fderiv_fwdDiff_iter hg h k
  rw [Function.iterate_succ_apply']
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := (fwdDiff h)^[k] g)
    (x := y) (y := y + h) (fun z _ => hd z) (fun z _ => by rw [hf]; exact hB z)
    trivial trivial
  simpa [fwdDiff] using this

/-- For a smooth compactly supported function, `‖δ_h^k φ (y)‖ ≤ A ‖h‖^k` for all `h`, `y`. -/
theorem exists_norm_fwdDiff_iter_le {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (k : ℕ) :
    ∃ A : ℝ, ∀ h y, ‖(fwdDiff h)^[k] φ y‖ ≤ A * ‖h‖ ^ k := by
  -- induction on `k`, simultaneously for all iterated derivatives of `φ`
  suffices H : ∀ k j : ℕ, ∃ A : ℝ, ∀ h y,
      ‖(fwdDiff h)^[k] (iteratedFDeriv ℝ j φ) y‖ ≤ A * ‖h‖ ^ k by
    obtain ⟨A, hA⟩ := H k 0
    refine ⟨A, fun h y => ?_⟩
    have e := fwdDiff_iter_comp_linear
      (continuousMultilinearCurryFin0 ℝ V ℝ) h (iteratedFDeriv ℝ 0 φ) k y
    have hφ0 : (fun z => (continuousMultilinearCurryFin0 ℝ V ℝ) (iteratedFDeriv ℝ 0 φ z)) = φ := by
      funext z; simp
    rw [hφ0] at e
    rw [e, LinearIsometryEquiv.norm_map]
    exact hA h y
  intro k
  induction k with
  | zero =>
    intro j
    obtain ⟨A, hA⟩ := (hφ.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
      (hφc.iteratedFDeriv j)
    exact ⟨A, fun h y => by simpa using hA y⟩
  | succ k ih =>
    intro j
    obtain ⟨A, hA⟩ := ih (j + 1)
    refine ⟨A, fun h y => ?_⟩
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ j φ) :=
      hφ.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)
    have hB : ∀ z, ‖(fwdDiff h)^[k] (fderiv ℝ (iteratedFDeriv ℝ j φ)) z‖ ≤ A * ‖h‖ ^ k := by
      intro z
      have hfd : fderiv ℝ (iteratedFDeriv ℝ j φ) =
          fun w => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => V) ℝ)
            (iteratedFDeriv ℝ (j + 1) φ w) := by
        funext w
        rw [iteratedFDeriv_succ_eq_comp_left]
        simp
      have e := fwdDiff_iter_comp_linear
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => V) ℝ).toLinearEquiv h
        (iteratedFDeriv ℝ (j + 1) φ) k z
      rw [hfd]
      erw [e]
      exact (LinearIsometryEquiv.norm_map
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => V) ℝ) _).trans_le (hA h z)
    calc ‖(fwdDiff h)^[k + 1] (iteratedFDeriv ℝ j φ) y‖ ≤ A * ‖h‖ ^ k * ‖h‖ :=
          norm_fwdDiff_iter_succ_le hdiff h k hB y
      _ = A * ‖h‖ ^ (k + 1) := by ring

end Smooth

end ProjectiveFaces.LocalSmooth
