module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# Forward differences of multilinear expressions

* `fwdDiff_iter_bilin_shift`: the discrete Leibniz rule for a biadditive map,
  `δ_h^n B(f, g)(y) = ∑_{a + b = n} (n choose a) B(δ_h^a f (y), δ_h^b g (y + a h))`.
* `tupleWeight q k n`: the sum over `k`-tuples `(c₁, …, c_k)` with `c₁ + ⋯ + c_k = n` of `∏ q (cᵢ)`,
  defined by recursion on `k`.
* `norm_fwdDiff_iter_multilinear_le`: if `‖δ_h^i f (x + s h)‖ ≤ q i` for `i, s ≤ L`, then for a
  continuous `k`-linear map `M` and `t + n ≤ L`,
  `‖δ_h^n [y ↦ M (f y, …, f y)] (x + t h)‖ ≤ ‖M‖ 2^(n k) tupleWeight q k n`.
-/

@[expose] public section

open Finset

namespace ProjectiveFaces.Nested

section Algebra

variable {M E F K : Type*} [AddCommMonoid M] [AddCommGroup E] [AddCommGroup F] [AddCommGroup K]

/-- **Discrete Leibniz rule** for a biadditive map, with the translate on the second factor. -/
theorem fwdDiff_iter_bilin_shift (B : E →+ F →+ K) (f : M → E) (g : M → F) (h : M) (n : ℕ)
    (y : M) :
    (fwdDiff h)^[n] (fun z => B (f z) (g z)) y =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 •
        B ((fwdDiff h)^[ij.1] f y) ((fwdDiff h)^[ij.2] g (y + ij.1 • h)) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (fwdDiff h)^[n] (fun z => B (f z) (g z)) (y + h) -
      (fwdDiff h)^[n] (fun z => B (f z) (g z)) y = _
    rw [ih, ih, ← Finset.sum_sub_distrib, Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i l => B ((fwdDiff h)^[i] f y) ((fwdDiff h)^[l] g (y + i • h))) n,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    rw [Nat.choose_symm_of_eq_add hij.symm]
    have hφ : (fwdDiff h)^[ij.1] f (y + h) =
        (fwdDiff h)^[ij.1 + 1] f y + (fwdDiff h)^[ij.1] f y := by
      rw [Function.iterate_succ_apply']; simp [fwdDiff]
    have hf : (fwdDiff h)^[ij.2] g (y + h + ij.1 • h) =
        (fwdDiff h)^[ij.2] g (y + (ij.1 + 1) • h) := by
      rw [succ_nsmul, add_assoc, add_comm h]
    have hf' : (fwdDiff h)^[ij.2 + 1] g (y + ij.1 • h) =
        (fwdDiff h)^[ij.2] g (y + ij.1 • h + h) - (fwdDiff h)^[ij.2] g (y + ij.1 • h) := by
      rw [Function.iterate_succ_apply']; rfl
    rw [hφ, hf, hf', show y + ij.1 • h + h = y + (ij.1 + 1) • h by
      rw [succ_nsmul, add_assoc]]
    simp only [map_add, map_sub, AddMonoidHom.add_apply, nsmul_add, smul_sub]
    abel

end Algebra

/-- `tupleWeight q k n = ∑_{c₁ + ⋯ + c_k = n} q c₁ ⋯ q c_k`, by recursion on the number `k` of
factors (the last factor is split off). -/
noncomputable def tupleWeight (q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ a ∈ range (n + 1), tupleWeight q k a * q (n - a)

theorem tupleWeight_nonneg {q : ℕ → ℝ} {L : ℕ} (hq : ∀ i ≤ L, 0 ≤ q i) (k : ℕ) {n : ℕ}
    (hn : n ≤ L) : 0 ≤ tupleWeight q k n := by
  induction k generalizing n with
  | zero => simp only [tupleWeight]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [tupleWeight]
    refine Finset.sum_nonneg fun a ha => ?_
    have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    exact mul_nonneg (ih (ha'.trans hn)) (hq _ ((Nat.sub_le _ _).trans hn))

/-- The term `(1, …, 1)` of `tupleWeight q k k`. -/
theorem pow_le_tupleWeight {q : ℕ → ℝ} {L : ℕ} (hq : ∀ i ≤ L, 0 ≤ q i) {k : ℕ} (hk : k ≤ L) :
    q 1 ^ k ≤ tupleWeight q k k := by
  induction k with
  | zero => simp [tupleWeight]
  | succ k ih =>
    simp only [tupleWeight]
    have hmem : k ∈ range (k + 1 + 1) := Finset.mem_range.2 (by omega)
    have hle := Finset.single_le_sum (f := fun a => tupleWeight q k a * q (k + 1 - a))
      (fun a ha => mul_nonneg (tupleWeight_nonneg hq k
        ((Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)).trans hk))
        (hq _ ((Nat.sub_le _ _).trans hk))) hmem
    have h1 : k + 1 - k = 1 := by omega
    simp only [h1] at hle
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (hq 1 (by omega))).trans hle

/-- Forward differences commute with additive maps . -/
theorem fwdDiff_iter_comp_additive {M E F : Type*} [AddCommMonoid M] [AddCommGroup E]
    [AddCommGroup F] {L' : Type*} [FunLike L' E F] [AddMonoidHomClass L' E F] (L : L') (h : M)
    (g : M → E) (n : ℕ) (y : M) :
    (fwdDiff h)^[n] (fun z => L (g z)) y = L ((fwdDiff h)^[n] g y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [fwdDiff, ih, map_sub]

section Multilinear

universe u

variable {V : Type*} {E : Type u} [AddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Multilinear discrete Leibniz bound.** If `‖δ_h^i f (x + s h)‖ ≤ q i` for all `i, s ≤ L`,
then for every continuous `k`-linear map `M` and `t + n ≤ L`,
`‖δ_h^n [y ↦ M (f y, …, f y)] (x + t h)‖ ≤ ‖M‖ 2^(n k) tupleWeight q k n`. -/
theorem norm_fwdDiff_iter_multilinear_le (f : V → E) (h x : V) (L : ℕ) (q : ℕ → ℝ)
    (hq : ∀ i ≤ L, ∀ s ≤ L, ‖(fwdDiff h)^[i] f (x + s • h)‖ ≤ q i) :
    ∀ (k : ℕ) {G' : Type u} [NormedAddCommGroup G'] [NormedSpace ℝ G']
      (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) G') (n t : ℕ), t + n ≤ L →
      ‖(fwdDiff h)^[n] (fun y => M (fun _ => f y)) (x + t • h)‖ ≤
        ‖M‖ * 2 ^ (n * k) * tupleWeight q k n := by
  have hq0 : ∀ i ≤ L, 0 ≤ q i := fun i hi => (norm_nonneg _).trans (hq i hi 0 (Nat.zero_le _))
  intro k
  induction k with
  | zero =>
    intro G' _ _ M n t _
    have hc : (fun y => M (fun _ => f y)) = fun _ => M 0 := by
      funext y; congr 1; funext i; exact i.elim0
    rw [hc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Function.iterate_zero, id_eq, tupleWeight]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      have : fwdDiff h (fun _ : V => M 0) = fun _ => 0 := by funext y; simp [fwdDiff]
      rw [this]
      have hz : ∀ l : ℕ, (fwdDiff h)^[l] (fun _ : V => (0 : G')) = fun _ => 0 := by
        intro l; induction l with
        | zero => rfl
        | succ l ihl => rw [Function.iterate_succ_apply', ihl]; funext y; simp [fwdDiff]
      rw [hz]; simp [tupleWeight]
  | succ k ih =>
    intro G' _ _ M n t hnt
    -- `M (f, …, f) = (M.curryRight (f, …, f)) (f)`
    have hsplit : (fun y => M (fun _ => f y)) =
        fun y => (M.curryRight (fun _ => f y)) (f y) := by
      funext y
      rw [ContinuousMultilinearMap.curryRight_apply]
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    let B : (E →L[ℝ] G') →+ E →+ G' :=
      { toFun := fun N => N.toLinearMap.toAddMonoidHom
        map_zero' := by ext; simp
        map_add' := by intro a b; ext; simp }
    have hB : ∀ N u, B N u = N u := fun _ _ => rfl
    rw [hsplit]
    have e := fwdDiff_iter_bilin_shift B (fun y => M.curryRight (fun _ => f y)) f h n (x + t • h)
    simp only [hB] at e
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have hM' : ‖M.curryRight‖ = ‖M‖ := M.curryRight_norm
    simp only [tupleWeight]
    rw [Finset.mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    simp only
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
    -- the curried factor
    have h1 : ‖(fwdDiff h)^[a] (fun y => M.curryRight (fun _ => f y)) (x + t • h)‖ ≤
        ‖M‖ * 2 ^ (a * k) * tupleWeight q k a := by
      have := ih (M := M.curryRight) a t (by omega)
      rwa [hM'] at this
    have h2 : ‖(fwdDiff h)^[n - a] f (x + t • h + a • h)‖ ≤ q (n - a) := by
      rw [add_assoc, ← add_nsmul]
      exact hq _ (by omega) _ (by omega)
    have hch : ((n.choose a : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n a
    have hT : 0 ≤ tupleWeight q k a := tupleWeight_nonneg hq0 k (by omega)
    have hqa : 0 ≤ q (n - a) := hq0 _ (by omega)
    calc (n.choose a : ℝ) * ‖((fwdDiff h)^[a] (fun y => M.curryRight (fun _ => f y)) (x + t • h))
            ((fwdDiff h)^[n - a] f (x + t • h + a • h))‖
          ≤ 2 ^ n * ((‖M‖ * 2 ^ (a * k) * tupleWeight q k a) * q (n - a)) := by
          refine mul_le_mul hch ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)
      _ ≤ ‖M‖ * 2 ^ (n * (k + 1)) * (tupleWeight q k a * q (n - a)) := by
          have h2a : (2 : ℝ) ^ (a * k) ≤ 2 ^ (n * k) :=
            pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ ha')
          have : (2 : ℝ) ^ (n * (k + 1)) = 2 ^ n * 2 ^ (n * k) := by
            rw [← pow_add]; ring_nf
          rw [this]
          have hM0 : 0 ≤ ‖M‖ := norm_nonneg _
          have := mul_le_mul_of_nonneg_left h2a (mul_nonneg hM0 (mul_nonneg hT hqa))
          nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) n]

end Multilinear

section MultilinearAnyUniverse

universe uE uG

variable {V : Type*} [AddCommGroup V] {E₀ : Type uE} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {G'' : Type uG} [NormedAddCommGroup G''] [NormedSpace ℝ G'']

/-- `norm_fwdDiff_iter_multilinear_le` for source and target spaces in any universes (both are
lifted to a common universe with `ULift`). -/
theorem norm_fwdDiff_iter_multilinear_le' (f : V → E₀) (h x : V) (L : ℕ) (q : ℕ → ℝ)
    (hq : ∀ i ≤ L, ∀ s ≤ L, ‖(fwdDiff h)^[i] f (x + s • h)‖ ≤ q i) (k : ℕ)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E₀) G'') (n t : ℕ) (hnt : t + n ≤ L) :
    ‖(fwdDiff h)^[n] (fun y => M (fun _ => f y)) (x + t • h)‖ ≤
      ‖M‖ * 2 ^ (n * k) * tupleWeight q k n := by
  let upG : G'' →L[ℝ] ULift.{uE} G'' :=
    (LinearIsometryEquiv.ulift (R := ℝ) (E := G'')).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let upE : E₀ →L[ℝ] ULift.{uG} E₀ :=
    (LinearIsometryEquiv.ulift (R := ℝ) (E := E₀)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let dnE : ULift.{uG} E₀ →L[ℝ] E₀ :=
    (LinearIsometryEquiv.ulift (R := ℝ) (E := E₀)).toContinuousLinearEquiv.toContinuousLinearMap
  have hupG : ∀ y, ‖upG y‖ = ‖y‖ := fun y => rfl
  have hupE : ∀ y, ‖upE y‖ = ‖y‖ := fun y => rfl
  have hdnE : ∀ y, ‖dnE y‖ = ‖y‖ := fun y => rfl
  let M' : ContinuousMultilinearMap ℝ (fun _ : Fin k => ULift.{uG} E₀) (ULift.{uE} G'') :=
    upG.compContinuousMultilinearMap (M.compContinuousLinearMap fun _ => dnE)
  have hM' : ‖M'‖ ≤ ‖M‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
    change ‖upG (M fun i => dnE (m i))‖ ≤ _
    rw [hupG]
    refine (M.le_opNorm _).trans (le_of_eq ?_)
    simp only [hdnE]
  have hcommF : ∀ (l : ℕ) (z : V), (fwdDiff h)^[l] (fun y => upE (f y)) z =
      upE ((fwdDiff h)^[l] f z) := fun l z =>
    fwdDiff_iter_comp_additive upE h f l z
  have hM'f : ∀ y, M' (fun _ => upE (f y)) = upG (M fun _ => f y) := fun y => rfl
  have hcomm : ∀ (l : ℕ) (z : V), (fwdDiff h)^[l] (fun y => M' (fun _ => upE (f y))) z =
      upG ((fwdDiff h)^[l] (fun y => M (fun _ => f y)) z) := by
    intro l z
    simp only [hM'f]
    exact fwdDiff_iter_comp_additive upG h _ l z
  have hq' : ∀ i ≤ L, ∀ s ≤ L, ‖(fwdDiff h)^[i] (fun y => upE (f y)) (x + s • h)‖ ≤ q i := by
    intro i hi s hs; rw [hcommF, hupE]; exact hq i hi s hs
  have := norm_fwdDiff_iter_multilinear_le (fun y => upE (f y)) h x L q hq' k
    (G' := ULift.{uE} G'') M' n t hnt
  rw [hcomm, hupG] at this
  have hT : 0 ≤ tupleWeight q k n :=
    tupleWeight_nonneg (fun i hi => (norm_nonneg _).trans (hq i hi 0 (Nat.zero_le _))) k
      (by omega)
  exact this.trans (by gcongr)

end MultilinearAnyUniverse


end ProjectiveFaces.Nested
