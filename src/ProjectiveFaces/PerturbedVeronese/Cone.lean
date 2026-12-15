module

public import ProjectiveFaces.PerturbedVeronese.Surface
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Example 8.4: the homogeneous parametrization

`Ŷ(u) = Y(u/|u|)` parametrizes `M_ε` by `ℝ³ ∖ {0}`; this gives connectedness, and five explicit
points show that `K_ε` affinely spans `ℝ⁵` (`N = 5`). The positive multiples of the points of
`M_ε`, lifted to height `|u|²` (the trace), are parametrized by
`Ψ(u) = (|u|², u₀², u₁², u₀u₁, u₀u₂, u₁u₂ + ε u₀⁴/|u|²) = |u|² (1, Ŷ(u))`, the paper's
`uuᵀ + ε h(u)(E₂₃ + E₃₂)` with `h(u) = u₁⁴/|u|²` (paper's numbering), in the coordinates
(trace, `X₀₀, X₁₁, X₀₁, X₀₂, X₁₂`) of `Sym₃`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.PerturbedVeronese

open ProjectiveFacesTargets ProjectiveFaces.PointwiseExamples

theorem rr_nonneg (u : U 3) : 0 ≤ rr u := by unfold rr; positivity

theorem eq_zero_of_rr {u : U 3} (h : rr u = 0) : u = 0 := by
  unfold rr at h
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  funext i; fin_cases i <;> simp [h0, h1, h2]

theorem rr_pos {u : U 3} (h : u ≠ 0) : 0 < rr u :=
  lt_of_le_of_ne (rr_nonneg u) fun h' => h (eq_zero_of_rr h'.symm)

theorem rr_smul (c : ℝ) (u : U 3) : rr (c • u) = c ^ 2 * rr u := by
  simp [rr]; ring

theorem yhat_smul (ε : ℝ) {c : ℝ} (hc : c ≠ 0) (u : U 3) : yhat ε (c • u) = yhat ε u := by
  by_cases hu : u = 0
  · simp [hu]
  have hr := (rr_pos hu).ne'
  funext i; fin_cases i <;> simp [yhat, rr_smul] <;> field_simp

theorem yhat_unit (ε : ℝ) {u : U 3} (hu : rr u = 1) : yhat ε u = ymap ε u := by
  funext i; fin_cases i <;> simp [yhat, ymap, hu]

theorem yhat_zero (ε : ℝ) : yhat ε 0 = 0 := by
  funext i; fin_cases i <;> simp [yhat, rr]

/-- `Ŷ(u) = Y(u/|u|)` for `u ≠ 0`. -/
theorem yhat_eq_ymap (ε : ℝ) {u : U 3} (hu : u ≠ 0) :
    ∃ w : U 3, rr w = 1 ∧ yhat ε u = ymap ε w := by
  have hr := rr_pos hu
  refine ⟨(Real.sqrt (rr u))⁻¹ • u, ?_, ?_⟩
  · rw [rr_smul, inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']
  · rw [← yhat_unit ε (by rw [rr_smul, inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']),
      yhat_smul ε (inv_ne_zero (Real.sqrt_pos.mpr hr).ne')]

theorem e2_unit : rr ![0, 0, 1] = 1 := by simp [rr]

theorem ymap_e2 (ε : ℝ) : ymap ε ![0, 0, 1] = 0 := by
  funext i; fin_cases i <;> simp [ymap]

/-- Every value of `Ŷ` lies on `M_ε` (`Ŷ(0) = 0` is the point over `e₂`). -/
theorem yhat_mem (ε : ℝ) (u : U 3) : yhat ε u ∈ surf ε := by
  by_cases hu : u = 0
  · rw [hu, yhat_zero, ← ymap_e2 ε]
    exact ⟨_, mem_unitSphere.mpr e2_unit, rfl⟩
  · obtain ⟨w, hw, h⟩ := yhat_eq_ymap ε hu
    rw [h]; exact ⟨w, mem_unitSphere.mpr hw, rfl⟩

theorem surf_eq (ε : ℝ) : surf ε = yhat ε '' {0}ᶜ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    rw [mem_unitSphere] at hw
    refine ⟨w, fun h => ?_, yhat_unit ε hw⟩
    rw [Set.mem_singleton_iff] at h; rw [h] at hw; simp [rr] at hw
  · rintro _ ⟨u, -, rfl⟩; exact yhat_mem ε u

theorem contDiff_rr {n : WithTop ℕ∞} : ContDiff ℝ n rr := by unfold rr; fun_prop

theorem contDiffAt_yhat (ε : ℝ) {n : WithTop ℕ∞} {u : U 3} (hu : u ≠ 0) :
    ContDiffAt ℝ n (yhat ε) u := by
  have hr := (rr_pos hu).ne'
  have hc : ContDiffAt ℝ n rr u := contDiff_rr.contDiffAt
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · show ContDiffAt ℝ n (fun u : U 3 => u 0 ^ 2 / rr u) u
    exact ContDiffAt.div (by fun_prop) hc hr
  · show ContDiffAt ℝ n (fun u : U 3 => u 1 ^ 2 / rr u) u
    exact ContDiffAt.div (by fun_prop) hc hr
  · show ContDiffAt ℝ n (fun u : U 3 => u 0 * u 1 / rr u) u
    exact ContDiffAt.div (by fun_prop) hc hr
  · show ContDiffAt ℝ n (fun u : U 3 => u 0 * u 2 / rr u) u
    exact ContDiffAt.div (by fun_prop) hc hr
  · show ContDiffAt ℝ n (fun u : U 3 => u 1 * u 2 / rr u + ε * u 0 ^ 4 / rr u ^ 2) u
    exact (ContDiffAt.div (by fun_prop) hc hr).add
      (ContDiffAt.div (by fun_prop) (hc.pow 2) (pow_ne_zero 2 hr))

theorem continuousOn_yhat (ε : ℝ) : ContinuousOn (yhat ε) {0}ᶜ := fun _ hu =>
  ((contDiffAt_yhat ε (n := 0) hu).continuousAt).continuousWithinAt

theorem isConnected_surf (ε : ℝ) : IsConnected (surf ε) := by
  rw [surf_eq]
  refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).image _ (continuousOn_yhat ε)
  rw [rank_fin_fun]; norm_num

/-! ### `N = 5` -/

theorem body_affineSpan (ε : ℝ) : affineSpan ℝ (body ε) = ⊤ := by
  rw [body, affineSpan_convexHull]
  have h0 : (0 : U 5) ∈ surf ε := by rw [← yhat_zero ε]; exact yhat_mem ε 0
  let P : Fin 5 → U 3 := ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]
  have hP : ∀ j, yhat ε (P j) ∈ vectorSpan ℝ (surf ε) := fun j => by
    simpa using vsub_mem_vectorSpan ℝ (yhat_mem ε (P j)) h0
  have hc : ∀ c : Fin 5 → ℝ, ∑ j, c j • yhat ε (P j) ∈ vectorSpan ℝ (surf ε) :=
    fun c => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hP j)
  refine affineSpan_eq_top_of_single ⟨0, h0⟩ fun k => ?_
  fin_cases k
  · convert hc ![1, ε, 0, 0, -2 * ε] using 1
    funext i; fin_cases i <;> simp [Fin.sum_univ_succ, P, yhat, rr] <;> ring_nf
  · convert hc ![0, 1, 0, 0, 0] using 1
    funext i; fin_cases i <;> simp [Fin.sum_univ_succ, P, yhat, rr] <;> ring_nf
  · convert hc ![-1, -1 - ε / 2, 2, 0, ε] using 1
    funext i; fin_cases i <;> simp [Fin.sum_univ_succ, P, yhat, rr] <;> ring_nf
  · convert hc ![-1, -ε / 2, 0, 2, ε] using 1
    funext i; fin_cases i <;> simp [Fin.sum_univ_succ, P, yhat, rr] <;> ring_nf
  · convert hc ![0, -1, 0, 0, 2] using 1
    funext i; fin_cases i <;> simp [Fin.sum_univ_succ, P, yhat, rr] <;> ring_nf

/-! ### The cone parametrization and its derivative -/

/-- The points `a = (1, 0, 0)` and `b = (1, t, t)` of the paper. -/
def ptA : U 3 := ![1, 0, 0]

/-- `b = (1, t, t)`. -/
def ptB (t : ℝ) : U 3 := ![1, t, t]

/-- `Ψ(u) = (|u|², u₀², u₁², u₀u₁, u₀u₂, u₁u₂ + ε u₀⁴/|u|²)`: the lift `|u|² (1, Ŷ(u))` of the
positive multiples of the points of `M_ε`. -/
def psi (ε : ℝ) (u : U 3) : ℝ × U 5 :=
  (rr u, ![u 0 ^ 2, u 1 ^ 2, u 0 * u 1, u 0 * u 2, u 1 * u 2 + ε * u 0 ^ 4 / rr u])

/-- The derivative of `Ψ` at `u` (`psi_hasFDerivAt`). -/
def dpsiL (ε : ℝ) (u : U 3) : U 3 →ₗ[ℝ] ℝ × U 5 where
  toFun v := (2 * dot3 u v, ![2 * u 0 * v 0, 2 * u 1 * v 1, u 0 * v 1 + u 1 * v 0,
    u 0 * v 2 + u 2 * v 0, u 1 * v 2 + u 2 * v 1 +
      ε * (4 * u 0 ^ 3 * v 0 / rr u - 2 * u 0 ^ 4 * dot3 u v / rr u ^ 2)])
  map_add' x y := by
    ext i
    · simp [dot3]; ring
    · fin_cases i <;> simp [dot3] <;> ring
  map_smul' c x := by
    ext i
    · simp [dot3]; ring
    · fin_cases i <;> simp [dot3] <;> ring

/-- `DΨ(u)` as a continuous linear map. -/
def dpsi (ε : ℝ) (u : U 3) : U 3 →L[ℝ] ℝ × U 5 := LinearMap.toContinuousLinearMap (dpsiL ε u)

theorem dpsi_apply (ε : ℝ) (u v : U 3) : dpsi ε u v = dpsiL ε u v := rfl

theorem psi_eq (ε : ℝ) {u : U 3} (hu : u ≠ 0) : psi ε u = rr u • ((1 : ℝ), yhat ε u) := by
  have hr := (rr_pos hu).ne'
  ext i
  · simp [psi]
  · fin_cases i <;> simp [psi, yhat] <;> field_simp

end ProjectiveFaces.PerturbedVeronese
