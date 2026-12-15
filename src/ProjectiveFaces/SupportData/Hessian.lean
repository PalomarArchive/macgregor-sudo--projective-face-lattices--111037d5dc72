module

public import ProjectiveFaces.SupportData.Defs
public import ProjectiveFaces.Jet.Taylor

/-!
# Positive definite Hessians from quadratic lower bounds

If an affine function `e` vanishes at `p` and grows at least like `κ |s|²` along a `C²` local graph
`s ↦ p + A⁻¹(s, f s)`, then `e` is critical at `p` and its Hessian `pencilMat f (normalDual A e)`
on `M` is positive definite (`posHess_of_lower`). The computation is the second-order Taylor
expansion of `f` at `0`, with the symmetry of second derivatives of `C²` maps (H. A. Schwarz).
-/

@[expose] public section

namespace ProjectiveFaces.SupportData

open Set Filter Asymptotics ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.Graph
  ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

/-- The quadratic form of the Hessian matrix is `x ↦ ν(D²f(0)(x, x))`. -/
theorem dot_pencilMat {m b : ℕ} (f : U m → U b) (ν : Module.Dual ℝ (U b)) (x : U m) :
    star x ⬝ᵥ (pencilMat f ν).mulVec x = ν (secondDeriv f x x) := by
  have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    pencilMat, star_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Quadratic growth gives a positive definite Hessian.** -/
theorem posHess_of_lower {m b : ℕ} {M : Set (U N)} {p : U N} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 M p A Ω f W)
    {e : ℝ × U N} (hp : affEval e p = 0) {κ : ℝ} (hκ : 0 < κ)
    (hlow : ∀ᶠ s in 𝓝 (0 : U m), κ * ‖s‖ ^ 2 ≤ affEval e (graphParam p A f s)) :
    (pencilMat f (normalDual A e)).PosDef := by
  have hcrit : ∀ u, linEval e (A.symm (u, 0)) = 0 :=
    crit_of_min (by exact_mod_cast (show (1 : ℕ) ≤ 2 by norm_num)) hg hp
      (hlow.mono fun s hs => le_trans (by positivity) hs)
  set ν := normalDual A e with hνdef
  have hν : ∀ᶠ s in 𝓝 (0 : U m), κ * ‖s‖ ^ 2 ≤ ν (f s) :=
    hlow.mono fun s hs => by rwa [affEval_graphParam A f hp, hcrit, zero_add] at hs
  have hT := graphTaylor (le_refl (2 : WithTop ℕ∞)) ⟨A, Ω, W, hg⟩
  let L : U b →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ν
  have hT' : (fun s => ν (f s) - (1 / 2 : ℝ) * ν (secondDeriv f s s)) =o[𝓝 0]
      fun s => ‖s‖ ^ 2 := by
    have := (L.isBigO_comp _ (𝓝 (0 : U m))).trans_isLittleO hT
    refine this.congr_left fun s => ?_
    simp [L, map_sub, map_smul]
  have hQ : ∀ u : U m, u ≠ 0 → 0 < ν (secondDeriv f u u) := by
    intro u hu
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h2 := hT'.def (show (0 : ℝ) < κ / 2 by positivity)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hν.and h2)
    set t := r / (2 * ‖u‖) with ht
    have htpos : 0 < t := by positivity
    have hdist : dist (t • u) 0 < r := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, ht]
      field_simp; linarith
    obtain ⟨h1, h3⟩ := hball hdist
    have hB : secondDeriv f (t • u) (t • u) = (t * t) • secondDeriv f u u := by
      simp [map_smul, smul_smul]
    rw [hB, map_smul, smul_eq_mul] at h3
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, abs_pow, abs_mul,
      abs_norm] at h3 h1
    have h4 := (abs_le.1 h3).2
    have : κ * (t ^ 2 * ‖u‖ ^ 2) ≤ t ^ 2 * (ν (secondDeriv f u u)) := by nlinarith
    have ht2 : 0 < t ^ 2 := by positivity
    nlinarith [mul_pos ht2 (mul_pos hκ (pow_pos hu' 2))]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => by rw [dot_pencilMat]; exact hQ x hx⟩
  have hsym : IsSymmSndFDerivAt ℝ f 0 :=
    (hg.2.2.1.contDiffAt (hg.1.mem_nhds hg.2.1)).isSymmSndFDerivAt (by simp)
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [pencilMat, star_trivial, secondDeriv]
  rw [hsym]

end ProjectiveFaces.SupportData
