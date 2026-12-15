module

public import ProjectiveFaces.SupportData

/-!
# Hessians of supports at a point of the extreme set

Let `M` be the extreme set of a compact convex body `K`, a `C²` local graph near `p`.

* `psd_of_nonneg`: an affine function nonnegative on `M` and vanishing at `p` has a positive
  semidefinite Hessian `pencilMat f (normalDual A e)` in every `C²` local graph at `p` (second-order
  necessary condition for a minimum, from the Taylor expansion of the graph function).
* `psdCriterion` (paper, proof of Lemma 6.6, "Consequently, for `b ∈ 𝓕_p`, `A_b ⪰ 0` is equivalent
  to `b ≥ 0` on `K`"): at a point of the exposed set `U`, under the hypotheses of Theorem 6.1, a
  functional critical at `p` has a positive semidefinite Hessian exactly when it is nonnegative on
  `K`. The implication from nonnegativity is `psd_of_nonneg`; the converse (`nonneg_of_psd`, in
  `ProjectiveFaces.Variation.Nonneg`) rests on the variation of contacts.
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter Asymptotics ProjectiveFacesTargets ProjectiveFaces.SupportBase
  ProjectiveFaces.SupportData ProjectiveFaces.Graph ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

/-- **Second-order condition at a minimum.** An affine function nonnegative on `M` and vanishing at
`p` has positive semidefinite Hessian along `M` in every `C²` local graph at `p`. -/
theorem psd_of_nonneg {m b : ℕ} {M : Set (U N)} {p : U N} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 M p A Ω f W)
    {e : ℝ × U N} (hnn : ∀ x ∈ M, 0 ≤ affEval e x) (hp : affEval e p = 0) :
    (pencilMat f (normalDual A e)).PosSemidef := by
  have hcrit := (crit_of_support hnn hp).2 m b A Ω f W (IsGraphAt.mono hg (by norm_num))
  set ν := normalDual A e with hνdef
  have hν : ∀ᶠ s in 𝓝 (0 : U m), 0 ≤ ν (f s) := by
    filter_upwards [hg.1.mem_nhds hg.2.1] with s hs
    have := hnn _ (IsGraphAt.param_mem hg hs).1
    rwa [affEval_graphParam A f hp, hcrit, zero_add] at this
  have hT := graphTaylor (le_refl (2 : WithTop ℕ∞)) ⟨A, Ω, W, hg⟩
  let L : U b →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ν
  have hT' : (fun s => ν (f s) - (1 / 2 : ℝ) * ν (secondDeriv f s s)) =o[𝓝 0]
      fun s => ‖s‖ ^ 2 := by
    have := (L.isBigO_comp _ (𝓝 (0 : U m))).trans_isLittleO hT
    refine this.congr_left fun s => ?_
    simp [L, map_sub, map_smul]
  have hQ : ∀ u : U m, 0 ≤ ν (secondDeriv f u u) := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    by_contra hneg
    rw [not_le] at hneg
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
    set Q := ν (secondDeriv f u u)
    set κ := -Q / (4 * ‖u‖ ^ 2) with hκ
    have hκpos : 0 < κ := div_pos (by linarith) (by positivity)
    have h2 := hT'.def hκpos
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
      abs_norm] at h3
    have h4 := (abs_le.1 h3).2
    have hκu : κ * (t ^ 2 * ‖u‖ ^ 2) = -(t ^ 2 * Q) / 4 := by
      rw [hκ]; field_simp
    have ht2 : 0 < t ^ 2 := by positivity
    nlinarith [mul_pos ht2 (show 0 < -Q by linarith)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => by
    rw [dot_pencilMat]; exact hQ x
  have hsym : IsSymmSndFDerivAt ℝ f 0 :=
    (hg.2.2.1.contDiffAt (hg.1.mem_nhds hg.2.1)).isSymmSndFDerivAt (by simp)
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [pencilMat, star_trivial, secondDeriv]
  rw [hsym]

end ProjectiveFaces.Variation
