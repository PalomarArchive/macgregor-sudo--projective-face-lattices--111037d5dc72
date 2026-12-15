module

public import ProjectiveFaces.PerturbedVeronese.Points
public import ProjectiveFaces.PerturbedVeronese.Deriv
public import ProjectiveFaces.PerturbedVeronese.Model

/-!
# Example 8.4: the conditions at every point of a surface do not determine the body

Fix `0 < |ε| < 1/2` and let `K_ε` be the convex hull of
`M_ε = {uuᵀ + ε u₀⁴ (E₁₂ + E₂₁) : u ∈ S²}` (paper's numbering `u₁⁴ (E₂₃ + E₃₂)`), in the affine
coordinates of the trace-one hyperplane of `Sym₃(ℝ)` (`PerturbedVeronese/Surface.lean`).

`perturbedVeronese` gives the coordinate construction. `secondForm_dOne` and
`pencilEverywhere_mTwo` state that `K_ε` satisfies every hypothesis of Theorem 7.1 except
`d ∈ {2, 4, 8}` (with `d = 1`), and every hypothesis of Corollary 7.2 except `m > 2` (with
`m = 2`), while the projective and affine equivalences fail.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology
open Filter

namespace ProjectiveFaces.PerturbedVeronese

open ProjectiveFacesTargets ProjectiveFaces.PointwiseExamples ProjectiveFaces.Graph

/-- **Example 8.4.** For `0 < |ε| < 1/2`:
* the polynomial map `x ↦ x + ε x₀² e₄`, with inverse subtracting the same term, carries the
  extreme points of the unperturbed coordinate body `K₀` onto `M_ε`;
* `K_ε` is compact and convex, affinely spans `ℝ⁵` (`N = 5`), and `M_ε` is its set of extreme
  points: `f_w = expo ε w` takes the values `1 − (u·w)² − 2ε w₁w₂(u₀² − w₀²)²` on `M_ε`, which
  are at least `(1 − 2|ε|)(1 − (u·w)²)`, so `f_w` is nonnegative on `K_ε` and vanishes there only
  at `Y(w)`;
* `M_ε` is a compact connected smooth surface, and at each of its points, for every `C²` local
  graph of `M_ε`: `m = 2`, `b = 3`, (iii) holds, the pencil of Hessians has dimension `3`, (i) holds
  with `k = 1` and (ii) holds; the second fundamental form has type `ℝ` at every point;
* the lifted cone parametrization `Ψ` has derivative `dpsi ε u` with three-dimensional image
  `T̂_u` at each `u ≠ 0`, and for `a = (1,0,0)`, `b = (1,t,t)`, `t ≠ 0`, `T̂_a ∩ T̂_b = 0` and
  `T̂_a + T̂_b` is everything;
* hence no nonzero affine function nonnegative on `K_ε` vanishes at both `Y(a)` and `Y(b/|b|)`,
  although these distinct points of `M_ε` come together as `t → 0`; so hypothesis (a) of
  Theorem 6.1 fails for every centre `c`;
* `M_ε` is not projectively equivalent to the trace-one idempotents of `Herm₃(ℝ)`, and `K_ε` is not
  affinely isomorphic to `St₃(ℝ)`. -/
theorem perturbedVeronese {ε : ℝ} (hε0 : ε ≠ 0) (hε : |ε| < 1 / 2) :
    (∀ x, shift (-ε) (shift ε x) = x) ∧ (∀ x, shift ε (shift (-ε) x) = x) ∧
    shift ε '' Set.extremePoints ℝ (body 0) = surf ε ∧
    IsCompact (body ε) ∧ Convex ℝ (body ε) ∧ affineSpan ℝ (body ε) = ⊤ ∧
    Set.extremePoints ℝ (body ε) = surf ε ∧
    (∀ w ∈ unitSphere 3, ∀ u ∈ unitSphere 3,
      affEval (expo ε w) (ymap ε u) =
        1 - dot3 u w ^ 2 - 2 * ε * w 1 * w 2 * (u 0 ^ 2 - w 0 ^ 2) ^ 2 ∧
      (1 - 2 * |ε|) * (1 - dot3 u w ^ 2) ≤ affEval (expo ε w) (ymap ε u)) ∧
    (∀ w ∈ unitSphere 3, (∀ x ∈ body ε, 0 ≤ affEval (expo ε w) x) ∧
      {x | x ∈ body ε ∧ affEval (expo ε w) x = 0} = {ymap ε w}) ∧
    IsCompact (surf ε) ∧ IsConnected (surf ε) ∧ Embedded ∞ (surf ε) 2 ∧
    (∀ p ∈ surf ε, ∀ (m b : ℕ) (f : U m → U b), GraphAt 2 (surf ε) p m b f →
      m = 2 ∧ b = 3 ∧ CondIII f ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat f))) = 3 ∧
      CondI f 1 ∧ CondII f) ∧
    (∀ p ∈ surf ε, SecondFormType (surf ε) p 1) ∧
    (∀ u : U 3, u ≠ 0 → HasFDerivAt (psi ε) (dpsi ε u) u ∧
      Module.finrank ℝ (LinearMap.range (dpsiL ε u)) = 3) ∧
    (∀ t : ℝ, t ≠ 0 →
      LinearMap.range (dpsiL ε ptA) ⊓ LinearMap.range (dpsiL ε (ptB t)) = ⊥ ∧
      LinearMap.range (dpsiL ε ptA) ⊔ LinearMap.range (dpsiL ε (ptB t)) = ⊤) ∧
    (∀ t : ℝ, t ≠ 0 → yhat ε (ptB t) ∈ surf ε ∧ yhat ε (ptB t) ≠ ymap ε ptA ∧
      ∀ e : ℝ × U 5, (∀ x ∈ body ε, 0 ≤ affEval e x) → affEval e (ymap ε ptA) = 0 →
        affEval e (yhat ε (ptB t)) = 0 → e = 0) ∧
    Tendsto (fun t => yhat ε (ptB t)) (𝓝 0) (𝓝 (ymap ε ptA)) ∧
    (∀ c : U 5, ¬ ∃ O : Set (U 5 × U 5), IsOpen O ∧
      (∀ p ∈ Set.extremePoints ℝ (body ε), (p, p) ∈ O) ∧
      ∀ p ∈ Set.extremePoints ℝ (body ε), ∀ q ∈ Set.extremePoints ℝ (body ε), (p, q) ∈ O →
        p ≠ q → ∃ e ∈ supportFamily (body ε) c, affEval e p = 0 ∧ affEval e q = 0) ∧
    ¬ ProjEquiv (surf ε) (Idem 3 1) ∧ ¬ AffIsoOn (body ε) (St 3 1) := by
  obtain ⟨hK, hcv, hext, hexpo⟩ := body_facts hε
  have h0 : |(0 : ℝ)| < 1 / 2 := by norm_num
  refine ⟨shift_shift ε, fun x => by simpa using shift_shift (-ε) x, ?_, hK, hcv,
    body_affineSpan ε, hext, ?_, hexpo, isCompact_surf ε, isConnected_surf ε, surf_embedded ε,
    fun p hp m b f hf => surf_point hε hp hf, fun p hp => surf_formType hε hp,
    fun u hu => ⟨psi_hasFDerivAt ε hu, finrank_range_dpsiL ε hu⟩,
    fun t ht => ⟨tangent_inf ε hε0 ht, tangent_sup ε hε0 ht⟩, ?_, tendsto_ptB ε,
    not_nearbySupports hε0 hε, not_projEquiv hε0, not_affIso hε0 hε⟩
  · rw [(body_facts h0).2.2.1, shift_surf]
  · intro w hw u hu
    rw [mem_unitSphere] at hw hu
    exact ⟨affEval_expo ε w hu, expo_lower ε hu hw⟩
  · intro t ht
    refine ⟨yhat_mem ε _, yhat_ptB_ne ε ht, fun e he ha hb => ?_⟩
    have hsub : surf ε ⊆ body ε := hext ▸ fun _ h => h.1
    exact no_common_support hε0 ht e (fun x hx => he x (hsub hx)) ha hb

/-- **Theorem 7.1 needs `d ≠ 1`.** `K_ε` satisfies every hypothesis of Theorem 7.1
(`ProjectiveFacesTargets.secondForm`) with `d = 1` in place of `d ∈ {2, 4, 8}` (and `m = 2`), and
`N = 3d + 2` holds, but the other two conclusions fail. -/
theorem secondForm_dOne {ε : ℝ} (hε0 : ε ≠ 0) (hε : |ε| < 1 / 2) :
    (body ε).Nonempty ∧ IsCompact (body ε) ∧ Convex ℝ (body ε) ∧ affineSpan ℝ (body ε) = ⊤ ∧
    IsCompact (Set.extremePoints ℝ (body ε)) ∧ IsConnected (Set.extremePoints ℝ (body ε)) ∧
    Embedded 2 (Set.extremePoints ℝ (body ε)) 2 ∧
    (∀ p ∈ Set.extremePoints ℝ (body ε), SecondFormType (Set.extremePoints ℝ (body ε)) p 1) ∧
    5 = 3 * 1 + 2 ∧ ¬ ProjEquiv (Set.extremePoints ℝ (body ε)) (Idem 3 1) ∧
    ¬ AffIsoOn (body ε) (St 3 1) := by
  obtain ⟨hK, hcv, hext, -⟩ := body_facts hε
  have hne : (body ε).Nonempty := ⟨ymap ε ptA, hext ▸ ptA_mem ε |>.1⟩
  rw [hext]
  exact ⟨hne, hK, hcv, body_affineSpan ε, isCompact_surf ε, isConnected_surf ε,
    fun p hp => let ⟨b, f, hg⟩ := surf_graph ε hp; ⟨b, f, GraphAt.mono hg two_le_infty⟩,
    fun p hp => surf_formType hε hp, rfl, not_projEquiv hε0, not_affIso hε0 hε⟩

/-- **Corollary 7.2 needs `m > 2`.** `K_ε` satisfies every hypothesis of Corollary 7.2
(`ProjectiveFacesTargets.pencilEverywhere`) except `2 < m`, with `m = 2` and `k = 1`; the first
conclusion ((iii) in every local graph) holds, but no `d` with `m = 2d` (so `d = 1`), even allowing
`d = 1`, gives the projective equivalence or the affine isomorphism. -/
theorem pencilEverywhere_mTwo {ε : ℝ} (hε0 : ε ≠ 0) (hε : |ε| < 1 / 2) :
    (body ε).Nonempty ∧ IsCompact (body ε) ∧ Convex ℝ (body ε) ∧ affineSpan ℝ (body ε) = ⊤ ∧
    IsCompact (Set.extremePoints ℝ (body ε)) ∧ IsConnected (Set.extremePoints ℝ (body ε)) ∧
    Embedded 2 (Set.extremePoints ℝ (body ε)) 2 ∧
    (∀ p ∈ Set.extremePoints ℝ (body ε), ∃ (b : ℕ) (f : U 2 → U b),
      GraphAt 2 (Set.extremePoints ℝ (body ε)) p 2 b f ∧ ∃ k : ℕ, CondI f k ∧ CondII f) ∧
    (∀ p ∈ Set.extremePoints ℝ (body ε), ∀ (m' b : ℕ) (f : U m' → U b),
      GraphAt 2 (Set.extremePoints ℝ (body ε)) p m' b f → CondIII f) ∧
    ¬ ∃ d : ℕ, 2 = 2 * d ∧ (ProjEquiv (Set.extremePoints ℝ (body ε)) (Idem 3 d) ∨
      AffIsoOn (body ε) (St 3 d)) := by
  obtain ⟨hK, hcv, hext, -⟩ := body_facts hε
  have hne : (body ε).Nonempty := ⟨ymap ε ptA, hext ▸ ptA_mem ε |>.1⟩
  rw [hext]
  refine ⟨hne, hK, hcv, body_affineSpan ε, isCompact_surf ε, isConnected_surf ε,
    fun p hp => let ⟨b, f, hg⟩ := surf_graph ε hp; ⟨b, f, GraphAt.mono hg two_le_infty⟩, ?_,
    fun p hp m' b f hf => surf_condIII hε hp hf, ?_⟩
  · intro p hp
    obtain ⟨b, f, hg⟩ := surf_graph ε hp
    have hg2 := GraphAt.mono hg two_le_infty
    exact ⟨b, f, hg2, 1, (surf_point hε hp hg2).2.2.2.2⟩
  · rintro ⟨d, hd, h | h⟩
    · obtain rfl : d = 1 := by omega
      exact not_projEquiv hε0 h
    · obtain rfl : d = 1 := by omega
      exact not_affIso hε0 hε h

end ProjectiveFaces.PerturbedVeronese
