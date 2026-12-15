module

public import ProjectiveFaces.SupportData.Hessian
public import ProjectiveFaces.Hull.Compact
public import ProjectiveFaces.Hull.Exact

/-!
# Exposure of extreme points by supports with positive Hessian

`exposedSet K c` is the set `U` of extreme points `p` admitting a normalized support `h` whose only
zero on the extreme points is `p` and whose Hessian along the extreme set is positive definite in
every `C²` local graph at `p`.

`exposureDense`: every open set meeting the extreme points meets `U`. Given an extreme point `x` in
the open set `O`, a linear functional `L` strictly separates `x` from the convex hull of the
compact set `M \ O`; for small `ε > 0` the function `F(y) = L(y) + ε |y - c|²` attains its maximum
on `M` at some `p ∈ O`, and the affine function `g(y) = -DF(p)(y - p)` satisfies
`g(y) ≥ ε |y - p|²` on `M`. Its rescaling at `c` is the required support. Here `|y|² = ∑ yᵢ²` in the Euclidean norm.

Reference: the separation step is the Hahn–Banach theorem in finite dimension (Rockafellar,
*Convex analysis*, Theorem 11.4); the argument is the classical proof of Straszewicz's theorem that
exposed points are dense in the extreme points (S. Straszewicz, Fund. Math. 24 (1935) 139–143).
-/

@[expose] public section

namespace ProjectiveFaces.SupportData

open Set Filter ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.Graph
open scoped _root_.Topology

variable {N : ℕ}

/-- The set `U` of extreme points exposed by a normalized support with a single zero and positive
definite Hessian. -/
def exposedSet (K : Set (U N)) (c : U N) : Set (U N) :=
  {p | p ∈ K.extremePoints ℝ ∧ ∃ h : ℝ × U N, IsSupport K c h ∧ zeros K h = {p} ∧
    PosHessAt (K.extremePoints ℝ) p h}

/-- The squared Euclidean norm `∑ zᵢ²`. -/
def sqn (z : U N) : ℝ := ∑ i, z i ^ 2

theorem sqn_nonneg (z : U N) : 0 ≤ sqn z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqn_eq_zero {z : U N} (h : sqn z = 0) : z = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (z i)).1 h
  funext i; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (this i (Finset.mem_univ _))

theorem norm_sq_le_sqn (z : U N) : ‖z‖ ^ 2 ≤ sqn z := by
  have h : ‖z‖ ≤ Real.sqrt (sqn z) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => z i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  calc ‖z‖ ^ 2 ≤ Real.sqrt (sqn z) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = sqn z := Real.sq_sqrt (sqn_nonneg z)

theorem continuous_sqn : Continuous (sqn : U N → ℝ) := by unfold sqn; fun_prop

/-- The expansion `F(y) - F(p) = -g(y) + ε|y - p|²` for `F = L + ε|· - c|²`. -/
theorem expand (L : U N →L[ℝ] ℝ) (ε : ℝ) (c p y : U N) :
    (L y + ε * sqn (y - c)) - (L p + ε * sqn (p - c)) =
      -affEval (-(∑ i, (-(L (Pi.single i 1)) - 2 * ε * (p i - c i)) * p i),
        fun i => -(L (Pi.single i 1)) - 2 * ε * (p i - c i)) y + ε * sqn (y - p) := by
  have hL : L y - L p = ∑ i, (y i - p i) * L (Pi.single i 1) := by
    rw [← map_sub]
    have := LinearMap.pi_apply_eq_sum_univ (L : U N →ₗ[ℝ] ℝ) (y - p)
    have hs : ∀ i : Fin N, (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      intro i; funext j; simp [Pi.single_apply, eq_comm]
    simpa [hs, smul_eq_mul] using this
  have : L y + ε * sqn (y - c) - (L p + ε * sqn (p - c)) =
      (L y - L p) + ε * (sqn (y - c) - sqn (p - c)) := by ring
  rw [this, hL]
  simp only [sqn, affEval, Pi.sub_apply, ← Finset.sum_sub_distrib, Finset.mul_sum, neg_add,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Density of exposed points.** For a compact convex body with full affine hull in `ℝ^N`,
`N > 0`, compact set of extreme points and interior normalizing point `c`, every open set meeting
the extreme points meets `exposedSet K c`. -/
theorem exposureDense {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤) (hN : 0 < N) {c : U N} (hc : c ∈ interior K)
    (hMc : IsCompact (K.extremePoints ℝ)) {O : Set (U N)} (hO : IsOpen O)
    (hne : (O ∩ K.extremePoints ℝ).Nonempty) : (O ∩ exposedSet K c).Nonempty := by
  set M := K.extremePoints ℝ with hMdef
  obtain ⟨x, hxO, hxM⟩ := hne
  -- separation of `x` from the hull of `M \ O`
  have hS : IsCompact (M \ O) := hMc.diff hO
  have hxS : x ∉ convexHull ℝ (M \ O) := by
    have hconv := (hcv.mem_extremePoints_iff_convex_sdiff).1 hxM
    have : convexHull ℝ (M \ O) ⊆ K \ {x} :=
      convexHull_min (fun y hy => ⟨extremePoints_subset hy.1, fun h => hy.2 (h ▸ hxO)⟩) hconv.2
    exact fun h => (this h).2 rfl
  obtain ⟨L, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) (ProjectiveFaces.Hull.compactHull hS) (convex_singleton x)
    isClosed_singleton (disjoint_singleton_right.2 hxS)
  have hvx : v < L x := hv x rfl
  -- a bound for `|y - c|²` on `M`
  obtain ⟨R, hR⟩ := (hMc.image (continuous_sqn.comp (continuous_id.sub continuous_const))).bddAbove
  set R' := max R 0
  have hR' : ∀ y ∈ M, sqn (y - c) ≤ R' := fun y hy => le_max_of_le_left (hR ⟨y, hy, rfl⟩)
  set ε := (v - u) / (R' + 1) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  set F : U N → ℝ := fun y => L y + ε * sqn (y - c)
  have hFc : Continuous F := by
    simp only [F]; exact L.continuous.add (continuous_const.mul
      (continuous_sqn.comp (continuous_id.sub continuous_const)))
  obtain ⟨p, hpM, hpmax⟩ := hMc.exists_isMaxOn ⟨x, hxM⟩ hFc.continuousOn
  have hpO : p ∈ O := by
    by_contra hpO
    have h1 : L p < u := hu p (subset_convexHull ℝ _ ⟨hpM, hpO⟩)
    have h2 : ε * sqn (p - c) ≤ ε * R' := mul_le_mul_of_nonneg_left (hR' p hpM) hε.le
    have h3 : ε * R' < v - u := by
      rw [hεdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have h4 : F x ≤ F p := hpmax hxM
    have h5 : L x ≤ F x := le_add_of_nonneg_right (mul_nonneg hε.le (sqn_nonneg _))
    simp only [F] at h4 h5; linarith
  -- the exposing affine function
  set g : ℝ × U N := (-(∑ i, (-(L (Pi.single i 1)) - 2 * ε * (p i - c i)) * p i),
    fun i => -(L (Pi.single i 1)) - 2 * ε * (p i - c i)) with hgdef
  have hgM : ∀ y ∈ M, ε * sqn (y - p) ≤ affEval g y := by
    intro y hy
    have := expand L ε c p y
    have hle : F y ≤ F p := hpmax hy
    simp only [F] at hle; linarith
  have hgp : affEval g p = 0 := by
    have := expand L ε c p p
    simp only [sub_self] at this
    have h0 : sqn (0 : U N) = 0 := by simp [sqn]
    rw [h0, mul_zero, add_zero] at this; linarith
  -- `g ≥ 0` on `K`
  have hKhull : convexHull ℝ M = K := ProjectiveFaces.Hull.exactExt hKc hcv
  let φ : U N →ᵃ[ℝ] ℝ := (linForm g).toAffineMap + AffineMap.const ℝ (U N) g.1
  have hφ : ∀ y, φ y = affEval g y := fun y => by simp [φ, affEval_eq, add_comm]
  have hgK : ∀ y ∈ K, 0 ≤ affEval g y := by
    have hcvx : Convex ℝ {y | 0 ≤ affEval g y} := by
      have := (convex_Ici (0 : ℝ)).affine_preimage φ
      simpa [Set.preimage, hφ] using this
    intro y hy
    rw [← hKhull] at hy
    exact convexHull_min (fun z hz => le_trans (mul_nonneg hε.le (sqn_nonneg _)) (hgM z hz))
      hcvx hy
  -- a second extreme point
  obtain ⟨q, hqM, hqp⟩ : ∃ q ∈ M, q ≠ p := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hsub : K ⊆ {p} := by
      rw [← hKhull]; exact convexHull_min (fun z hz => hcon z hz) (convex_singleton p)
    have htop : affineSpan ℝ ({p} : Set (U N)) = ⊤ :=
      top_le_iff.1 (hfull ▸ affineSpan_mono ℝ hsub)
    have h0 : (0 : U N) ∈ affineSpan ℝ ({p} : Set (U N)) := htop ▸ AffineSubspace.mem_top ℝ _ _
    have h1 : (Pi.single ⟨0, hN⟩ 1 : U N) ∈ affineSpan ℝ ({p} : Set (U N)) :=
      htop ▸ AffineSubspace.mem_top ℝ _ _
    rw [AffineSubspace.mem_affineSpan_singleton] at h0 h1
    have := congrFun (h1.trans h0.symm) ⟨0, hN⟩
    simp at this
  have hsqpos : 0 < sqn (q - p) := by
    rcases (sqn_nonneg (q - p)).lt_or_eq with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 (sqn_eq_zero h.symm)) hqp
  have hgq : 0 < affEval g q := lt_of_lt_of_le (mul_pos hε hsqpos) (hgM q hqM)
  have hg0 : g ≠ 0 := fun h => by rw [h] at hgq; simp [affEval] at hgq
  obtain ⟨hgc, hsup, hzero⟩ := renormalize hfull hg0 hgK ⟨p, extremePoints_subset hpM, hgp⟩ hc
  refine ⟨p, hpO, hpM, renormAt c g, hsup, ?_, ?_⟩
  · ext y
    simp only [mem_zeros, hzero, mem_singleton_iff]
    constructor
    · rintro ⟨hy, hy0⟩
      have := hgM y hy
      rw [hy0] at this
      have h0 : sqn (y - p) = 0 :=
        le_antisymm (by nlinarith [sqn_nonneg (y - p)]) (sqn_nonneg _)
      exact sub_eq_zero.1 (sqn_eq_zero h0)
    · rintro rfl; exact ⟨hpM, hgp⟩
  · intro m b A Ω f W hg
    refine posHess_of_lower hg ((hzero p).2 hgp)
      (κ := ε / (affEval g c * (‖(A : U N →L[ℝ] U m × U b)‖ ^ 2 + 1))) (by positivity) ?_
    filter_upwards [hg.1.mem_nhds hg.2.1] with s hs
    have hmem := (IsGraphAt.param_mem hg hs).1
    have hlow := hgM _ hmem
    rw [affEval_renormAt]
    set z := graphParam p A f s - p
    have hz : z = A.symm (s, f s) := by simp [z, graphParam]
    have hs1 : ‖s‖ ≤ ‖(A : U N →L[ℝ] U m × U b)‖ * ‖z‖ := by
      calc ‖s‖ ≤ ‖((s, f s) : U m × U b)‖ := le_max_left _ _
        _ = ‖A z‖ := by rw [hz]; simp
        _ ≤ _ := (A : U N →L[ℝ] U m × U b).le_opNorm z
    have hs2 : ‖s‖ ^ 2 ≤ (‖(A : U N →L[ℝ] U m × U b)‖ ^ 2 + 1) * sqn z := by
      have := norm_sq_le_sqn z
      have h3 : ‖s‖ ^ 2 ≤ ‖(A : U N →L[ℝ] U m × U b)‖ ^ 2 * ‖z‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hs1 2
      nlinarith [norm_nonneg z, sq_nonneg ‖(A : U N →L[ℝ] U m × U b)‖, sqn_nonneg z]
    have hA : 0 < ‖(A : U N →L[ℝ] U m × U b)‖ ^ 2 + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h5 : ε * ‖s‖ ^ 2 ≤ (‖(A : U N →L[ℝ] U m × U b)‖ ^ 2 + 1) * affEval g (graphParam p A f s) :=
      by nlinarith
    calc ε * ‖s‖ ^ 2 ≤ (‖(A : U N →L[ℝ] U m × U b)‖ ^ 2 + 1) * affEval g (graphParam p A f s) := h5
      _ = (affEval g c)⁻¹ * affEval g (graphParam p A f s) *
          (affEval g c * (‖(A : U N →L[ℝ] U m × U b)‖ ^ 2 + 1)) := by
        field_simp

end ProjectiveFaces.SupportData
