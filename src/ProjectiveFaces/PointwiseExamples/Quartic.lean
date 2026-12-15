module

public import ProjectiveFaces.PointwiseExamples.QuarticMove

/-!
# Example 8.1: condition (iii) fails

`K` is the convex hull of the surface `M` of points `(uuᵀ, u₁⁴) ∈ Sym₃ × ℝ`, `u ∈ S²`. The
matrices `uuᵀ` lie in the trace-one hyperplane; we use the affine coordinates
`(X₁₁, X₂₂, X₁₂, X₁₃, X₂₃, y)` of the trace-one hyperplane times `ℝ` (the entry `X₃₃` is
`1 − X₁₁ − X₂₂` there), so `K ⊆ ℝ⁶`, numbering coordinates of `u` from `0`. Then `K` spans
`ℝ⁶` (`N = 6`), every point `[w]` of `M` is exposed by `1 − (u · w)²`, `M` is a smooth surface,
and at every point the pencil of Hessians is all binary quadratic forms: (i) holds with `k = 1`
and (ii) holds, while (iii) fails since the normal space has dimension `4 > 3`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace ProjectiveFaces.PointwiseExamples

open ProjectiveFacesTargets ProjectiveFaces.Graph ProjectiveFaces.Jet

/-- The point of `M` over `u`: coordinates `(u₀², u₁², u₀u₁, u₀u₂, u₁u₂, u₀⁴)` of `(uuᵀ, u₀⁴)`. -/
def quarticMap (u : U 3) : U 6 := ![u 0 ^ 2, u 1 ^ 2, u 0 * u 1, u 0 * u 2, u 1 * u 2, u 0 ^ 4]

/-- The surface `M`. -/
def quarticSurface : Set (U 6) := quarticMap '' unitSphere 3

/-- The body `K`: the convex hull of `M`. -/
def quarticBody : Set (U 6) := convexHull ℝ quarticSurface

/-- The affine function `x ↦ wᵀ X w` of the matrix part `X` of `x` (with `X₃₃ = 1 − X₁₁ − X₂₂`);
on `M` it is `(u · w)²` (`quarticPair_map`). -/
def quarticPair (w : U 3) (x : U 6) : ℝ :=
  w 0 ^ 2 * x 0 + w 1 ^ 2 * x 1 + w 2 ^ 2 * (1 - x 0 - x 1) + 2 * w 0 * w 1 * x 2 +
    2 * w 0 * w 2 * x 3 + 2 * w 1 * w 2 * x 4

theorem quarticMap_eq (u : U 3) : quarticMap u = pt (veroCoord u) (hq (veroCoord u)) := by
  funext i; fin_cases i <;> simp [quarticMap, pt, veroCoord, hq] <;> ring

theorem quarticSurface_eq : quarticSurface = liftH hq :=
  Set.image_congr fun u _ => quarticMap_eq u

theorem continuous_quarticMap : Continuous quarticMap :=
  continuous_pi fun i => by fin_cases i <;> simp [quarticMap] <;> fun_prop

theorem quarticPair_map (w u : U 3) : quarticPair w (quarticMap u) =
    (∑ i, u i * w i) ^ 2 + w 2 ^ 2 * (1 - ∑ i, u i ^ 2) := by
  simp [quarticPair, quarticMap, Fin.sum_univ_three]; ring

theorem quarticMap_smul {c : ℝ} (hc : c ^ 2 = 1) (w : U 3) : quarticMap (c • w) = quarticMap w := by
  funext i
  fin_cases i <;> simp [quarticMap]
  · linear_combination w 0 ^ 2 * hc
  · linear_combination w 1 ^ 2 * hc
  · linear_combination w 0 * w 1 * hc
  · linear_combination w 0 * w 2 * hc
  · linear_combination w 1 * w 2 * hc
  · linear_combination (c ^ 2 + 1) * w 0 ^ 4 * hc

/-- The linear part of `x ↦ 1 − quarticPair w x`. -/
def quarticCoef (w : U 3) : U 6 :=
  -![w 0 ^ 2 - w 2 ^ 2, w 1 ^ 2 - w 2 ^ 2, 2 * w 0 * w 1, 2 * w 0 * w 2, 2 * w 1 * w 2, 0]

theorem quarticExpose (w : U 3) (x : U 6) :
    1 - quarticPair w x = (1 - w 2 ^ 2) + dotL (quarticCoef w) x := by
  simp [quarticPair, quarticCoef, dotL_apply, Fin.sum_univ_succ]; ring

theorem quartic_extreme : Set.extremePoints ℝ quarticBody = quarticSurface ∧
    ∀ w ∈ unitSphere 3, (∀ x ∈ quarticBody, 0 ≤ 1 - quarticPair w x) ∧
      {x | x ∈ quarticBody ∧ 1 - quarticPair w x = 0} = {quarticMap w} := by
  have hM : IsCompact quarticSurface := (isCompact_unitSphere 3).image continuous_quarticMap
  have hval : ∀ w u, w ∈ unitSphere 3 → u ∈ unitSphere 3 →
      (1 - w 2 ^ 2) + dotL (quarticCoef w) (quarticMap u) =
        ∑ i, (u i - (∑ k, u k * w k) * w i) ^ 2 := fun w u hw hu => by
    rw [← quarticExpose, quarticPair_map, ← one_sub_dot_sq hu hw]
    simp only [unitSphere, Set.mem_ofPred_eq] at hu; rw [hu]; ring
  have hdata : ∀ w ∈ unitSphere 3,
      (∀ y ∈ quarticSurface, 0 ≤ (1 - w 2 ^ 2) + dotL (quarticCoef w) y) ∧
      (∀ y ∈ quarticSurface, (1 - w 2 ^ 2) + dotL (quarticCoef w) y = 0 → y = quarticMap w) ∧
      (1 - w 2 ^ 2) + dotL (quarticCoef w) (quarticMap w) = 0 := by
    intro w hw
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [hval w u hw hu]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · rintro _ ⟨u, hu, rfl⟩ h0
      have h1 : (∑ i, u i * w i) ^ 2 = 1 := by
        rw [← quarticExpose, quarticPair_map] at h0
        simp only [unitSphere, Set.mem_ofPred_eq] at hu
        rw [hu] at h0; linarith
      rw [eq_smul_of_dot_sq hu hw h1, quarticMap_smul h1]
    · rw [hval w w hw hw]
      have h1 : ∑ k, w k * w k = 1 := by
        have := hw; simp only [unitSphere, Set.mem_ofPred_eq] at this
        rw [← this]; exact Finset.sum_congr rfl fun k _ => by ring
      simp [h1]
  refine ⟨extremePoints_hull hM fun x hx => ?_, fun w hw => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨dotL (quarticCoef w), 1 - w 2 ^ 2, hdata w hw⟩
  · obtain ⟨h1, h2, h3⟩ := hdata w hw
    have := (exposed_level hM ⟨w, hw, rfl⟩ (dotL (quarticCoef w)) (1 - w 2 ^ 2) h1 h2 h3).1
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [quarticExpose]; exact convexHull_nonneg (dotL (quarticCoef w)) _ h1 x hx
    · simp_rw [quarticExpose]; exact this

/-- Six points of `S²` whose images, together with the image `0` of `e₂`, affinely span `ℝ⁶`. -/
def quarticPts : Fin 6 → U 3 :=
  ![![1, 0, 0], ![0, 1, 0], ![3 / 5, 4 / 5, 0], ![3 / 5, 0, 4 / 5], ![0, 3 / 5, 4 / 5],
    ![5 / 13, 0, 12 / 13]]

theorem quartic_affineSpan : affineSpan ℝ quarticBody = ⊤ := by
  rw [quarticBody, affineSpan_convexHull]
  have h0 : (0 : U 6) ∈ quarticSurface :=
    ⟨Pi.single 2 1, by simp [unitSphere, Fin.sum_univ_three], by
      funext i; fin_cases i <;> simp [quarticMap]⟩
  have hP : ∀ j, quarticMap (quarticPts j) ∈ vectorSpan ℝ quarticSurface := fun j => by
    have hu : quarticPts j ∈ unitSphere 3 := by
      fin_cases j <;> simp [quarticPts, unitSphere, Fin.sum_univ_three] <;> norm_num
    show _ ∈ vectorSpan ℝ (quarticMap '' unitSphere 3)
    simpa using vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem quarticMap hu) h0
  have hc : ∀ c : Fin 6 → ℝ, ∑ j, c j • quarticMap (quarticPts j) ∈ vectorSpan ℝ quarticSurface :=
    fun c => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hP j)
  refine affineSpan_eq_top_of_single ⟨0, h0⟩ fun k => ?_
  fin_cases k
  · convert hc ![-2641 / 1584, 0, 0, 105625 / 6336, 0, -142805 / 6336] using 1
    funext i; fin_cases i <;> simp [Fin.sum_univ_succ, quarticMap, quarticPts] <;> norm_num
  · convert hc ![0, 1, 0, 0, 0, 0] using 1
    funext i; fin_cases i <;> simp [Fin.sum_univ_succ, quarticMap, quarticPts] <;> norm_num
  · convert hc ![35 / 66, -4 / 3, 25 / 12, -4225 / 528, 0, 28561 / 2640] using 1
    funext i; fin_cases i <;> simp [Fin.sum_univ_succ, quarticMap, quarticPts] <;> norm_num
  · convert hc ![35 / 66, 0, 0, -3125 / 528, 0, 28561 / 2640] using 1
    funext i; fin_cases i <;> simp [Fin.sum_univ_succ, quarticMap, quarticPts] <;> norm_num
  · convert hc ![0, -3 / 4, 0, 0, 25 / 12, 0] using 1
    funext i; fin_cases i <;> simp [Fin.sum_univ_succ, quarticMap, quarticPts] <;> norm_num
  · convert hc ![4225 / 1584, 0, 0, -105625 / 6336, 0, 142805 / 6336] using 1
    funext i; fin_cases i <;> simp [Fin.sum_univ_succ, quarticMap, quarticPts] <;> norm_num

/-- At each point of `M` there is a smooth local graph with two tangent and four normal
coordinates whose pencil contains every symmetric `2 × 2` matrix. -/
theorem quartic_graph {p : U 6} (hp : p ∈ quarticSurface) :
    ∃ w : U 3, GraphAt ∞ quarticSurface p 2 4 (liftF (moveH w)) := by
  obtain ⟨w, hw, rfl⟩ := hp
  have key : ∀ w' ∈ unitSphere 3, w' 2 ≤ 0 →
      GraphAt ∞ quarticSurface (quarticMap w') 2 4 (liftF (moveH w')) := fun w' hw' h2 => by
    rw [quarticSurface_eq, quarticMap_eq]; exact move_graph hw' h2
  rcases le_or_gt (w 2) 0 with h | h
  · exact ⟨w, key w hw h⟩
  · have hw' : -w ∈ unitSphere 3 := by simpa [unitSphere] using hw
    refine ⟨-w, ?_⟩
    have := key (-w) hw' (by simp; linarith)
    have e : quarticMap (-w) = quarticMap w := by
      rw [show -w = (-1 : ℝ) • w by simp]; exact quarticMap_smul (by norm_num) w
    rwa [e] at this

/-- **Example 8.1** (condition (iii) fails). The hull `K` of `M = {(uuᵀ, u₁⁴) : u ∈ S²}`, in the
affine coordinates of the trace-one hyperplane times `ℝ`, is compact and convex and spans `ℝ⁶`
(`N = 6`). On `M` the affine function `quarticPair w` is `(u · w)²`, and `1 − (u · w)²` exposes
`[w]`, so `M` is the set of extreme points. `M` is a smooth surface, and at each of its points, for
every `C²` local graph of the extreme points: `m = 2`, `b = 4`, the pencil of Hessians has
dimension `3` (all binary quadratic forms), (i) holds with `k = 1`, (ii) holds and (iii) fails. -/
theorem quarticLift :
    IsCompact quarticBody ∧ Convex ℝ quarticBody ∧ affineSpan ℝ quarticBody = ⊤ ∧
    Set.extremePoints ℝ quarticBody = quarticSurface ∧
    (∀ w u : U 3, quarticPair w (quarticMap u) =
      (∑ i, u i * w i) ^ 2 + w 2 ^ 2 * (1 - ∑ i, u i ^ 2)) ∧
    (∀ w ∈ unitSphere 3, (∀ x ∈ quarticBody, 0 ≤ 1 - quarticPair w x) ∧
      {x | x ∈ quarticBody ∧ 1 - quarticPair w x = 0} = {quarticMap w}) ∧
    Embedded ∞ (Set.extremePoints ℝ quarticBody) 2 ∧
    ∀ p ∈ Set.extremePoints ℝ quarticBody, ∀ (m b : ℕ) (f : U m → U b),
      GraphAt 2 (Set.extremePoints ℝ quarticBody) p m b f →
      m = 2 ∧ b = 4 ∧ Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat f))) = 3 ∧
      CondI f 1 ∧ CondII f ∧ ¬ CondIII f := by
  obtain ⟨hext, hexp⟩ := quartic_extreme
  refine ⟨ProjectiveFaces.Hull.compactHull
      ((isCompact_unitSphere 3).image continuous_quarticMap), convex_convexHull ℝ _,
    quartic_affineSpan, hext, quarticPair_map, hexp, ?_, ?_⟩
  · intro p hp
    rw [hext] at hp ⊢
    obtain ⟨w, hg⟩ := quartic_graph hp
    exact ⟨4, _, hg⟩
  · intro p hp m b f hf
    rw [hext] at hp hf
    obtain ⟨w, hg⟩ := quartic_graph hp
    obtain ⟨hm, hb, hI, hII, hIII, hfin, -⟩ :=
      chartIndependent le_rfl (GraphAt.mono hg two_le_infty) hf
    subst hm hb
    have hall := lift_pencil_all (contDiff_moveH w)
    have hc : ContDiffAt ℝ 2 (liftF (moveH w)) 0 :=
      (contDiffAt_liftF (contDiff_moveH w) (by simp [rsq])).of_le two_le_infty
    have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat f))) = 3 := by
      rw [ProjectiveFaces.Jet.finrank_pencil, ← hfin, ← ProjectiveFaces.Jet.finrank_pencil,
        finrank_pencil_two hc hall]
    obtain ⟨hI0, hII0⟩ := condI_condII_of_two hall
    refine ⟨rfl, rfl, h3, (hI 1).mp hI0, hII.mp hII0, fun h => ?_⟩
    have h3' : Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat (liftF (moveH w))))) <
        4 := by rw [finrank_pencil_two hc hall]; norm_num
    exact not_condIII_of_finrank h3' (hIII.mpr h)

end ProjectiveFaces.PointwiseExamples
