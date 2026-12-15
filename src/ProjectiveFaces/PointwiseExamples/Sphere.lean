module

public import ProjectiveFaces.PointwiseExamples.SphereChart

/-!
# Example 8.2: condition (ii) fails

`K` is the convex hull of `M = {(u, u₁² − u₂²) : u ∈ S³} ⊂ ℝ⁵`, with `u = (u₀, u₁, u₂, u₃)`.
Each point of `M` is exposed by `1 − u · w`, so `M` is the set of extreme points; `K` spans `ℝ⁵`.
At the point `p` over `e₀`, in the tangent coordinates `v = (u₁, u₂, u₃)`, the pencil of
Hessians is `{diag(t + s, t − s, t)}`; condition (iii) holds, condition (i) holds with `k = 1`
(the kernels are the `u₂`-axis or the `u₁`-axis), and condition (ii) fails.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace ProjectiveFaces.PointwiseExamples

open ProjectiveFacesTargets ProjectiveFaces.Graph ProjectiveFaces.Jet



theorem continuous_sphereMap : Continuous sphereMap :=
  continuous_pi fun i => by fin_cases i <;> simp [sphereMap] <;> fun_prop

/-- The nonzero singular positive semidefinite members of `{diag(t + s, t − s, t)}`. -/
theorem diag_sing {t s : ℝ} (h : SingularPSD (Matrix.diagonal ![t + s, t - s, t])) :
    0 < t ∧ (s = -t ∨ s = t) := by
  obtain ⟨h0, hpsd, v, hv, hQv⟩ := h
  rw [Matrix.posSemidef_diagonal_iff] at hpsd
  have h1 := hpsd 0; have h2 := hpsd 1; have h3 := hpsd 2
  simp at h1 h2 h3
  have ht : 0 < t := by
    rcases h3.lt_or_eq with h | h
    · exact h
    · exfalso; apply h0
      have hs : s = 0 := by linarith
      subst hs; rw [← h]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨ht, ?_⟩
  have e0 := congrFun hQv 0; have e1 := congrFun hQv 1; have e2 := congrFun hQv 2
  simp [Matrix.mulVec_diagonal] at e0 e1 e2
  rcases e2 with e2 | e2
  · linarith
  by_contra hcon
  push Not at hcon
  have a : t + s ≠ 0 := fun h => hcon.1 (by linarith)
  have b : t - s ≠ 0 := fun h => hcon.2 (by linarith)
  apply hv
  ext i; fin_cases i
  · simpa [a] using e0
  · simpa [b] using e1
  · simpa using e2

theorem sphereChart_graphAt :
    GraphAt ∞ sphereSurface spherePoint 3 2 sphereChart :=
  ⟨sphereA, sphereΩ, sphereW, sphere_isGraph⟩

theorem sphereChart_secondDeriv (u v : U 3) :
    secondDeriv sphereChart u v = (2 : ℝ) • sphereQ u v :=
  secondDeriv_of_isLittleO
    ((IsGraphAt.contDiffAt sphere_isGraph (by simp [sphereΩ])).of_le two_le_infty)
    (by funext i; fin_cases i <;> simp [sphereChart]) sphereChart_hasFDerivAt.fderiv sphereQ
    sphereQ_symm sphere_littleO u v

theorem sphere_pencil (e : Module.Dual ℝ (U 2)) :
    pencilMat sphereChart e = Matrix.diagonal
      ![-e (Pi.single 0 1) + 2 * e (Pi.single 1 1), -e (Pi.single 0 1) - 2 * e (Pi.single 1 1),
        -e (Pi.single 0 1)] := by
  ext i j
  simp only [pencilMat, sphereChart_secondDeriv, map_smul, sphereQ_apply, smul_eq_mul]
  rw [dual_apply_two]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, Pi.single_apply] <;> ring

theorem sphere_range : Set.range (pencilMat sphereChart) =
    {Q | ∃ t s : ℝ, Q = Matrix.diagonal ![t + s, t - s, t]} := by
  ext Q
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨-e (Pi.single 0 1), 2 * e (Pi.single 1 1), ?_⟩
    rw [sphere_pencil]
  · rintro ⟨t, s, rfl⟩
    refine ⟨dotL ![-t, s / 2], ?_⟩
    rw [sphere_pencil]
    congr 1; ext i; fin_cases i <;> simp [dotL_apply, Pi.single_apply] <;> ring

theorem sphere_kernels : ∀ Q ∈ Set.range (pencilMat sphereChart), SingularPSD Q →
    LinearMap.ker Q.mulVecLin = Submodule.span ℝ {Pi.single 0 1} ∨
    LinearMap.ker Q.mulVecLin = Submodule.span ℝ {Pi.single 1 1} := by
  intro Q hQ hsing
  rw [sphere_range] at hQ
  obtain ⟨t, s, rfl⟩ := hQ
  obtain ⟨ht, hs | hs⟩ := diag_sing hsing <;> subst hs
  · left
    refine ker_diagonal_single (by simp) fun i hi => ?_
    fin_cases i <;> simp at hi ⊢ <;> linarith
  · right
    refine ker_diagonal_single (by simp) fun i hi => ?_
    fin_cases i <;> simp at hi ⊢ <;> linarith

theorem sphere_condI : CondI sphereChart 1 := by
  intro Q hQ hsing
  rcases sphere_kernels Q hQ hsing with h | h <;> rw [h, finrank_span_single]

theorem sphere_condIII : CondIII sphereChart := by
  intro e e' h
  rw [sphere_pencil, sphere_pencil] at h
  have h2 := congrFun (congrFun h 2) 2
  have h0 := congrFun (congrFun h 0) 0
  simp at h2 h0
  have h1 : e (Pi.single 1 1) = e' (Pi.single 1 1) := by linarith
  have h2' : e (Pi.single 0 1) = e' (Pi.single 0 1) := by linarith
  exact LinearMap.ext fun x => by rw [dual_apply_two e x, dual_apply_two e' x, h1, h2']

theorem sphere_not_condII : ¬ CondII sphereChart := by
  intro h
  obtain ⟨Q, hQ, hsing, hQv⟩ := h (Pi.single 2 1)
  rw [sphere_range] at hQ
  obtain ⟨t, s, rfl⟩ := hQ
  have ht := (diag_sing hsing).1
  have := congrFun hQv 2
  simp [Matrix.mulVec_diagonal] at this
  linarith

theorem sphere_extreme : Set.extremePoints ℝ sphereBody = sphereSurface ∧
    ∀ w ∈ unitSphere 4, (∀ x ∈ sphereBody, 0 ≤ sphereExpose w x) ∧
      {x | x ∈ sphereBody ∧ sphereExpose w x = 0} = {sphereMap w} := by
  have hM : IsCompact sphereSurface := (isCompact_unitSphere 4).image continuous_sphereMap
  let a : U 4 → U 5 := fun w => ![-w 0, -w 1, -w 2, -w 3, 0]
  have hexp : ∀ w x, sphereExpose w x = 1 + dotL (a w) x := fun w x => by
    simp [sphereExpose, dotL_apply, a, Fin.sum_univ_five, Fin.sum_univ_four]; ring
  have hval : ∀ w u, w ∈ unitSphere 4 → u ∈ unitSphere 4 →
      1 + dotL (a w) (sphereMap u) = (∑ i, (u i - w i) ^ 2) / 2 := fun w u hw hu => by
    rw [← one_sub_dot hu hw]
    simp [dotL_apply, a, sphereMap, Fin.sum_univ_five, Fin.sum_univ_four]; ring
  have hdata : ∀ w ∈ unitSphere 4, (∀ y ∈ sphereSurface, 0 ≤ 1 + dotL (a w) y) ∧
      (∀ y ∈ sphereSurface, 1 + dotL (a w) y = 0 → y = sphereMap w) ∧
      1 + dotL (a w) (sphereMap w) = 0 := by
    intro w hw
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [hval w u hw hu]
      exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
    · rintro _ ⟨u, hu, rfl⟩ h0
      rw [hval w u hw hu] at h0
      rw [eq_of_sum_sq_sub (by linarith : ∑ i, (u i - w i) ^ 2 = 0)]
    · rw [hval w w hw hw]; simp
  refine ⟨extremePoints_hull hM fun x hx => ?_, fun w hw => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨dotL (a w), 1, hdata w hw⟩
  · obtain ⟨h1, h2, h3⟩ := hdata w hw
    have := (exposed_level hM ⟨w, hw, rfl⟩ (dotL (a w)) 1 h1 h2 h3).1
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hexp]; exact convexHull_nonneg (dotL (a w)) 1 h1 x hx
    · simp_rw [hexp]; exact this

theorem sphere_affineSpan : affineSpan ℝ sphereBody = ⊤ := by
  rw [sphereBody, affineSpan_convexHull]
  have hmem : ∀ (k : Fin 4) (c : ℝ), c ^ 2 = 1 → sphereMap (c • Pi.single k 1) ∈ sphereSurface :=
    fun k c hc => ⟨_, by simp [unitSphere, Pi.single_apply, hc], rfl⟩
  have hd : ∀ k : Fin 4, sphereMap (Pi.single k 1) - sphereMap ((-1 : ℝ) • Pi.single k 1) ∈
      vectorSpan ℝ sphereSurface := fun k =>
    vsub_mem_vectorSpan ℝ (by simpa using hmem k 1 (by norm_num)) (hmem k (-1) (by norm_num))
  have hsingle : ∀ k : Fin 4, (Pi.single (Fin.castSucc k) 1 : U 5) ∈ vectorSpan ℝ sphereSurface := by
    intro k
    have := Submodule.smul_mem _ (1 / 2 : ℝ) (hd k)
    convert this using 1
    ext i; fin_cases k <;> fin_cases i <;> simp [sphereMap, Pi.single_apply] <;> norm_num
  refine affineSpan_eq_top_of_single ⟨_, hmem 0 1 (by norm_num)⟩ fun j => ?_
  by_cases hj : j = 4
  · subst hj
    have h1 := vsub_mem_vectorSpan ℝ (by simpa using hmem 1 1 (by norm_num))
      (by simpa using hmem 3 1 (by norm_num) : sphereMap (Pi.single 3 1) ∈ sphereSurface)
    have := Submodule.sub_mem _ (Submodule.add_mem _ h1 (hsingle 3)) (hsingle 1)
    convert this using 1
    ext i; fin_cases i <;> simp [sphereMap, Matrix.vecHead, Matrix.vecTail]
  · have : j = Fin.castSucc ⟨j, by omega⟩ := by ext; simp
    rw [this]; exact hsingle _

/-- **Example 8.2** (condition (ii) fails). The hull `K` of `M = {(u, u₁² − u₂²) : u ∈ S³}` is
compact and convex, spans `ℝ⁵` (so `N = 5`), and `M` is its set of extreme points, each exposed by
`1 − u · w`. At `p` over `e₀`, `M` is a smooth local graph over `v = (u₁, u₂, u₃)` whose pencil of
Hessians is `{diag(t + s, t − s, t)}`; its nonzero singular positive semidefinite members have
kernel the `u₁`-axis or the `u₂`-axis. For every `C²` local graph of the extreme points at `p`:
`m = 3`, `b = 2`, (i) holds with `k = 1`, (iii) holds and (ii) fails. -/
theorem sphereGraph :
    IsCompact sphereBody ∧ Convex ℝ sphereBody ∧ affineSpan ℝ sphereBody = ⊤ ∧
    Set.extremePoints ℝ sphereBody = sphereSurface ∧
    (∀ w ∈ unitSphere 4, (∀ x ∈ sphereBody, 0 ≤ sphereExpose w x) ∧
      {x | x ∈ sphereBody ∧ sphereExpose w x = 0} = {sphereMap w}) ∧
    GraphAt ∞ (Set.extremePoints ℝ sphereBody) spherePoint 3 2 sphereChart ∧
    Set.range (pencilMat sphereChart) =
      {Q | ∃ t s : ℝ, Q = Matrix.diagonal ![t + s, t - s, t]} ∧
    (∀ Q ∈ Set.range (pencilMat sphereChart), SingularPSD Q →
      LinearMap.ker Q.mulVecLin = Submodule.span ℝ {Pi.single 0 1} ∨
      LinearMap.ker Q.mulVecLin = Submodule.span ℝ {Pi.single 1 1}) ∧
    ∀ (m b : ℕ) (f : U m → U b),
      GraphAt 2 (Set.extremePoints ℝ sphereBody) spherePoint m b f →
      m = 3 ∧ b = 2 ∧ CondI f 1 ∧ CondIII f ∧ ¬ CondII f := by
  obtain ⟨hext, hexp⟩ := sphere_extreme
  have hg : GraphAt ∞ (Set.extremePoints ℝ sphereBody) spherePoint 3 2 sphereChart := by
    rw [hext]; exact sphereChart_graphAt
  refine ⟨ProjectiveFaces.Hull.compactHull
      ((isCompact_unitSphere 4).image continuous_sphereMap), convex_convexHull ℝ _,
    sphere_affineSpan, hext, hexp, hg, sphere_range, sphere_kernels, ?_⟩
  intro m b f hf
  obtain ⟨hm, hb, hI, hII, hIII, -, -⟩ := chartIndependent le_rfl (GraphAt.mono hg two_le_infty) hf
  subst hm hb
  exact ⟨rfl, rfl, (hI 1).mp sphere_condI, hIII.mp sphere_condIII,
    fun h => sphere_not_condII (hII.mpr h)⟩

end ProjectiveFaces.PointwiseExamples
