module

public import ProjectiveFaces.Charts
public import ProjectiveFaces.AllCentres

/-!
# The closed chain of perspectivities through `e₂`

Setting of Section 4 of the paper: `K` compact convex whose faces form a projective plane, `h` an
exposing family and `e` a triangle (the paper's `e₁, e₂, e₃` are `e 0, e 1, e 2`; `X, Y, Z` are
`sideSpace K h e 1, 0, 2`). For a point `σ` of `L₁₃` other than `e₁`, `e₃`, the line face
`B = join K (e 1) σ` joins `e₂` to `σ`.

For points `σ_s`, `σ_t` of `L₁₃` with chart vectors `s, t ≠ 0`, the closed chain of
perspectivities `L₂₃ → B_t → B_s → L₂₃` from `e₁`, `e₃`, `e₁` is induced on rays by
`chainLift`, the composite of the three projections (each projection realizes its perspectivity
by `ProjectiveFaces.AllCentres.allCentrePerspectivity`). `chainLift_spec` computes it: it fixes
`(1, e₂)`, scales `(1, e₃)` by `q_X(t)/q_X(s)`, and acts on `Y` by `A = μ_s⁻¹ μ_t`.
-/

@[expose] public section

namespace ProjectiveFaces.Angles

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle
open ProjectiveFaces.Charts
open ProjectiveFaces.AllCentres
open ProjectiveFaces.PlaneTopology (persp persp_spec)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- The lift of the chain `L₂₃ → B_t → B_s → L₂₃` (from `e₁`, `e₃`, `e₁`), where
`B_x = join K (e 1) σ_x`: the composite of the projection from `e 0` onto the span of `B_t`,
the projection from `e 2` onto the span of `B_s`, and the projection from `e 0` onto the span of
`L₂₃` (the deletion map `P₁`). -/
noncomputable def chainLift (K : Set V) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ)) (e : Fin 3 → V)
    (σs σt : V) : ℝ × V →ₗ[ℝ] ℝ × V :=
  deletion K h e 0 ∘ₗ projection K h (e 2) (join K (e 1) σs) ∘ₗ
    projection K h (e 0) (join K (e 1) σt)

/-- The chain of perspectivities `L₂₃ → B_t → B_s → L₂₃` on points: from `e 0` onto
`B_t = join K (e 1) σt`, from `e 2` onto `B_s = join K (e 1) σs`, from `e 0` back onto
`L₂₃ = side K e 0`. -/
noncomputable def chainPersp (K : Set V) (e : Fin 3 → V) (σs σt τ : V) : V :=
  persp K (e 0) (side K e 0) (persp K (e 2) (join K (e 1) σs) (persp K (e 0) (join K (e 1) σt) τ))

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {e : Fin 3 → V}
  (hT : IsTriangle K e)
include hK hcv hP hh hT

omit hh in
/-- The line face `B = join K (e 1) σ` through `e₂` and a point `σ ≠ e₁, e₃` of `L₁₃` is a line
face containing `e 1` and `σ` and missing `e 0` and `e 2`. -/
theorem lineB_spec {σ : V} (hσ : σ ∈ side K e 1 ∩ K.extremePoints ℝ) (h0 : σ ≠ e 0)
    (h2 : σ ≠ e 2) :
    IsLineFace K (join K (e 1) σ : Set V) ∧ e 1 ∈ (join K (e 1) σ : Set V) ∧
      σ ∈ (join K (e 1) σ : Set V) ∧ e 0 ∉ (join K (e 1) σ : Set V) ∧
      e 2 ∉ (join K (e 1) σ : Set V) := by
  have hne : e 1 ≠ σ := fun h' => vertex_not_mem_side hK hcv hP hT 1 (h' ▸ hσ.1)
  obtain ⟨hB, h1B, hσB⟩ := join_spec hK hP.lineAxioms (hT.1 1) hσ.2 hne
  refine ⟨hB, h1B, hσB, fun h0B => h0 ?_, fun h2B => h2 ?_⟩
  · have hs : (join K (e 1) σ : Set V) = side K e 2 :=
      eq_side_of_mem hK hcv hP hT hB (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (by decide) h0B h1B
    exact eq_vertex_of_mem_sides hK hcv hP hT (j := 1) (k := 2) (m := 0) (by decide) (by decide)
      (by decide) hσ.2 hσ.1 (hs ▸ hσB)
  · have hs : (join K (e 1) σ : Set V) = side K e 0 :=
      eq_side_of_mem hK hcv hP hT hB (i := 1) (j := 2) (k := 0) (by decide) (by decide)
        (by decide) h1B h2B
    exact eq_vertex_of_mem_sides hK hcv hP hT (j := 0) (k := 1) (m := 2) (by decide) (by decide)
      (by decide) hσ.2 (hs ▸ hσB) hσ.1

/-- A point `σ` of `L₁₃` with chart vector `x ≠ 0` is not `e₃`. -/
theorem ne_e2_of_chart {σ : V} {x : sideSpace K h e 1} (hx : x ≠ 0) {q c : ℝ}
    (hc : c • liftPt σ = q • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V)) : σ ≠ e 2 := by
  intro hσ
  subst hσ
  have hcv' : cvec e 0 0 c 0 0 0 = cvec e q 0 1 0 (x : ℝ × V) 0 := by
    simp only [cvec, zero_smul, one_smul, add_zero, zero_add]
    exact hc
  have := (cvec_inj hK hcv hP hh hT (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _) x.2
    (zero_mem _) hcv').2.2.2.2.1
  exact hx ((Submodule.coe_eq_zero).1 this.symm)

/-- The projection from a vertex `e k` onto the span of a line face `B` missing it sends `z` to
`b` whenever `b ∈ E_B` and `z - b ∈ W_{e k}`. -/
theorem proj_eq_of (k : Fin 3) {B : Set V} (hB : IsLineFace K B) (hkB : e k ∉ B) {z b : ℝ × V}
    (hb : b ∈ spanLift B) (hzb : z - b ∈ centreSpace K h (e k)) :
    projection K h (e k) B z = b := by
  obtain ⟨-, hfix, hkill, -⟩ := allCentreProjection_spec hK hcv hP hh (hT.1 k) hB hkB
  have : z = b + (z - b) := by abel
  rw [this, map_add, hfix b hb, hkill _ hzb, add_zero]

/-- `a (1, e k) + u + v ∈ W_{e k}` for `u`, `v` in the side spaces of the two sides through
`e k`. -/
theorem mem_centre (k : Fin 3) (a : ℝ) {u v : ℝ × V} (hu : u ∈ sideSpace K h e (k + 1))
    (hv : v ∈ sideSpace K h e (k + 2)) : a • liftPt (e k) + u + v ∈ centreSpace K h (e k) := by
  rw [centreSpace_eq hK hcv hP hh hT k]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right hu)
  · exact Submodule.mem_sup_right hv

/-- For a point `σ` of `L₁₃` with chart vector `x`, the span of `B = join K (e 1) σ` contains
`(1, e₂)` and every `q_X(x) (1, e₁) + (1, e₃) + x + y + μ(x, y)` (the representative `φ(x, y)`
of Proposition 4.2 minus its `e₂`-term): the points `φ(x, y)` lie on `B`. -/
theorem chart_mem_lineB (qX : sideSpace K h e 1 → ℝ) (qY : sideSpace K h e 0 → ℝ)
    (μ : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 2)
    (hex : ∀ x y, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 2 ∧ ∃ t : ℝ, 0 < t ∧
      t • liftPt p = qX x • liftPt (e 0) + qY y • liftPt (e 1) + liftPt (e 2) +
        (x : ℝ × V) + (y : ℝ × V) + (μ x y : ℝ × V))
    {x : sideSpace K h e 1} {σ : V} (hσ : σ ∈ side K e 1 ∩ K.extremePoints ℝ) {c : ℝ}
    (hc0 : 0 < c) (hc : c • liftPt σ = qX x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V)) :
    liftPt (e 1) ∈ spanLift (join K (e 1) σ : Set V) ∧
    ∀ y : sideSpace K h e 0, qX x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V) + (y : ℝ × V) +
      (μ x y : ℝ × V) ∈ spanLift (join K (e 1) σ : Set V) := by
  obtain ⟨-, -, -, -, -, -, hray⟩ := allCentreProjection_spec hK hcv hP hh (hT.1 1)
    (side_isLineFace hK hcv hP hT 1) (vertex_not_mem_side hK hcv hP hT 1)
  have hd : projection K h (e 1) (side K e 1) = deletion K h e 1 := rfl
  rw [hd] at hray
  have h1 : liftPt (e 1) ∈ spanLift (join K (e 1) σ : Set V) := by
    apply liftCone_subset_spanLift
    refine (hray σ hσ _ (liftPt_mem_liftCone (hT.1 1).1)).1 ⟨0, le_rfl, ?_⟩
    rw [deletion_vertex hK hcv hP hh hT]
    simp
  refine ⟨h1, fun y => ?_⟩
  obtain ⟨p, hp, -, t, ht, hpt⟩ := hex x y
  have hφ : t • liftPt p =
      cvec e (qX x) (qY y) 1 (y : ℝ × V) (x : ℝ × V) (μ x y : ℝ × V) := by
    rw [hpt]
    simp only [cvec, one_smul]
    abel
  have hdel : deletion K h e 1 (liftPt p) = (c / t) • liftPt σ := by
    have h2 := congrArg (deletion K h e 1) hφ
    rw [map_smul, deletion_cvec_one hK hcv hP hh hT y.2 x.2 (μ x y).2] at h2
    have h3 : cvec e (qX x) 0 1 0 (x : ℝ × V) 0 = c • liftPt σ := by
      rw [hc]
      simp only [cvec, zero_smul, one_smul, add_zero]
    rw [h3] at h2
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hpC : liftPt p ∈ spanLift (join K (e 1) σ : Set V) := by
    apply liftCone_subset_spanLift
    exact (hray σ hσ _ (liftPt_mem_liftCone hp.1)).1 ⟨c / t, (div_pos hc0 ht).le, hdel⟩
  have : qX x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V) + (y : ℝ × V) + (μ x y : ℝ × V) =
      t • liftPt p - qY y • liftPt (e 1) := by
    rw [hpt]
    abel
  rw [this]
  exact sub_mem (Submodule.smul_mem _ _ hpC) (Submodule.smul_mem _ _ h1)

/-- **The lift of the chain** (first part of the corollary after Proposition 4.3). Let `σ_s`,
`σ_t` be the points of `L₁₃` with nonzero chart vectors `s`, `t` (representatives
`q_X(x) (1, e₁) + (1, e₃) + x`), and `A : Y → Y` with `μ_s ∘ A = μ_t`. The lift `chainLift` of
the chain `L₂₃ → B_t → B_s → L₂₃` fixes `(1, e₂)`, sends `(1, e₃)` to `(q_X(t)/q_X(s)) (1, e₃)`
and acts on `Y` by `A`. -/
theorem chainLift_spec (qX : sideSpace K h e 1 → ℝ) (qY : sideSpace K h e 0 → ℝ)
    (μ : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 2)
    (hex : ∀ x y, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 2 ∧ ∃ t : ℝ, 0 < t ∧
      t • liftPt p = qX x • liftPt (e 0) + qY y • liftPt (e 1) + liftPt (e 2) +
        (x : ℝ × V) + (y : ℝ × V) + (μ x y : ℝ × V))
    {s t : sideSpace K h e 1} (hs : s ≠ 0) (ht : t ≠ 0) (hqs : qX s ≠ 0) (hqt : qX t ≠ 0)
    {σs σt : V} (hσs : σs ∈ side K e 1 ∩ K.extremePoints ℝ) (hσs0 : σs ≠ e 0) {cs : ℝ}
    (hcs0 : 0 < cs) (hcs : cs • liftPt σs = qX s • liftPt (e 0) + liftPt (e 2) + (s : ℝ × V))
    (hσt : σt ∈ side K e 1 ∩ K.extremePoints ℝ) (hσt0 : σt ≠ e 0) {ct : ℝ}
    (hct0 : 0 < ct) (hct : ct • liftPt σt = qX t • liftPt (e 0) + liftPt (e 2) + (t : ℝ × V))
    {A : sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 0} (hA : ∀ y, μ s (A y) = μ t y) :
    chainLift K h e σs σt (liftPt (e 1)) = liftPt (e 1) ∧
    chainLift K h e σs σt (liftPt (e 2)) = (qX t / qX s) • liftPt (e 2) ∧
    ∀ y : sideSpace K h e 0, chainLift K h e σs σt y = A y := by
  obtain ⟨hBs, -, -, h0Bs, h2Bs⟩ :=
    lineB_spec hK hcv hP hT hσs hσs0 (ne_e2_of_chart hK hcv hP hh hT hs hcs)
  obtain ⟨hBt, -, -, h0Bt, h2Bt⟩ :=
    lineB_spec hK hcv hP hT hσt hσt0 (ne_e2_of_chart hK hcv hP hh hT ht hct)
  obtain ⟨h1s, hws⟩ := chart_mem_lineB hK hcv hP hh hT qX qY μ hex hσs hcs0 hcs
  obtain ⟨h1t, hwt⟩ := chart_mem_lineB hK hcv hP hh hT qX qY μ hex hσt hct0 hct
  set r := qX t / qX s with hr_def
  have hr : r * qX s = qX t := div_mul_cancel₀ _ hqs
  have hr0 : r ≠ 0 := div_ne_zero hqt hqs
  have key : ∀ y : sideSpace K h e 0,
      chainLift K h e σs σt (liftPt (e 2) + y) = r • liftPt (e 2) + (A y : ℝ × V) := by
    intro y
    have hP2 : projection K h (e 0) (join K (e 1) σt) (liftPt (e 2) + y) =
        qX t • liftPt (e 0) + liftPt (e 2) + (t : ℝ × V) + (y : ℝ × V) + (μ t y : ℝ × V) := by
      refine proj_eq_of hK hcv hP hh hT 0 hBt h0Bt (hwt y) ?_
      have : liftPt (e 2) + (y : ℝ × V) - (qX t • liftPt (e 0) + liftPt (e 2) + (t : ℝ × V) +
          (y : ℝ × V) + (μ t y : ℝ × V)) =
          -(qX t • liftPt (e 0) + (t : ℝ × V) + (μ t y : ℝ × V)) := by abel
      rw [this]
      exact neg_mem (mem_centre hK hcv hP hh hT 0 (qX t) t.2 (μ t y).2)
    set v : ℝ × V := qX t • liftPt (e 0) + r • liftPt (e 2) + r • (s : ℝ × V) + (A y : ℝ × V) +
      (μ t y : ℝ × V) with hv_def
    have hv : v = r • (qX s • liftPt (e 0) + liftPt (e 2) + (s : ℝ × V) +
        ((r⁻¹ • A y : sideSpace K h e 0) : ℝ × V) + (μ s (r⁻¹ • A y) : ℝ × V)) := by
      simp only [hv_def, map_smul, Submodule.coe_smul, hA, smul_add, smul_smul,
        mul_inv_cancel₀ hr0, one_smul, hr]
    have hP3 : projection K h (e 2) (join K (e 1) σs)
        (qX t • liftPt (e 0) + liftPt (e 2) + (t : ℝ × V) + (y : ℝ × V) + (μ t y : ℝ × V)) = v := by
      refine proj_eq_of hK hcv hP hh hT 2 hBs h2Bs ?_ ?_
      · rw [hv]
        exact Submodule.smul_mem _ _ (hws _)
      · have : qX t • liftPt (e 0) + liftPt (e 2) + (t : ℝ × V) + (y : ℝ × V) + (μ t y : ℝ × V) -
            v = (1 - r) • liftPt (e 2) + ((y : ℝ × V) - (A y : ℝ × V)) +
              ((t : ℝ × V) - r • (s : ℝ × V)) := by
          rw [hv_def, sub_smul, one_smul]
          abel
        rw [this]
        exact mem_centre hK hcv hP hh hT 2 (1 - r) (sub_mem y.2 (A y).2)
          (sub_mem t.2 (Submodule.smul_mem _ r s.2))
    have hP1 : deletion K h e 0 v = r • liftPt (e 2) + (A y : ℝ × V) := by
      have hvc : v = cvec e (qX t) 0 r (A y : ℝ × V) (r • (s : ℝ × V)) (μ t y : ℝ × V) := by
        simp only [hv_def, cvec, zero_smul, add_zero]
        abel
      rw [hvc, deletion_cvec_zero hK hcv hP hh hT (A y).2 (Submodule.smul_mem _ r s.2) (μ t y).2]
      simp only [cvec, zero_smul, zero_add, add_zero]
    simp only [chainLift, LinearMap.comp_apply]
    rw [hP2, hP3, hP1]
  have h2 : chainLift K h e σs σt (liftPt (e 2)) = r • liftPt (e 2) := by
    have := key 0
    simpa using this
  refine ⟨?_, h2, fun y => ?_⟩
  · simp only [chainLift, LinearMap.comp_apply]
    rw [proj_eq_of hK hcv hP hh hT 0 hBt h0Bt h1t (by simp),
      proj_eq_of hK hcv hP hh hT 2 hBs h2Bs h1s (by simp), deletion_vertex hK hcv hP hh hT]
    simp
  · have := key y
    rw [map_add, h2] at this
    exact add_left_cancel this

/-- **The chain lifts** (the corollary after Proposition 4.3, "lifts to a map"). For `τ` an
extreme point of `L₂₃`, `chainLift` sends `(1, τ)` to a positive multiple of `(1, τ')`, where `τ'`
is the image of `τ` under the chain of perspectivities `L₂₃ → B_t → B_s → L₂₃` (from `e₁`, `e₃`,
`e₁`), and `τ'` is again an extreme point of `L₂₃`. -/
theorem chainLift_persp {σs σt : V} (hσs : σs ∈ side K e 1 ∩ K.extremePoints ℝ)
    (hσs0 : σs ≠ e 0) (hσs2 : σs ≠ e 2) (hσt : σt ∈ side K e 1 ∩ K.extremePoints ℝ)
    (hσt0 : σt ≠ e 0) (hσt2 : σt ≠ e 2) {τ : V} (hτ : τ ∈ side K e 0 ∩ K.extremePoints ℝ) :
    ∃ c : ℝ, 0 < c ∧ chainLift K h e σs σt (liftPt τ) = c • liftPt (chainPersp K e σs σt τ) ∧
      chainPersp K e σs σt τ ∈ side K e 0 ∩ K.extremePoints ℝ := by
  obtain ⟨hBs, -, -, h0Bs, h2Bs⟩ := lineB_spec hK hcv hP hT hσs hσs0 hσs2
  obtain ⟨hBt, -, -, h0Bt, h2Bt⟩ := lineB_spec hK hcv hP hT hσt hσt0 hσt2
  have hL := side_isLineFace hK hcv hP hT 0
  have he0 : e 0 ∉ side K e 0 := vertex_not_mem_side hK hcv hP hT 0
  have hτ0 : τ ≠ e 0 := fun h' => he0 (h' ▸ hτ.1)
  obtain ⟨-, -, hp1, -⟩ := allCentrePerspectivity hK hcv hP hh (hT.1 0) hL hBt he0 h0Bt
  obtain ⟨c1, hc1, e1eq⟩ := hp1 τ hτ
  have hτ1 := (persp_spec hK hP (hT.1 0) hBt h0Bt hτ.2 hτ0).1
  have hτ12 : persp K (e 0) (join K (e 1) σt) τ ≠ e 2 := fun h' => h2Bt (h' ▸ hτ1.1)
  obtain ⟨-, -, hp2, -⟩ := allCentrePerspectivity hK hcv hP hh (hT.1 2) hBt hBs h2Bt h2Bs
  obtain ⟨c2, hc2, e2eq⟩ := hp2 _ hτ1
  have hτ2 := (persp_spec hK hP (hT.1 2) hBs h2Bs hτ1.2 hτ12).1
  have hτ20 : persp K (e 2) (join K (e 1) σs) (persp K (e 0) (join K (e 1) σt) τ) ≠ e 0 :=
    fun h' => h0Bs (h' ▸ hτ2.1)
  obtain ⟨-, -, hp3, -⟩ := allCentrePerspectivity hK hcv hP hh (hT.1 0) hBs hL h0Bs he0
  obtain ⟨c3, hc3, e3eq⟩ := hp3 _ hτ2
  have hτ3 := (persp_spec hK hP (hT.1 0) hL he0 hτ2.2 hτ20).1
  refine ⟨c1 * c2 * c3, by positivity, ?_, hτ3⟩
  have hd : deletion K h e 0 = projection K h (e 0) (side K e 0) := rfl
  simp only [chainLift, LinearMap.comp_apply, e1eq, map_smul, e2eq, hd, e3eq, smul_smul,
    chainPersp]

end Plane

end ProjectiveFaces.Angles
