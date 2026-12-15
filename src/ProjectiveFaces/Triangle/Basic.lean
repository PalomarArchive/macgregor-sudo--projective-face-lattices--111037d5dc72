module

public import ProjectiveFaces.AllCentres.Main

/-!
# A triangle of extreme points: sides, vertex coordinates and side spaces

Setting of Section 4 of the paper. `K` is a compact convex set in a finite-dimensional real normed
space whose faces form a projective plane, lifted to height one in `ℝ × V`, and `h` is a choice
of exposing functional for every line face (`ProjectiveFaces.Projection.IsExposingFamily`).

A *triangle* is a triple `e : Fin 3 → V` of extreme points not on one line face
(`IsTriangle`). The vertices `e 0, e 1, e 2` are the paper's `e₁, e₂, e₃`.

* `side K e k` is the line face through the two vertices other than `e k`, namely
  `e (k + 1)` and `e (k + 2)` (indices mod 3). So `side K e 2 = L₁₂`, `side K e 0 = L₂₃`,
  `side K e 1 = L₁₃`.
* `vcoord K h e k` is the paper's `a_k`: the exposing functional of the opposite side, normalized
  by `a_k (1, e k) = 1`.
* `sideSpace K h e k` is the subspace of the lifted span of `side K e k` where both vertex
  coordinates of that side vanish. The paper's `X, Y, Z` are `sideSpace K h e 1`,
  `sideSpace K h e 0` and `sideSpace K h e 2`.
* `deletion K h e k` is the projection `P_k` from `e k` onto the lifted span of the opposite side
  along `W_{e k}` (Remark 3.3, available at every extreme point by Proposition 3.5).
* `sideCoord K h e k` is the side coordinate of `side K e k`: `P_k` minus its two vertex terms.
-/

@[expose] public section

namespace ProjectiveFaces.Triangle

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Projection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- Three extreme points of `K` not on one line face. -/
def IsTriangle (K : Set V) (e : Fin 3 → V) : Prop :=
  (∀ k, e k ∈ K.extremePoints ℝ) ∧ ¬ ∃ L, IsLineFace K L ∧ ∀ k, e k ∈ L

/-- The side opposite the vertex `e k`: the line face through `e (k + 1)` and `e (k + 2)`. -/
noncomputable def side (K : Set V) (e : Fin 3 → V) (k : Fin 3) : Set V :=
  (join K (e (k + 1)) (e (k + 2)) : Set V)

/-- The vertex coordinate `a_k`: the exposing functional of the side opposite `e k`, normalized to
take the value `1` at `(1, e k)`. -/
noncomputable def vcoord (K : Set V) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ)) (e : Fin 3 → V) (k : Fin 3) :
    ℝ × V →ₗ[ℝ] ℝ :=
  (h (side K e k) (liftPt (e k)))⁻¹ • h (side K e k)

/-- The side space of the side opposite `e k`: the vectors of its lifted span where both vertex
coordinates of that side vanish. -/
noncomputable def sideSpace (K : Set V) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ)) (e : Fin 3 → V)
    (k : Fin 3) : Submodule ℝ (ℝ × V) :=
  spanLift (side K e k) ⊓ LinearMap.ker (vcoord K h e (k + 1)) ⊓
    LinearMap.ker (vcoord K h e (k + 2))

/-- The deletion map `P_k`: the projection from `e k` onto the lifted span of the opposite side,
along `W_{e k}`. -/
noncomputable def deletion (K : Set V) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ)) (e : Fin 3 → V)
    (k : Fin 3) : ℝ × V →ₗ[ℝ] ℝ × V :=
  projection K h (e k) (side K e k)

/-- The side coordinate of the side opposite `e k`: `P_k z` minus its components along the two
vertices of that side. -/
noncomputable def sideCoord (K : Set V) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ)) (e : Fin 3 → V)
    (k : Fin 3) : ℝ × V →ₗ[ℝ] ℝ × V :=
  deletion K h e k - (vcoord K h e (k + 1)).smulRight (liftPt (e (k + 1))) -
    (vcoord K h e (k + 2)).smulRight (liftPt (e (k + 2)))

theorem sideCoord_apply (h : Set V → (ℝ × V →ₗ[ℝ] ℝ)) (e : Fin 3 → V) (k : Fin 3) (z : ℝ × V) :
    sideCoord K h e k z = deletion K h e k z - vcoord K h e (k + 1) z • liftPt (e (k + 1)) -
      vcoord K h e (k + 2) z • liftPt (e (k + 2)) := by
  simp [sideCoord]

theorem vcoord_apply {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} {e : Fin 3 → V} (k : Fin 3) (z : ℝ × V) :
    vcoord K h e k z = (h (side K e k) (liftPt (e k)))⁻¹ * h (side K e k) z := by
  simp [vcoord]

/-! ### Index arithmetic in `Fin 3` -/

theorem fin3_ne (i j : Fin 3) (h : i ≠ j) : i = j + 1 ∨ i = j + 2 := by
  revert i j; decide

theorem fin3_succ_ne (k : Fin 3) : k + 1 ≠ k := by revert k; decide
theorem fin3_succ_succ_ne (k : Fin 3) : k + 2 ≠ k := by revert k; decide
theorem fin3_succ_ne_succ_succ (k : Fin 3) : k + 1 ≠ k + 2 := by revert k; decide

/-- The third index: for distinct `i, j`, the index different from both. -/
theorem fin3_third (i j : Fin 3) (h : i ≠ j) : ∃ m, m ≠ i ∧ m ≠ j ∧ ∀ n, n = i ∨ n = j ∨ n = m := by
  revert i j; decide

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
include hK hcv hP

/-- The vertices of a triangle are distinct. -/
theorem IsTriangle.injective {e : Fin 3 → V} (hT : IsTriangle K e) : Function.Injective e := by
  have hA := hP.lineAxioms
  intro i j hij
  by_contra hne
  apply hT.2
  obtain ⟨m, hmi, hmj, hall⟩ := fin3_third i j hne
  by_cases hm : e m = e i
  · obtain ⟨L, hL, hiL⟩ := hA.exists_line_of_mem (hT.1 i)
    refine ⟨L, hL, fun n => ?_⟩
    rcases hall n with rfl | rfl | rfl
    · exact hiL
    · exact hij ▸ hiL
    · exact hm ▸ hiL
  · obtain ⟨hL, hiL, hmL⟩ := join_spec hK hA (hT.1 i) (hT.1 m) (Ne.symm hm)
    refine ⟨_, hL, fun n => ?_⟩
    rcases hall n with rfl | rfl | rfl
    · exact hiL
    · exact hij ▸ hiL
    · exact hmL

/-- The side opposite `e k` is a line face through `e (k + 1)` and `e (k + 2)` missing `e k`. -/
theorem side_spec {e : Fin 3 → V} (hT : IsTriangle K e) (k : Fin 3) :
    IsLineFace K (side K e k) ∧ e (k + 1) ∈ side K e k ∧ e (k + 2) ∈ side K e k ∧
      e k ∉ side K e k := by
  have hA := hP.lineAxioms
  have hinj := hT.injective hK hcv hP
  obtain ⟨hL, h1, h2⟩ := join_spec hK hA (hT.1 (k + 1)) (hT.1 (k + 2))
    (hinj.ne (fin3_succ_ne_succ_succ k))
  refine ⟨hL, h1, h2, fun hk => hT.2 ⟨_, hL, fun n => ?_⟩⟩
  by_cases hn : n = k
  · exact hn ▸ hk
  · rcases fin3_ne n k hn with rfl | rfl
    · exact h1
    · exact h2

theorem side_isLineFace {e : Fin 3 → V} (hT : IsTriangle K e) (k : Fin 3) :
    IsLineFace K (side K e k) := (side_spec hK hcv hP hT k).1

theorem vertex_not_mem_side {e : Fin 3 → V} (hT : IsTriangle K e) (k : Fin 3) :
    e k ∉ side K e k := (side_spec hK hcv hP hT k).2.2.2

/-- Every vertex other than `e k` lies on the side opposite `e k`. -/
theorem mem_side_of_ne {e : Fin 3 → V} (hT : IsTriangle K e) {i k : Fin 3} (hik : i ≠ k) :
    e i ∈ side K e k := by
  rcases fin3_ne i k hik with rfl | rfl
  · exact (side_spec hK hcv hP hT k).2.1
  · exact (side_spec hK hcv hP hT k).2.2.1

/-- Distinct vertices give distinct opposite sides. -/
theorem side_ne {e : Fin 3 → V} (hT : IsTriangle K e) {j k : Fin 3} (hjk : j ≠ k) :
    side K e j ≠ side K e k := fun h =>
  vertex_not_mem_side hK hcv hP hT j (h ▸ mem_side_of_ne hK hcv hP hT hjk)

variable {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h)
include hh

omit hP in
/-- An exposing functional of a line face is positive at a point of `K` off it. -/
theorem expose_pos {G : Set V} (hG : IsLineFace K G) {x : V} (hxK : x ∈ K) (hxG : x ∉ G) :
    0 < h G (liftPt x) := by
  rcases (hh G hG).1 _ (liftPt_mem_liftCone hxK) |>.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hmem := ((hh G hG).2 (liftPt x)).1 ⟨liftPt_mem_liftCone hxK, heq.symm⟩
    have : x ∈ liftPt ⁻¹' (liftCone G : Set (ℝ × V)) := hmem
    rw [slice (lf_convex hG)] at this
    exact hxG this

omit hP in
/-- An exposing functional of a line face vanishes on its lifted span. -/
theorem expose_span {G : Set V} (hG : IsLineFace K G) {z : ℝ × V} (hz : z ∈ spanLift G) :
    h G z = 0 := by
  have hle : spanLift G ≤ LinearMap.ker (h G) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have := ((hh G hG).2 (liftPt x)).2 (liftPt_mem_liftCone hx)
    exact this.2
  exact hle hz

theorem vcoord_self {e : Fin 3 → V} (hT : IsTriangle K e) (k : Fin 3) :
    vcoord K h e k (liftPt (e k)) = 1 := by
  rw [vcoord_apply]
  have hpos := expose_pos hK hcv hh (side_isLineFace hK hcv hP hT k)
    ((hT.1 k).1) (vertex_not_mem_side hK hcv hP hT k)
  exact inv_mul_cancel₀ hpos.ne'

/-- `a_k` vanishes on the lifted span of the side opposite `e k`. -/
theorem vcoord_spanSide {e : Fin 3 → V} (hT : IsTriangle K e) (k : Fin 3) {z : ℝ × V}
    (hz : z ∈ spanLift (side K e k)) : vcoord K h e k z = 0 := by
  rw [vcoord_apply, expose_span hK hcv hh (side_isLineFace hK hcv hP hT k) hz, mul_zero]

theorem vcoord_of_ne {e : Fin 3 → V} (hT : IsTriangle K e) {j k : Fin 3} (hjk : j ≠ k) :
    vcoord K h e k (liftPt (e j)) = 0 :=
  vcoord_spanSide hK hcv hP hh hT k
    (Submodule.subset_span (mem_image_of_mem _ (mem_side_of_ne hK hcv hP hT hjk)))

/-- The vertex coordinates are dual to the vertices: `a_k (1, e j) = δ_{jk}`. -/
theorem vcoord_vertex {e : Fin 3 → V} (hT : IsTriangle K e) (k j : Fin 3) :
    vcoord K h e k (liftPt (e j)) = if j = k then 1 else 0 := by
  split_ifs with hjk
  · exact hjk ▸ vcoord_self hK hcv hP hh hT k
  · exact vcoord_of_ne hK hcv hP hh hT hjk

theorem vcoord_nonneg {e : Fin 3 → V} (hT : IsTriangle K e) (k : Fin 3) {z : ℝ × V}
    (hz : z ∈ liftCone K) : 0 ≤ vcoord K h e k z := by
  rw [vcoord_apply]
  have hpos := expose_pos hK hcv hh (side_isLineFace hK hcv hP hT k)
    ((hT.1 k).1) (vertex_not_mem_side hK hcv hP hT k)
  exact mul_nonneg (inv_nonneg.2 hpos.le) ((hh _ (side_isLineFace hK hcv hP hT k)).1 z hz)

/-- On the cone, `a_k` vanishes exactly on the cone over the opposite side. -/
theorem vcoord_eq_zero_iff {e : Fin 3 → V} (hT : IsTriangle K e) (k : Fin 3) (z : ℝ × V) :
    z ∈ liftCone K ∧ vcoord K h e k z = 0 ↔ z ∈ liftCone (side K e k) := by
  have hpos := expose_pos hK hcv hh (side_isLineFace hK hcv hP hT k)
    ((hT.1 k).1) (vertex_not_mem_side hK hcv hP hT k)
  rw [← (hh _ (side_isLineFace hK hcv hP hT k)).2 z, vcoord_apply,
    mul_eq_zero, or_iff_right (inv_ne_zero hpos.ne')]

/-- All three vertex coordinates vanish on every side space. -/
theorem vcoord_sideSpace {e : Fin 3 → V} (hT : IsTriangle K e) (k j : Fin 3) {s : ℝ × V}
    (hs : s ∈ sideSpace K h e j) : vcoord K h e k s = 0 := by
  obtain ⟨⟨hs0, hs1⟩, hs2⟩ := hs
  by_cases hkj : k = j
  · exact hkj ▸ vcoord_spanSide hK hcv hP hh hT j hs0
  · rcases fin3_ne k j hkj with rfl | rfl
    · exact hs1
    · exact hs2

end Plane

end ProjectiveFaces.Triangle
