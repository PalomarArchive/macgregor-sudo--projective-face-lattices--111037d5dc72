module

public import ProjectiveFaces.Triangle
public import ProjectiveFaces.Cap.Main

/-!
# Tools for the side charts: reordered triangles and six-term coordinates

Setting of Section 4 of the paper: `K` compact convex with faces forming a projective plane, `h`
an exposing family and `e` a triangle. This file collects

* the behaviour of sides, vertex coordinates, side spaces and deletion maps under reordering the
  vertices of a triangle (`side_perm`, `vcoord_perm`, `sideSpace_perm`, `deletion_perm`);
* the six-term vectors `cvec e c₀ c₁ c₂ s₀ s₁ s₂ = Σ cₖ (1, e k) + s₀ + s₁ + s₂` of Lemma 4.1, with
  their coordinates, their images under the deletion maps and the uniqueness of the coefficients;
* small incidence facts about the three sides.
-/

@[expose] public section

namespace ProjectiveFaces.Charts

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- The six-term vector `c₀ (1, e 0) + c₁ (1, e 1) + c₂ (1, e 2) + s₀ + s₁ + s₂`. -/
def cvec (e : Fin 3 → V) (c₀ c₁ c₂ : ℝ) (s₀ s₁ s₂ : ℝ × V) : ℝ × V :=
  c₀ • liftPt (e 0) + c₁ • liftPt (e 1) + c₂ • liftPt (e 2) + s₀ + s₁ + s₂

omit [FiniteDimensional ℝ V] in
theorem cvec_eq_sum (e : Fin 3 → V) (c₀ c₁ c₂ : ℝ) (s₀ s₁ s₂ : ℝ × V) :
    cvec e c₀ c₁ c₂ s₀ s₁ s₂ =
      ∑ j, ![c₀, c₁, c₂] j • liftPt (e j) + ∑ j, ![s₀, s₁, s₂] j := by
  simp only [cvec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  abel

omit [FiniteDimensional ℝ V] in
/-- A reordering of a triangle is a triangle. -/
theorem isTriangle_comp_perm {e : Fin 3 → V} (hT : IsTriangle K e) (σ : Equiv.Perm (Fin 3)) :
    IsTriangle K (e ∘ σ) :=
  ⟨fun k => hT.1 (σ k), fun ⟨L, hL, hall⟩ => hT.2 ⟨L, hL, fun k => by
    simpa using hall (σ.symm k)⟩⟩

omit [FiniteDimensional ℝ V] in
theorem cvec_hs {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} {e : Fin 3 → V} {s₀ s₁ s₂ : ℝ × V}
    (h₀ : s₀ ∈ sideSpace K h e 0) (h₁ : s₁ ∈ sideSpace K h e 1) (h₂ : s₂ ∈ sideSpace K h e 2) :
    ∀ j, ![s₀, s₁, s₂] j ∈ sideSpace K h e j := by
  intro j
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
include hK hcv hP

/-- A line face through two distinct vertices of a triangle is the side through them. -/
theorem eq_side_of_mem {e : Fin 3 → V} (hT : IsTriangle K e) {L : Set V} (hL : IsLineFace K L)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : e i ∈ L) (hj : e j ∈ L) :
    L = side K e k := by
  have hinj := hT.injective hK hcv hP
  obtain ⟨L₀, -, huniq⟩ := hP.2.1 (e i) (hT.1 i) (e j) (hT.1 j) (hinj.ne hij)
  exact (huniq L ⟨hL, hi, hj⟩).trans (huniq _ ⟨side_isLineFace hK hcv hP hT k,
    mem_side_of_ne hK hcv hP hT hik, mem_side_of_ne hK hcv hP hT hjk⟩).symm

/-- An extreme point on two sides is their common vertex. -/
theorem eq_vertex_of_mem_sides {e : Fin 3 → V} (hT : IsTriangle K e) {j k m : Fin 3}
    (hjk : j ≠ k) (hmj : m ≠ j) (hmk : m ≠ k) {p : V} (hp : p ∈ K.extremePoints ℝ)
    (hpj : p ∈ side K e j) (hpk : p ∈ side K e k) : p = e m := by
  obtain ⟨q, -, huniq⟩ := hP.2.2.1 _ _ (side_isLineFace hK hcv hP hT j)
    (side_isLineFace hK hcv hP hT k) (side_ne hK hcv hP hT hjk)
  exact (huniq p ⟨hp, hpj, hpk⟩).trans (huniq _ ⟨hT.1 m, mem_side_of_ne hK hcv hP hT hmj,
    mem_side_of_ne hK hcv hP hT hmk⟩).symm

/-- Reordering the vertices of a triangle permutes its sides. -/
theorem side_perm {e : Fin 3 → V} (hT : IsTriangle K e) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    side K (e ∘ σ) k = side K e (σ k) := by
  have hT' := isTriangle_comp_perm hT σ
  have hinj := hT.injective hK hcv hP
  have hmem : ∀ i, i ≠ σ k → e i ∈ side K (e ∘ σ) k := by
    intro i hi
    have hne : σ.symm i ≠ k := fun h => hi (by rw [← h]; simp)
    simpa using mem_side_of_ne hK hcv hP hT' hne
  obtain ⟨L₀, -, huniq⟩ := hP.2.1 (e (σ k + 1)) (hT.1 _) (e (σ k + 2)) (hT.1 _)
    (hinj.ne (fin3_succ_ne_succ_succ _))
  exact (huniq _ ⟨side_isLineFace hK hcv hP hT' k, hmem _ (fin3_succ_ne _),
    hmem _ (fin3_succ_succ_ne _)⟩).trans (huniq _ ⟨side_isLineFace hK hcv hP hT _,
      mem_side_of_ne hK hcv hP hT (fin3_succ_ne _),
      mem_side_of_ne hK hcv hP hT (fin3_succ_succ_ne _)⟩).symm

theorem vcoord_perm {e : Fin 3 → V} (hT : IsTriangle K e) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ))
    (σ : Equiv.Perm (Fin 3)) (k : Fin 3) : vcoord K h (e ∘ σ) k = vcoord K h e (σ k) := by
  unfold vcoord
  rw [side_perm hK hcv hP hT]
  rfl

theorem sideSpace_perm {e : Fin 3 → V} (hT : IsTriangle K e) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ))
    (σ : Equiv.Perm (Fin 3)) (k : Fin 3) : sideSpace K h (e ∘ σ) k = sideSpace K h e (σ k) := by
  ext s
  rw [mem_sideSpace_iff, mem_sideSpace_iff, side_perm hK hcv hP hT]
  simp only [vcoord_perm hK hcv hP hT]
  refine and_congr Iff.rfl ⟨fun H j hj => ?_, fun H j hj => H _ (σ.injective.ne hj)⟩
  have := H (σ.symm j) (fun e' => hj (by rw [← e']; simp))
  simpa using this

theorem deletion_perm {e : Fin 3 → V} (hT : IsTriangle K e) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ))
    (σ : Equiv.Perm (Fin 3)) (k : Fin 3) : deletion K h (e ∘ σ) k = deletion K h e (σ k) := by
  unfold deletion
  rw [side_perm hK hcv hP hT]
  rfl

variable {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {e : Fin 3 → V}
  (hT : IsTriangle K e)
include hh hT

/-- On an extreme point off the side opposite `e k`, the vertex coordinate `a_k` is positive. -/
theorem vcoord_pos (k : Fin 3) {p : V} (hp : p ∈ K.extremePoints ℝ) (hpk : p ∉ side K e k) :
    0 < vcoord K h e k (liftPt p) := by
  have hC : liftPt p ∈ liftCone K := liftPt_mem_liftCone hp.1
  refine (vcoord_nonneg hK hcv hP hh hT k hC).lt_of_ne fun h0 => hpk ?_
  have := (vcoord_eq_zero_iff hK hcv hP hh hT k (liftPt p)).1 ⟨hC, h0.symm⟩
  have hs := slice (lf_convex (side_isLineFace hK hcv hP hT k))
  rw [← hs]
  exact this

section Cvec

variable {c₀ c₁ c₂ : ℝ} {s₀ s₁ s₂ : ℝ × V} (h₀ : s₀ ∈ sideSpace K h e 0)
  (h₁ : s₁ ∈ sideSpace K h e 1) (h₂ : s₂ ∈ sideSpace K h e 2)
include h₀ h₁ h₂

theorem vcoord_cvec (k : Fin 3) :
    vcoord K h e k (cvec e c₀ c₁ c₂ s₀ s₁ s₂) = ![c₀, c₁, c₂] k := by
  rw [cvec_eq_sum, vcoord_decomp hK hcv hP hh hT _ _ (cvec_hs h₀ h₁ h₂)]

theorem sideCoord_cvec (k : Fin 3) :
    sideCoord K h e k (cvec e c₀ c₁ c₂ s₀ s₁ s₂) = ![s₀, s₁, s₂] k := by
  rw [cvec_eq_sum, sideCoord_decomp hK hcv hP hh hT _ _ (cvec_hs h₀ h₁ h₂)]

theorem deletion_cvec_zero :
    deletion K h e 0 (cvec e c₀ c₁ c₂ s₀ s₁ s₂) = cvec e 0 c₁ c₂ s₀ 0 0 := by
  rw [cvec_eq_sum, deletion_decomp hK hcv hP hh hT _ _ (cvec_hs h₀ h₁ h₂)]
  simp [cvec]

theorem deletion_cvec_one :
    deletion K h e 1 (cvec e c₀ c₁ c₂ s₀ s₁ s₂) = cvec e c₀ 0 c₂ 0 s₁ 0 := by
  rw [cvec_eq_sum, deletion_decomp hK hcv hP hh hT _ _ (cvec_hs h₀ h₁ h₂)]
  simp [cvec]
  abel

omit hh in
theorem cvec_mem : cvec e c₀ c₁ c₂ s₀ s₁ s₂ ∈ spanLift K := by
  rw [cvec_eq_sum]
  exact mem_spanLift_of_decomp hK hcv hP hT _ _ (cvec_hs h₀ h₁ h₂)

/-- The coefficients of a six-term vector are unique. -/
theorem cvec_inj {d₀ d₁ d₂ : ℝ} {t₀ t₁ t₂ : ℝ × V} (g₀ : t₀ ∈ sideSpace K h e 0)
    (g₁ : t₁ ∈ sideSpace K h e 1) (g₂ : t₂ ∈ sideSpace K h e 2)
    (heq : cvec e c₀ c₁ c₂ s₀ s₁ s₂ = cvec e d₀ d₁ d₂ t₀ t₁ t₂) :
    c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂ ∧ s₀ = t₀ ∧ s₁ = t₁ ∧ s₂ = t₂ := by
  have v := fun k => (vcoord_cvec hK hcv hP hh hT h₀ h₁ h₂ k).symm.trans
    ((congrArg (vcoord K h e k) heq).trans (vcoord_cvec hK hcv hP hh hT g₀ g₁ g₂ k))
  have w := fun k => (sideCoord_cvec hK hcv hP hh hT h₀ h₁ h₂ k).symm.trans
    ((congrArg (sideCoord K h e k) heq).trans (sideCoord_cvec hK hcv hP hh hT g₀ g₁ g₂ k))
  exact ⟨by simpa using v 0, by simpa using v 1, by simpa using v 2, by simpa using w 0,
    by simpa using w 1, by simpa using w 2⟩

end Cvec

/-- Every vector of `E_K` is the six-term vector of its coordinates. -/
theorem eq_cvec {z : ℝ × V} (hz : z ∈ spanLift K) :
    z = cvec e (vcoord K h e 0 z) (vcoord K h e 1 z) (vcoord K h e 2 z)
      (sideCoord K h e 0 z) (sideCoord K h e 1 z) (sideCoord K h e 2 z) := by
  obtain ⟨-, -, -, -, -, hdec, -⟩ := triangleCoordinates hK hcv hP hh hT
  conv_lhs => rw [(hdec z hz).2]
  simp only [cvec, Fin.sum_univ_three]
  abel

theorem sideCoord_mem' (k : Fin 3) {z : ℝ × V} (hz : z ∈ spanLift K) :
    sideCoord K h e k z ∈ sideSpace K h e k :=
  sideCoord_mem hK hcv hP hh hT k hz

end Plane

end ProjectiveFaces.Charts
