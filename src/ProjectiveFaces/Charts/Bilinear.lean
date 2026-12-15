module

public import ProjectiveFaces.Charts.Reading

/-!
# The bilinear chart (Proposition 4.2(ii))

Given the side charts `q_X` on `L₁₃` and `q_Y` on `L₂₃` (Proposition 4.2(i)), every extreme point
off `L₁₂` has a unique representative

  `φ(x, y) = q_X(x) (1, e 0) + q_Y(y) (1, e 1) + (1, e 2) + x + y + μ(x, y)`

with `(x, y) ∈ X × Y`, every pair occurs, and `μ : X × Y → Z` is bilinear (`bilinear_core`). As in
the paper, the point for `(x, y)` is the meet of the line faces `e₂σ_x` and `e₁τ_y`, its readings
through the deletion maps are `s_x` and `t_y`, and linearity in `y` (resp. `x`) comes from the
injectivity of `P₁` on the lifted span of `e₂σ_x` (resp. of `P₂` on that of `e₁τ_y`).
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

omit [FiniteDimensional ℝ V] in
theorem phi_eq (e : Fin 3 → V) (a b : ℝ) (x y z : ℝ × V) :
    a • liftPt (e 0) + b • liftPt (e 1) + liftPt (e 2) + x + y + z = cvec e a b 1 y x z := by
  simp only [cvec, one_smul]
  abel

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {e : Fin 3 → V}
  (hT : IsTriangle K e)
include hK hcv hP hh hT

omit [FiniteDimensional ℝ V] hK hcv hh hT in
/-- Two distinct line faces sharing two points: the points agree. -/
theorem eq_of_mem_two_lines {L L' : Set V} (hL : IsLineFace K L) (hL' : IsLineFace K L')
    (hne : L ≠ L') {a b : V} (haL : a ∈ L) (haL' : a ∈ L') (hbL : b ∈ L) (hbL' : b ∈ L') :
    a = b := by
  have hm := (meet_spec hP.lineAxioms hL hL' hne).1
  have ha : a ∈ L ∩ L' := ⟨haL, haL'⟩
  have hb : b ∈ L ∩ L' := ⟨hbL, hbL'⟩
  rw [hm] at ha hb
  exact ha.trans hb.symm

/-- A vector of `E_K` with known readings through `P₂` and `P₁` and `a₃ = 1`. -/
theorem decomp_of_readings {r : ℝ × V} (hr : r ∈ spanLift K) {c c' : ℝ} {x y : ℝ × V}
    (hx : x ∈ sideSpace K h e 1) (hy : y ∈ sideSpace K h e 0)
    (h1 : deletion K h e 1 r = c • liftPt (e 0) + liftPt (e 2) + x)
    (h0 : deletion K h e 0 r = c' • liftPt (e 1) + liftPt (e 2) + y) :
    r = cvec e c c' 1 y x (sideCoord K h e 2 r) := by
  have m0 := sideCoord_mem' hK hcv hP hh hT 0 hr
  have m1 := sideCoord_mem' hK hcv hP hh hT 1 hr
  have m2 := sideCoord_mem' hK hcv hP hh hT 2 hr
  have z0 := zero_mem (sideSpace K h e 0)
  have z1 := zero_mem (sideSpace K h e 1)
  have z2 := zero_mem (sideSpace K h e 2)
  have hdec := eq_cvec hK hcv hP hh hT hr
  rw [hdec, deletion_cvec_one hK hcv hP hh hT m0 m1 m2, sx_eq] at h1
  rw [hdec, deletion_cvec_zero hK hcv hP hh hT m0 m1 m2,
    show c' • liftPt (e 1) + liftPt (e 2) + y = cvec e 0 c' 1 y 0 0 by simp [cvec]] at h0
  obtain ⟨a0, -, a2, -, X, -⟩ := cvec_inj hK hcv hP hh hT z0 m1 z2 z0 hx z2 h1
  obtain ⟨-, a1, -, Y, -, -⟩ := cvec_inj hK hcv hP hh hT m0 z1 z2 hy z1 z2 h0
  conv_lhs => rw [hdec]
  rw [a0, a1, a2, X, Y]

/-- **Proposition 4.2(ii)**, from the side charts. -/
theorem bilinear_core (qX : sideSpace K h e 1 → ℝ) (qY : sideSpace K h e 0 → ℝ)
    (hXex : ∀ x, ∃! σ, σ ∈ side K e 1 ∩ K.extremePoints ℝ ∧ σ ≠ e 0 ∧
      ∃ t : ℝ, 0 < t ∧ t • liftPt σ = qX x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V))
    (hXu : ∀ σ ∈ side K e 1 ∩ K.extremePoints ℝ, σ ≠ e 0 →
      ∃! x : sideSpace K h e 1, ∃ t : ℝ, 0 < t ∧
        t • liftPt σ = qX x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V))
    (hYex : ∀ y, ∃! τ, τ ∈ side K e 0 ∩ K.extremePoints ℝ ∧ τ ≠ e 1 ∧
      ∃ t : ℝ, 0 < t ∧ t • liftPt τ = qY y • liftPt (e 1) + liftPt (e 2) + (y : ℝ × V))
    (hYu : ∀ τ ∈ side K e 0 ∩ K.extremePoints ℝ, τ ≠ e 1 →
      ∃! y : sideSpace K h e 0, ∃ t : ℝ, 0 < t ∧
        t • liftPt τ = qY y • liftPt (e 1) + liftPt (e 2) + (y : ℝ × V)) :
    ∃ μ : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 2,
      (∀ x y, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 2 ∧ ∃ t : ℝ, 0 < t ∧
        t • liftPt p = qX x • liftPt (e 0) + qY y • liftPt (e 1) + liftPt (e 2) +
          (x : ℝ × V) + (y : ℝ × V) + (μ x y : ℝ × V)) ∧
      (∀ p ∈ K.extremePoints ℝ, p ∉ side K e 2 →
        ∃! xy : sideSpace K h e 1 × sideSpace K h e 0, ∃ t : ℝ, 0 < t ∧
          t • liftPt p = qX xy.1 • liftPt (e 0) + qY xy.2 • liftPt (e 1) + liftPt (e 2) +
            (xy.1 : ℝ × V) + (xy.2 : ℝ × V) + (μ xy.1 xy.2 : ℝ × V)) := by
  have hA := hP.lineAxioms
  have hinj := hT.injective hK hcv hP
  have hL0 := side_isLineFace hK hcv hP hT 0
  have hL1 := side_isLineFace hK hcv hP hT 1
  have hL2 := side_isLineFace hK hcv hP hT 2
  have e0s2 : e 0 ∈ side K e 2 := mem_side_of_ne hK hcv hP hT (i := 0) (k := 2) (by decide)
  have e1s2 : e 1 ∈ side K e 2 := mem_side_of_ne hK hcv hP hT (i := 1) (k := 2) (by decide)
  have e1n1 : e 1 ∉ side K e 1 := vertex_not_mem_side hK hcv hP hT 1
  have e0n0 : e 0 ∉ side K e 0 := vertex_not_mem_side hK hcv hP hT 0
  choose σX hσX using fun x => (hXex x).exists
  choose τY hτY using fun y => (hYex y).exists
  -- the line faces `e₂σ_x` and `e₁τ_y`
  set Bx : sideSpace K h e 1 → Set V := fun x => (join K (e 1) (σX x) : Set V) with hBx
  set By : sideSpace K h e 0 → Set V := fun y => (join K (e 0) (τY y) : Set V) with hBy
  have hσne : ∀ x, e 1 ≠ σX x := fun x h' => e1n1 (h' ▸ (hσX x).1.1)
  have hτne : ∀ y, e 0 ≠ τY y := fun y h' => e0n0 (h' ▸ (hτY y).1.1)
  have FB : ∀ x, IsLineFace K (Bx x) ∧ e 1 ∈ Bx x ∧ σX x ∈ Bx x := fun x =>
    join_spec hK hA (hT.1 1) (hσX x).1.2 (hσne x)
  have FB' : ∀ y, IsLineFace K (By y) ∧ e 0 ∈ By y ∧ τY y ∈ By y := fun y =>
    join_spec hK hA (hT.1 0) (hτY y).1.2 (hτne y)
  have e0nB : ∀ x, e 0 ∉ Bx x := by
    intro x h0
    have hB2 := eq_side_of_mem hK hcv hP hT (FB x).1 (i := 0) (j := 1) (k := 2) (by decide)
      (by decide) (by decide) h0 (FB x).2.1
    have hσ2 : σX x ∈ side K e 2 := hB2 ▸ (FB x).2.2
    exact (hσX x).2.1 (eq_vertex_of_mem_sides hK hcv hP hT (j := 1) (k := 2) (m := 0)
      (by decide) (by decide) (by decide) (hσX x).1.2 (hσX x).1.1 hσ2)
  have e1nB' : ∀ y, e 1 ∉ By y := by
    intro y h1
    have hB2 := eq_side_of_mem hK hcv hP hT (FB' y).1 (i := 0) (j := 1) (k := 2) (by decide)
      (by decide) (by decide) (FB' y).2.1 h1
    have hτ2 : τY y ∈ side K e 2 := hB2 ▸ (FB' y).2.2
    exact (hτY y).2.1 (eq_vertex_of_mem_sides hK hcv hP hT (j := 0) (k := 2) (m := 1)
      (by decide) (by decide) (by decide) (hτY y).1.2 (hτY y).1.1 hτ2)
  have hBne : ∀ x y, Bx x ≠ By y := fun x y he => e0nB x (he ▸ (FB' y).2.1)
  -- the point for `(x, y)`
  set pt : sideSpace K h e 1 → sideSpace K h e 0 → V := fun x y => meet (Bx x) (By y) with hpt
  have Fpt : ∀ x y, pt x y ∈ K.extremePoints ℝ ∧ pt x y ∈ Bx x ∧ pt x y ∈ By y := by
    intro x y
    obtain ⟨hm, hmM⟩ := meet_spec hA (FB x).1 (FB' y).1 (hBne x y)
    have : pt x y ∈ Bx x ∩ By y := by rw [hm]; exact mem_singleton _
    exact ⟨hmM, this.1, this.2⟩
  have pt2 : ∀ x y, pt x y ∉ side K e 2 := by
    intro x y h2
    have hB2 : Bx x ≠ side K e 2 := fun he => e0nB x (he ▸ e0s2)
    have := eq_of_mem_two_lines hP (FB x).1 hL2 hB2 (Fpt x y).2.1 h2 (FB x).2.1 e1s2
    exact e1nB' y (this ▸ (Fpt x y).2.2)
  set rv : sideSpace K h e 1 → sideSpace K h e 0 → ℝ × V := fun x y =>
    (vcoord K h e 2 (liftPt (pt x y)))⁻¹ • liftPt (pt x y) with hrv
  have rvK : ∀ x y, rv x y ∈ spanLift K := fun x y =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨pt x y, (Fpt x y).1.1, rfl⟩)
  have rvdec : ∀ x y, rv x y = cvec e (qX x) (qY y) 1 y x (sideCoord K h e 2 (rv x y)) := by
    intro x y
    obtain ⟨-, -, t, ht, heq⟩ := hσX x
    obtain ⟨-, -, t', ht', heq'⟩ := hτY y
    exact decomp_of_readings hK hcv hP hh hT (rvK x y) x.2 y.2
      (reading_one hK hcv hP hh hT (Fpt x y).1 (pt2 x y) (hσX x).1 (Fpt x y).2.1 ht x.2 heq)
      (reading_zero hK hcv hP hh hT (Fpt x y).1 (pt2 x y) (hτY y).1 (Fpt x y).2.2 ht' y.2 heq')
  set μ₀ : sideSpace K h e 1 → sideSpace K h e 0 → ℝ × V := fun x y => sideCoord K h e 2 (rv x y)
    with hμ₀
  have μmem : ∀ x y, μ₀ x y ∈ sideSpace K h e 2 := fun x y =>
    sideCoord_mem' hK hcv hP hh hT 2 (rvK x y)
  have spanB : ∀ {L : Set V} {q : V}, q ∈ L → liftPt q ∈ spanLift L := fun hq =>
    Submodule.subset_span ⟨_, hq, rfl⟩
  -- linearity in `y`
  have wmem : ∀ (x : sideSpace K h e 1) (y : sideSpace K h e 0), (y : ℝ × V) + μ₀ x y ∈ spanLift (Bx x) := by
    intro x y
    obtain ⟨-, -, t, ht, heq⟩ := hσX x
    have h1 : rv x y ∈ spanLift (Bx x) := Submodule.smul_mem _ _ (spanB (Fpt x y).2.1)
    have h2 : t • liftPt (σX x) ∈ spanLift (Bx x) := Submodule.smul_mem _ _ (spanB (FB x).2.2)
    have h3 : qY y • liftPt (e 1) ∈ spanLift (Bx x) := Submodule.smul_mem _ _ (spanB (FB x).2.1)
    have := sub_mem (sub_mem h1 h3) h2
    rw [heq, rvdec x y] at this
    convert this using 1
    simp only [cvec, μ₀]
    module
  have wdel : ∀ (x : sideSpace K h e 1) (y : sideSpace K h e 0), deletion K h e 0 ((y : ℝ × V) + μ₀ x y) = y := by
    intro x y
    rw [map_add, deletion_sideSpace hK hcv hP hh hT 0 0 y.2,
      deletion_sideSpace hK hcv hP hh hT 0 2 (μmem x y)]
    simp
  have injB : ∀ x, Set.InjOn (deletion K h e 0) (spanLift (Bx x)) := fun x =>
    (ProjectiveFaces.AllCentres.allCentrePerspectivity hK hcv hP hh (hT.1 0) (FB x).1 hL0
      (e0nB x) e0n0).1
  -- linearity in `x`
  have wmem' : ∀ (x : sideSpace K h e 1) (y : sideSpace K h e 0), (x : ℝ × V) + μ₀ x y ∈ spanLift (By y) := by
    intro x y
    obtain ⟨-, -, t, ht, heq⟩ := hτY y
    have h1 : rv x y ∈ spanLift (By y) := Submodule.smul_mem _ _ (spanB (Fpt x y).2.2)
    have h2 : t • liftPt (τY y) ∈ spanLift (By y) := Submodule.smul_mem _ _ (spanB (FB' y).2.2)
    have h3 : qX x • liftPt (e 0) ∈ spanLift (By y) :=
      Submodule.smul_mem _ _ (spanB (FB' y).2.1)
    have := sub_mem (sub_mem h1 h3) h2
    rw [heq, rvdec x y] at this
    convert this using 1
    simp only [cvec, μ₀]
    module
  have wdel' : ∀ (x : sideSpace K h e 1) (y : sideSpace K h e 0), deletion K h e 1 ((x : ℝ × V) + μ₀ x y) = x := by
    intro x y
    rw [map_add, deletion_sideSpace hK hcv hP hh hT 1 1 x.2,
      deletion_sideSpace hK hcv hP hh hT 1 2 (μmem x y)]
    simp
  have injB' : ∀ y, Set.InjOn (deletion K h e 1) (spanLift (By y)) := fun y =>
    (ProjectiveFaces.AllCentres.allCentrePerspectivity hK hcv hP hh (hT.1 1) (FB' y).1 hL1
      (e1nB' y) e1n1).1
  have add_y : ∀ x y₁ y₂, μ₀ x (y₁ + y₂) = μ₀ x y₁ + μ₀ x y₂ := by
    intro x y₁ y₂
    have H := injB x (wmem x (y₁ + y₂)) (add_mem (wmem x y₁) (wmem x y₂))
      (by rw [wdel, map_add, wdel, wdel, Submodule.coe_add])
    rw [Submodule.coe_add] at H
    have := sub_eq_zero.2 H
    rw [← sub_eq_zero]
    convert this using 1
    abel
  have smul_y : ∀ x (c : ℝ) y, μ₀ x (c • y) = c • μ₀ x y := by
    intro x c y
    have H := injB x (wmem x (c • y)) (Submodule.smul_mem _ c (wmem x y))
      (by rw [wdel, map_smul, wdel, Submodule.coe_smul])
    rw [Submodule.coe_smul, smul_add] at H
    exact add_left_cancel H
  have add_x : ∀ x₁ x₂ y, μ₀ (x₁ + x₂) y = μ₀ x₁ y + μ₀ x₂ y := by
    intro x₁ x₂ y
    have H := injB' y (wmem' (x₁ + x₂) y) (add_mem (wmem' x₁ y) (wmem' x₂ y))
      (by rw [wdel', map_add, wdel', wdel', Submodule.coe_add])
    rw [Submodule.coe_add] at H
    have := sub_eq_zero.2 H
    rw [← sub_eq_zero]
    convert this using 1
    abel
  have smul_x : ∀ (c : ℝ) x y, μ₀ (c • x) y = c • μ₀ x y := by
    intro c x y
    have H := injB' y (wmem' (c • x) y) (Submodule.smul_mem _ c (wmem' x y))
      (by rw [wdel', map_smul, wdel', Submodule.coe_smul])
    rw [Submodule.coe_smul, smul_add] at H
    exact add_left_cancel H
  let μ : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 2 :=
    LinearMap.mk₂ ℝ (fun x y => ⟨μ₀ x y, μmem x y⟩)
      (fun x₁ x₂ y => Subtype.ext (add_x x₁ x₂ y)) (fun c x y => Subtype.ext (smul_x c x y))
      (fun x y₁ y₂ => Subtype.ext (add_y x y₁ y₂)) (fun c x y => Subtype.ext (smul_y x c y))
  have hμ : ∀ x y, ((μ x y : sideSpace K h e 2) : ℝ × V) = μ₀ x y := fun x y => rfl
  -- the existence clause
  have hexist : ∀ x y, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 2 ∧ ∃ t : ℝ, 0 < t ∧
      t • liftPt p = cvec e (qX x) (qY y) 1 y x (μ₀ x y) := fun x y =>
    ⟨pt x y, (Fpt x y).1, pt2 x y, _, inv_pos.2 (vcoord_pos hK hcv hP hh hT 2 (Fpt x y).1
      (pt2 x y)), rvdec x y⟩
  refine ⟨μ, fun x y => ?_, fun p hp hp2 => ?_⟩
  · simp only [hμ, phi_eq]
    exact hexist x y
  · simp only [hμ, phi_eq]
    -- the point `σ` on `L₁₃` and `τ` on `L₂₃` seen from `e 1` and `e 0`
    have he1p : e 1 ≠ p := fun he => hp2 (he ▸ e1s2)
    have he0p : e 0 ≠ p := fun he => hp2 (he ▸ e0s2)
    obtain ⟨hJ, he1J, hpJ⟩ := join_spec hK hA (hT.1 1) hp he1p
    obtain ⟨hJ', he0J', hpJ'⟩ := join_spec hK hA (hT.1 0) hp he0p
    have hJ1 : (join K (e 1) p : Set V) ≠ side K e 1 := fun he => e1n1 (he ▸ he1J)
    have hJ0 : (join K (e 0) p : Set V) ≠ side K e 0 := fun he => e0n0 (he ▸ he0J')
    obtain ⟨hm, hmM⟩ := meet_spec hA hJ hL1 hJ1
    obtain ⟨hm', hmM'⟩ := meet_spec hA hJ' hL0 hJ0
    set σ := meet (join K (e 1) p : Set V) (side K e 1)
    set τ := meet (join K (e 0) p : Set V) (side K e 0)
    have hσ : σ ∈ (join K (e 1) p : Set V) ∩ side K e 1 := by rw [hm]; exact mem_singleton _
    have hτ : τ ∈ (join K (e 0) p : Set V) ∩ side K e 0 := by rw [hm']; exact mem_singleton _
    have hσ0 : σ ≠ e 0 := by
      intro he
      have hJ2 := eq_side_of_mem hK hcv hP hT hJ (i := 0) (j := 1) (k := 2) (by decide)
        (by decide) (by decide) (he ▸ hσ.1) he1J
      exact hp2 (hJ2 ▸ hpJ)
    have hτ1 : τ ≠ e 1 := by
      intro he
      have hJ2 := eq_side_of_mem hK hcv hP hT hJ' (i := 0) (j := 1) (k := 2) (by decide)
        (by decide) (by decide) he0J' (he ▸ hτ.1)
      exact hp2 (hJ2 ▸ hpJ')
    obtain ⟨x, ⟨t, ht, heq⟩, -⟩ := hXu σ ⟨hσ.2, hmM⟩ hσ0
    obtain ⟨y, ⟨t', ht', heq'⟩, -⟩ := hYu τ ⟨hτ.2, hmM'⟩ hτ1
    have hσx : σX x = σ := ((hXex x).unique (hσX x) ⟨⟨hσ.2, hmM⟩, hσ0, t, ht, heq⟩)
    have hτy : τY y = τ := ((hYex y).unique (hτY y) ⟨⟨hτ.2, hmM'⟩, hτ1, t', ht', heq'⟩)
    have hσne' : e 1 ≠ σ := fun he => e1n1 (he ▸ hσ.2)
    have hτne' : e 0 ≠ τ := fun he => e0n0 (he ▸ hτ.2)
    have hJeq : (join K (e 1) p : Set V) = Bx x := by
      simp only [hBx, hσx]
      exact eq_join hK hA (hT.1 1) hmM hσne' hJ he1J hσ.1
    have hJeq' : (join K (e 0) p : Set V) = By y := by
      simp only [hBy, hτy]
      exact eq_join hK hA (hT.1 0) hmM' hτne' hJ' he0J' hτ.1
    have hppt : p = pt x y := eq_of_mem_two_lines hP (FB x).1 (FB' y).1 (hBne x y)
      (hJeq ▸ hpJ) (hJeq' ▸ hpJ') (Fpt x y).2.1 (Fpt x y).2.2
    obtain ⟨-, -, ⟨s, hs, hseq⟩⟩ := hexist x y
    refine ⟨(x, y), ⟨_, inv_pos.2 (vcoord_pos hK hcv hP hh hT 2 hp hp2), ?_⟩, ?_⟩
    · rw [hppt]; exact rvdec x y
    · rintro ⟨x', y'⟩ ⟨s', hs', hseq'⟩
      have z := zero_mem (sideSpace K h e 2)
      have a2 := congrArg (vcoord K h e 2) hseq'
      rw [vcoord_cvec hK hcv hP hh hT y'.2 x'.2 (μmem x' y'), map_smul, smul_eq_mul] at a2
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at a2
      have hs'eq : s' = (vcoord K h e 2 (liftPt p))⁻¹ := eq_inv_of_mul_eq_one_left a2
      have hr : (vcoord K h e 2 (liftPt p))⁻¹ • liftPt p = rv x y := by rw [hppt]
      rw [hs'eq, hr, rvdec x y] at hseq'
      obtain ⟨-, -, -, hy, hx, -⟩ := cvec_inj hK hcv hP hh hT y.2 x.2 (μmem x y) y'.2 x'.2
        (μmem x' y') hseq'
      exact Prod.ext (Subtype.ext hx.symm) (Subtype.ext hy.symm)

end Plane

end ProjectiveFaces.Charts
