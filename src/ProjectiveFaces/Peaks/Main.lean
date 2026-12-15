module

public import ProjectiveFaces.Triangle.Main
public import Mathlib.Analysis.Convex.Exposed

/-!
# A triangle adapted to the height (Lemma 4.6)

Let `K` be a compact convex set whose faces form a projective plane, lifted to height one in
`ℝ × V`, and let `h` choose an exposing functional `h_G` for every line face `G`
(`ProjectiveFaces.Projection.IsExposingFamily`). For an arbitrary triangle the three normalized
vertex coordinates `a₁, a₂, a₃` need not sum to the height `η(t, x) = t`. Lemma 4.6 of the paper
chooses a triangle for which they do:

choose a line face `B`, let `e₁` maximize `x ↦ h_B (1, x)` on `K`, take an extreme point `e₂` of
`K` on `B`, and let `e₃` maximize `x ↦ h_{L₁₂} (1, x)` on `B`, where `L₁₂` is the line face
through `e₁` and `e₂`. Both maxima are attained at a single point, `e₁, e₂, e₃` form a triangle
with `L₂₃ = B`, and `η = a₁ + a₂ + a₃` on the lifted span `E_K`.

The vertices `e₁, e₂, e₃` are `e 0, e 1, e 2` with `e = ![e₁, e₂, e₃]`, and `a_k` is
`ProjectiveFaces.Triangle.vcoord K h e k`. The paper takes `e₂` on the relative boundary of `B`;
here `e₂` is an extreme point of `K` on `B`, which is the same thing when the faces form a
projective plane (every relative boundary point of a line face is a point face) and is the form
the triangle needs. The height `η` is the first coordinate `z.1`.

The maximizer sets are exposed faces (`ContinuousLinearMap.toExposed`); being nonempty proper
faces, each is a point face or a line face, and the line-face case is excluded as in the paper.
-/

@[expose] public section

namespace ProjectiveFaces.Peaks

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsFaceOf IsPointFace IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- The points of a convex set `S` where `x ↦ φ (1, x)` is maximal form a face of `S` (an exposed
face, exposed by the linear part of `φ`). -/
theorem peakSet_face {S : Set V} (hS : Convex ℝ S) (φ : ℝ × V →ₗ[ℝ] ℝ) :
    Convex ℝ {x ∈ S | ∀ y ∈ S, φ (liftPt y) ≤ φ (liftPt x)} ∧
      IsExtreme ℝ S {x ∈ S | ∀ y ∈ S, φ (liftPt y) ≤ φ (liftPt x)} := by
  set l : V →ₗ[ℝ] ℝ := φ ∘ₗ LinearMap.inr ℝ ℝ V
  have hφ : ∀ y, φ (liftPt y) = φ ((1 : ℝ), (0 : V)) + l y := by
    intro y
    have : liftPt y = ((1 : ℝ), (0 : V)) + ((0 : ℝ), y) := by ext <;> simp [liftPt]
    rw [this, map_add]
    rfl
  have hset : {x ∈ S | ∀ y ∈ S, φ (liftPt y) ≤ φ (liftPt x)} =
      (LinearMap.toContinuousLinearMap l).toExposed S := by
    ext x
    simp [ContinuousLinearMap.toExposed, hφ]
  have hE : IsExposed ℝ S ((LinearMap.toContinuousLinearMap l).toExposed S) :=
    ContinuousLinearMap.toExposed.isExposed
  rw [hset]
  exact ⟨hE.convex hS, hE.isExtreme⟩

/-- On a nonempty compact set the function `x ↦ φ (1, x)` attains its maximum. -/
theorem exists_peak {S : Set V} (hSc : IsCompact S) (hSne : S.Nonempty) (φ : ℝ × V →ₗ[ℝ] ℝ) :
    ∃ x ∈ S, ∀ y ∈ S, φ (liftPt y) ≤ φ (liftPt x) := by
  have hcont : Continuous fun x : V => φ (liftPt x) :=
    (LinearMap.continuous_of_finiteDimensional φ).comp (continuous_const.prodMk continuous_id)
  obtain ⟨x, hx, hmax⟩ := hSc.exists_isMaxOn hSne hcont.continuousOn
  exact ⟨x, hx, fun y hy => hmax hy⟩

omit [FiniteDimensional ℝ V] in
/-- A linear functional nonnegative at the lifts `(1, x)`, `x ∈ S`, of a convex set is
nonnegative on the lifted cone `C(S)`. -/
theorem nonneg_liftCone {S : Set V} (hS : Convex ℝ S) (f : ℝ × V →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f (liftPt x)) : ∀ z ∈ liftCone S, 0 ≤ f z := by
  intro z hz
  rcases (mem_liftCone hS).1 hz with rfl | ⟨t, ht, x, hx, rfl⟩
  · simp
  · rw [map_smul, smul_eq_mul]
    exact mul_nonneg ht.le (hf x hx)

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h)
include hK hcv hP hh

omit [FiniteDimensional ℝ V] hK hcv hP in
/-- An exposing functional of a line face vanishes at the lifts of its points. -/
theorem expose_zero {G : Set V} (hG : IsLineFace K G) {x : V} (hx : x ∈ G) :
    h G (liftPt x) = 0 :=
  (((hh G hG).2 (liftPt x)).2 (liftPt_mem_liftCone hx)).2

/-- **The first peak.** For a line face `B`, the function `x ↦ h_B (1, x)` attains its maximum on
`K` at exactly one point `p`; it is an extreme point of `K` off `B`. -/
theorem firstPeak {B : Set V} (hB : IsLineFace K B) :
    ∃ p, p ∈ K.extremePoints ℝ ∧ p ∉ B ∧
      ∀ x, (x ∈ K ∧ ∀ y ∈ K, h B (liftPt y) ≤ h B (liftPt x)) ↔ x = p := by
  set F := {x ∈ K | ∀ y ∈ K, h B (liftPt y) ≤ h B (liftPt x)} with hFdef
  have hF : IsFaceOf K F := peakSet_face hcv (h B)
  obtain ⟨x₁, hx₁⟩ := exists_peak hK (hP.lineAxioms.nonempty) (h B)
  have hx₁F : x₁ ∈ F := hx₁
  obtain ⟨b, hb⟩ := lf_nonempty hB
  have hBK : B ⊆ K := lf_subset hB
  obtain ⟨x₀, hx₀K, hx₀B⟩ : ∃ x₀ ∈ K, x₀ ∉ B := by
    by_contra hcon
    push Not at hcon
    exact lf_ne hB (Subset.antisymm hBK hcon)
  have hpos : 0 < h B (liftPt x₀) := expose_pos hK hcv hh hB hx₀K hx₀B
  -- points of `F` are off `B`
  have hFB : ∀ x ∈ F, x ∉ B := by
    intro x hx hxB
    have := hx.2 x₀ hx₀K
    rw [expose_zero hh hB hxB] at this
    linarith
  have hbF : b ∉ F := fun hbF => hFB b hbF hb
  have hFK : F ≠ K := fun hFK => hbF (hFK ▸ hBK hb)
  rcases hP.1 F hF ⟨x₁, hx₁F⟩ hFK with ⟨-, p, hp⟩ | hFl
  · have hpF : p ∈ F := hp ▸ mem_singleton p
    refine ⟨p, ?_, hFB p hpF, fun x => ?_⟩
    · have hext : IsExtreme ℝ K {p} := hp ▸ hF.2
      exact isExtreme_singleton.1 hext
    · change x ∈ F ↔ x = p
      rw [hp, mem_singleton_iff]
  · exfalso
    have hne : F ≠ B := fun hFB' => hbF (hFB' ▸ hb)
    obtain ⟨p, ⟨-, hpF, hpB⟩, -⟩ := hP.2.2.1 F B hFl hB hne
    exact hFB p hpF hpB

/-- **The second peak.** Let `B` be a line face, `e₁` an extreme point off `B` and `e₂` an
extreme point on `B`, and `L = join K e₁ e₂` the line face through them. The function
`x ↦ h_L (1, x)` attains its maximum on `B` at exactly one point `q`; it is an extreme point of `K`
on `B`, different from `e₂` and off `L`. -/
theorem secondPeak {B : Set V} (hB : IsLineFace K B) {e₁ e₂ : V}
    (he₁ : e₁ ∈ K.extremePoints ℝ) (he₁B : e₁ ∉ B) (he₂ : e₂ ∈ B ∩ K.extremePoints ℝ) :
    ∃ q, q ∈ K.extremePoints ℝ ∧ q ∈ B ∧ q ≠ e₂ ∧ q ∉ (join K e₁ e₂ : Set V) ∧
      ∀ x, (x ∈ B ∧ ∀ y ∈ B, h (join K e₁ e₂ : Set V) (liftPt y) ≤
        h (join K e₁ e₂ : Set V) (liftPt x)) ↔ x = q := by
  have hA := hP.lineAxioms
  have h12 : e₁ ≠ e₂ := fun heq => he₁B (heq ▸ he₂.1)
  obtain ⟨hL, he₁L, he₂L⟩ := join_spec hK hA he₁ he₂.2 h12
  set L : Set V := (join K e₁ e₂ : Set V) with hLdef
  set F := {x ∈ B | ∀ y ∈ B, h L (liftPt y) ≤ h L (liftPt x)} with hFdef
  have hF0 := peakSet_face (lf_convex hB) (h L)
  have hF : IsFaceOf K F := ⟨hF0.1, (lf_isExtreme hB).trans hF0.2⟩
  have hBc : IsCompact B := lf_isCompact hB hK
  obtain ⟨x₁, hx₁⟩ := exists_peak hBc (lf_nonempty hB) (h L)
  have hx₁F : x₁ ∈ F := hx₁
  have hBK : B ⊆ K := lf_subset hB
  obtain ⟨x₀, hx₀B, hx₀L⟩ : ∃ x₀ ∈ B, x₀ ∉ L := by
    by_contra hcon
    push Not at hcon
    rcases lf_max hB (lf_convex hL) (lf_isExtreme hL) hcon with hLB | hLK
    · exact he₁B (hLB ▸ he₁L)
    · exact lf_ne hL hLK
  have hpos : 0 < h L (liftPt x₀) := expose_pos hK hcv hh hL (hBK hx₀B) hx₀L
  have hFL : ∀ x ∈ F, x ∉ L := by
    intro x hx hxL
    have := hx.2 x₀ hx₀B
    rw [expose_zero hh hL hxL] at this
    linarith
  have he₂F : e₂ ∉ F := fun h' => hFL e₂ h' he₂L
  have hFK : F ≠ K := fun hFK => he₂F (hFK ▸ hBK he₂.1)
  rcases hP.1 F hF ⟨x₁, hx₁F⟩ hFK with ⟨-, q, hq⟩ | hFl
  · have hqF : q ∈ F := hq ▸ mem_singleton q
    refine ⟨q, ?_, hqF.1, fun hqe => he₂F (hqe ▸ hqF), hFL q hqF, fun x => ?_⟩
    · have hext : IsExtreme ℝ K {q} := hq ▸ hF.2
      exact isExtreme_singleton.1 hext
    · change x ∈ F ↔ x = q
      rw [hq, mem_singleton_iff]
  · exfalso
    have hFB : F ⊆ B := fun x hx => hx.1
    rcases lf_max hFl (lf_convex hB) (lf_isExtreme hB) hFB with hBF | hBK'
    · exact he₂F (hBF ▸ he₂.1)
    · exact lf_ne hB hBK'

/-- **Lemma 4.6 (distinguished triangle).** Let `K` be a compact convex set whose faces form a
projective plane, `h` an exposing family for its line faces, `B` a line face and `e₂` an extreme
point of `K` on `B`.

* The function `x ↦ h_B (1, x)` attains its maximum on `K` at exactly one point `e₁`.
* For that `e₁`, with `L₁₂ = join K e₁ e₂` the line face through `e₁` and `e₂`, the function
  `x ↦ h_{L₁₂} (1, x)` attains its maximum on `B` at exactly one point `e₃`.
* For these points, `e = ![e₁, e₂, e₃]` is a triangle, its side `L₂₃` opposite `e₁` is `B`, its
  side `L₁₂` opposite `e₃` is `join K e₁ e₂`, and on the lifted span `E_K` the height
  `η(t, x) = t` is the sum `a₁ + a₂ + a₃` of the three normalized vertex coordinates
  (`ProjectiveFaces.Triangle.vcoord`). -/
theorem trianglePeaks {B : Set V} (hB : IsLineFace K B) {e₂ : V}
    (he₂ : e₂ ∈ B ∩ K.extremePoints ℝ) :
    (∃! e₁, e₁ ∈ K ∧ ∀ x ∈ K, h B (liftPt x) ≤ h B (liftPt e₁)) ∧
    ∀ e₁, (e₁ ∈ K ∧ ∀ x ∈ K, h B (liftPt x) ≤ h B (liftPt e₁)) →
      (∃! e₃, e₃ ∈ B ∧ ∀ x ∈ B, h (join K e₁ e₂ : Set V) (liftPt x) ≤
        h (join K e₁ e₂ : Set V) (liftPt e₃)) ∧
      ∀ e₃, (e₃ ∈ B ∧ ∀ x ∈ B, h (join K e₁ e₂ : Set V) (liftPt x) ≤
          h (join K e₁ e₂ : Set V) (liftPt e₃)) →
        IsTriangle K ![e₁, e₂, e₃] ∧ side K ![e₁, e₂, e₃] 0 = B ∧
          side K ![e₁, e₂, e₃] 2 = (join K e₁ e₂ : Set V) ∧
          ∀ z ∈ spanLift K, z.1 = ∑ k, vcoord K h ![e₁, e₂, e₃] k z := by
  have hA := hP.lineAxioms
  obtain ⟨p, hpext, hpB, hpiff⟩ := firstPeak hK hcv hP hh hB
  refine ⟨⟨p, (hpiff p).2 rfl, fun x hx => (hpiff x).1 hx⟩, fun e₁ he₁ => ?_⟩
  obtain rfl := (hpiff e₁).1 he₁
  obtain ⟨q, hqext, hqB, hqe₂, hqL, hqiff⟩ := secondPeak hK hcv hP hh hB hpext hpB he₂
  refine ⟨⟨q, (hqiff q).2 rfl, fun x hx => (hqiff x).1 hx⟩, fun e₃ he₃ => ?_⟩
  obtain rfl := (hqiff e₃).1 he₃
  set e : Fin 3 → V := ![e₁, e₂, e₃] with he
  have h12 : e₁ ≠ e₂ := fun heq => hpB (heq ▸ he₂.1)
  obtain ⟨hL, hpL, he₂L⟩ := join_spec hK hA hpext he₂.2 h12
  have hside0 : side K e 0 = B :=
    (eq_join hK hA he₂.2 hqext (Ne.symm hqe₂) hB he₂.1 hqB).symm
  have hside2 : side K e 2 = (join K e₁ e₂ : Set V) := rfl
  have hT : IsTriangle K e := by
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      exacts [hpext, he₂.2, hqext]
    · rintro ⟨L', hL', hall⟩
      have h1 : e₁ ∈ L' := hall 0
      have h2 : e₂ ∈ L' := hall 1
      have h3 : e₃ ∈ L' := hall 2
      have hL'B : L' = B := hA.eq_of_mem hL' hB (Ne.symm hqe₂) h2 he₂.1 h3 hqB
      exact hpB (hL'B ▸ h1)
  refine ⟨hT, hside0, hside2, ?_⟩
  -- the two normalizing constants
  have hc1 : 0 < h B (liftPt e₁) := expose_pos hK hcv hh hB hpext.1 hpB
  have hc3 : 0 < h (join K e₁ e₂ : Set V) (liftPt e₃) :=
    expose_pos hK hcv hh hL (lf_subset hB hqB) hqL
  have hv0 : ∀ z, vcoord K h e 0 z = (h B (liftPt e₁))⁻¹ * h B z := by
    intro z; rw [vcoord_apply, hside0]; rfl
  have hv2 : ∀ z, vcoord K h e 2 z =
      (h (join K e₁ e₂ : Set V) (liftPt e₃))⁻¹ * h (join K e₁ e₂ : Set V) z := by
    intro z; rw [vcoord_apply]; rfl
  have hself : ∀ k, vcoord K h e k (liftPt (e k)) = 1 := vcoord_self hK hcv hP hh hT
  have hoff : ∀ j k : Fin 3, j ≠ k → vcoord K h e k (liftPt (e j)) = 0 :=
    fun j k hjk => vcoord_of_ne hK hcv hP hh hT hjk
  -- `η - a₁` is nonnegative on `C` and vanishes at `e₁`
  set f₁ : ℝ × V →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ V - vcoord K h e 0 with hf₁
  have hf₁app : ∀ z, f₁ z = z.1 - vcoord K h e 0 z := fun z => rfl
  have hf₁nn : ∀ z ∈ liftCone K, 0 ≤ f₁ z := by
    refine nonneg_liftCone hcv f₁ fun x hx => ?_
    rw [hf₁app, hv0, liftPt_fst, sub_nonneg, inv_mul_le_iff₀ hc1, mul_one]
    exact he₁.2 x hx
  have hf₁side : ∀ j, ∀ z ∈ liftCone (side K e j), 0 ≤ f₁ z := fun j z hz =>
    hf₁nn z (liftCone_mono (lf_subset (side_isLineFace hK hcv hP hT j)) hz)
  have hf₁e : f₁ (liftPt (e 0)) = 0 := by rw [hf₁app, hself, liftPt_fst, sub_self]
  have hf₁m : ∀ m : Fin 3, m ≠ 0 → f₁ (liftPt (e m)) = 1 := by
    intro m hm; rw [hf₁app, hoff m 0 hm, liftPt_fst, sub_zero]
  -- on `E_{L₁₃}` and `E_{L₁₂}`
  have hS1 : ∀ z ∈ spanLift (side K e 1), f₁ z = vcoord K h e 2 z := by
    intro z hz
    rw [sideSupport hK hcv hP hh hT (j := 1) (k := 0) (m := 2) (by decide) (by decide)
      (by decide) f₁ (hf₁side 1) hf₁e hz, hf₁m 2 (by decide), one_mul]
  have hS2 : ∀ z ∈ spanLift (side K e 2), f₁ z = vcoord K h e 1 z := by
    intro z hz
    rw [sideSupport hK hcv hP hh hT (j := 2) (k := 0) (m := 1) (by decide) (by decide)
      (by decide) f₁ (hf₁side 2) hf₁e hz, hf₁m 1 (by decide), one_mul]
  -- `η - a₃` is nonnegative on `C_B` and vanishes at `e₃`
  set f₃ : ℝ × V →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ V - vcoord K h e 2 with hf₃
  have hf₃app : ∀ z, f₃ z = z.1 - vcoord K h e 2 z := fun z => rfl
  have hf₃nn : ∀ z ∈ liftCone (side K e 0), 0 ≤ f₃ z := by
    refine nonneg_liftCone (lf_convex (side_isLineFace hK hcv hP hT 0)) f₃ fun x hx => ?_
    rw [hside0] at hx
    rw [hf₃app, hv2, liftPt_fst, sub_nonneg, inv_mul_le_iff₀ hc3, mul_one]
    exact he₃.2 x hx
  have hf₃e : f₃ (liftPt (e 2)) = 0 := by rw [hf₃app, hself, liftPt_fst, sub_self]
  have hS0 : ∀ z ∈ spanLift (side K e 0), f₃ z = vcoord K h e 1 z := by
    intro z hz
    rw [sideSupport hK hcv hP hh hT (j := 0) (k := 2) (m := 1) (by decide) (by decide)
      (by decide) f₃ hf₃nn hf₃e hz, hf₃app, hoff 1 2 (by decide), liftPt_fst, sub_zero,
      one_mul]
  -- `η - a₁ - a₂ - a₃` vanishes on the three side spans
  set ψ : ℝ × V →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ V - ∑ k, vcoord K h e k with hψ
  have hψapp : ∀ z, ψ z = z.1 - (vcoord K h e 0 z + vcoord K h e 1 z + vcoord K h e 2 z) := by
    intro z
    simp [hψ, Fin.sum_univ_three]
  have hψside : ∀ k, ∀ z ∈ spanLift (side K e k), ψ z = 0 := by
    intro k z hz
    have hzero := vcoord_spanSide hK hcv hP hh hT k hz
    rw [hψapp]
    fin_cases k
    · have := hS0 z hz
      rw [hf₃app] at this
      simp only [Fin.zero_eta] at hzero
      linarith
    · have := hS1 z hz
      rw [hf₁app] at this
      simp only [Fin.mk_one] at hzero
      linarith
    · have := hS2 z hz
      rw [hf₁app] at this
      simp only [Fin.reduceFinMk] at hzero
      linarith
  intro z hz
  obtain ⟨hmem, hdec⟩ := (triangleCoordinates hK hcv hP hh hT).2.2.2.2.2.1 z hz
  have hvert : ∀ k, ψ (liftPt (e k)) = 0 := fun k =>
    hψside (k + 1) _ (Submodule.subset_span (mem_image_of_mem _
      (mem_side_of_ne hK hcv hP hT (fin3_succ_ne k).symm)))
  have hsc : ∀ k, ψ (sideCoord K h e k z) = 0 := fun k => hψside k _ (hmem k).1.1
  have hψz : ψ z = 0 := by
    rw [hdec, map_add, map_sum, map_sum]
    simp [map_smul, hvert, hsc]
  rw [hψapp] at hψz
  rw [Fin.sum_univ_three]
  linarith

/-- **A triangle on which the height is the sum of the vertex coordinates** (the form of
Lemma 4.6 used for Theorem 4.7). Some triangle `e` has `η = a₁ + a₂ + a₃` on the lifted span
`E_K`, with `η(t, x) = t` and `a_k = vcoord K h e k`. -/
theorem exists_traceTriangle :
    ∃ e : Fin 3 → V, IsTriangle K e ∧ ∀ z ∈ spanLift K, z.1 = ∑ k, vcoord K h e k z := by
  obtain ⟨B, -, hB, -, -⟩ := hP.2.2.2.2
  obtain ⟨b, -, -, hb, -, -, hbB, -⟩ := hP.2.2.2.1 B hB
  obtain ⟨⟨e₁, he₁, -⟩, hrest⟩ := trianglePeaks hK hcv hP hh hB ⟨hbB, hb⟩
  obtain ⟨⟨e₃, he₃, -⟩, hfin⟩ := hrest e₁ he₁
  obtain ⟨hT, -, -, htr⟩ := hfin e₃ he₃
  exact ⟨_, hT, htr⟩

end Plane

end ProjectiveFaces.Peaks
