module

public import ProjectiveFaces.PlaneTopology.Lines
public import ProjectiveFaces.PlaneTopology.Combination

/-!
# The dimension of a projective plane of faces

Let `K` be a compact convex set whose faces form a projective plane, with line faces of affine
dimension `d + 1`. Fix an extreme point `p` and two line faces `F₁`, `F₂` through `p`. A line face
missing `p` meets `F₁` and `F₂` in extreme points other than `p`, and is recovered as their join
(`boundaryProductChart`). The relative boundaries of `F₁`, `F₂` are `d`-spheres, so the line faces
missing `p` are parametrized by `ℝ^d × ℝ^d`.

Fix a line face `B₀` missing `p`, affinely independent extreme points `z₀, …, z_{d+1}` on it and a
linear map `P` keeping them affinely independent. Moving each `zᵢ` to a nearby line face `B` by
the perspectivity from `p` keeps them affinely independent, an open condition. Strictly positive
barycentric weights on the moved points give a continuous injection of a nonempty open subset of
`ℝ^d × ℝ^d × ℝ^{d+1}` into the nonextreme part of the relative boundary of `K`; the inverse
direction `x ↦ (B ∩ F₁, B ∩ F₂, P x)` for the line face `B` through `x` is a continuous injection
on a nonempty relatively open part of that boundary. The boundary is a sphere of dimension
`dim K - 1`, so invariance of dimension in both directions gives `dim K = 3d + 2`.

This proves the dimension statement of Labardini-Fragoso, Neumann-Coto and Takane
(D. Labardini-Fragoso, M. Neumann-Coto, M. Takane, *Cones and convex bodies with modular face lattices*, Proc. Amer. Math. Soc. 140 (2012),
4337–4350, proof of Theorem 1 and §4). Only continuous injections on open sets are used, through
`ProjectiveFaces.Topology.chartDimLe`; no openness of a chart image is needed.
-/

@[expose] public section

namespace ProjectiveFaces.PlaneTopology

open Set Module Metric TopologicalSpace
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

section Setup

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
include hK hcv hP

/-- Continuity of the meet of two moving line faces. -/
theorem meet_comp {X : Type*} [TopologicalSpace X] {g₁ g₂ : X → NonemptyCompacts V} {s : Set X}
    (h₁ : ContinuousOn g₁ s) (h₂ : ContinuousOn g₂ s)
    (h : ∀ x ∈ s, IsLineFace K (g₁ x : Set V) ∧ IsLineFace K (g₂ x : Set V) ∧
      (g₁ x : Set V) ≠ g₂ x) :
    ContinuousOn (fun x => meet (g₁ x : Set V) (g₂ x)) s := by
  have hm := meetContinuous hK hcv hP.lineAxioms
  have hmaps : MapsTo (fun x => (g₁ x, g₂ x)) s
      {y : NonemptyCompacts V × NonemptyCompacts V | IsLineFace K (y.1 : Set V) ∧
        IsLineFace K (y.2 : Set V) ∧ y.1 ≠ y.2} := by
    intro x hx
    obtain ⟨a, b, c⟩ := h x hx
    refine ⟨a, b, ?_⟩
    intro e
    exact c (congrArg (fun C : NonemptyCompacts V => (C : Set V)) e)
  exact (hm.comp (h₁.prodMk h₂) hmaps).congr (fun x _ => rfl)

omit hK hcv in
/-- There are an extreme point `p`, two line faces meeting exactly at `p`, and on each a further
extreme point. -/
theorem exists_config : ∃ p ∈ K.extremePoints ℝ, ∃ F₁ F₂ : Set V, IsLineFace K F₁ ∧
    IsLineFace K F₂ ∧ F₁ ∩ F₂ = {p} ∧ (∃ x₁ ∈ F₁ ∩ K.extremePoints ℝ, x₁ ≠ p) ∧
    ∃ x₂ ∈ F₂ ∩ K.extremePoints ℝ, x₂ ≠ p := by
  obtain ⟨L, L', hL, hL', hne⟩ := hP.2.2.2.2
  obtain ⟨hint, hm⟩ := meet_spec hP.lineAxioms hL hL' hne
  refine ⟨meet L L', hm, L, L', hL, hL', hint, ?_, ?_⟩
  · obtain ⟨a, b, c, ha, hb, hc, haL, hbL, hcL, hab, hac, hbc⟩ := hP.2.2.2.1 L hL
    obtain ⟨g, hg, hgm, -⟩ :=
      exists_ne_ne_of_three (u := meet L L') (w := meet L L') hab hac hbc
    refine ⟨g, ?_, hgm⟩
    rcases hg with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  · obtain ⟨a, b, c, ha, hb, hc, haL, hbL, hcL, hab, hac, hbc⟩ := hP.2.2.2.1 L' hL'
    obtain ⟨g, hg, hgm, -⟩ :=
      exists_ne_ne_of_three (u := meet L L') (w := meet L L') hab hac hbc
    refine ⟨g, ?_, hgm⟩
    rcases hg with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

omit hcv in
/-- **Lines missing a point.** For an extreme point `p` and two line faces `F₁`, `F₂` meeting
exactly at `p`, a line face `B` missing `p` meets `F₁`, `F₂` in extreme points other than `p`
and is their join; conversely the join of extreme points `y₁ ∈ F₁`, `y₂ ∈ F₂` other than `p` is a
line face missing `p` meeting `F₁`, `F₂` in `y₁`, `y₂`. Thus `B ↦ (B ∩ F₁, B ∩ F₂)` is a
bijection from the line faces missing `p` onto the product of the punctured lines, continuous in
both directions by `meetContinuous` and `joinContinuous`. -/
theorem boundaryProductChart {p : V} {F₁ F₂ : Set V} (hF₁ : IsLineFace K F₁)
    (hF₂ : IsLineFace K F₂) (hF : F₁ ∩ F₂ = {p}) :
    (∀ B, IsLineFace K B → p ∉ B →
      meet B F₁ ∈ (F₁ ∩ K.extremePoints ℝ) \ {p} ∧ meet B F₂ ∈ (F₂ ∩ K.extremePoints ℝ) \ {p} ∧
        (join K (meet B F₁) (meet B F₂) : Set V) = B) ∧
    (∀ y₁ ∈ (F₁ ∩ K.extremePoints ℝ) \ {p}, ∀ y₂ ∈ (F₂ ∩ K.extremePoints ℝ) \ {p},
      IsLineFace K (join K y₁ y₂ : Set V) ∧ p ∉ (join K y₁ y₂ : Set V) ∧
        y₁ ∈ (join K y₁ y₂ : Set V) ∧ y₂ ∈ (join K y₁ y₂ : Set V) ∧
        meet (join K y₁ y₂ : Set V) F₁ = y₁ ∧ meet (join K y₁ y₂ : Set V) F₂ = y₂) := by
  have hA := hP.lineAxioms
  have hpF₁ : p ∈ F₁ := (hF.symm ▸ mem_singleton p : p ∈ F₁ ∩ F₂).1
  have hpF₂ : p ∈ F₂ := (hF.symm ▸ mem_singleton p : p ∈ F₁ ∩ F₂).2
  have hpoint : ∀ {y₁ y₂}, y₁ ∈ F₁ → y₂ ∈ F₂ → y₁ ≠ p → y₁ ≠ y₂ := by
    intro y₁ y₂ h₁ h₂ hp e
    have : y₁ ∈ F₁ ∩ F₂ := ⟨h₁, e ▸ h₂⟩
    rw [hF] at this
    exact hp this
  have hmeet : ∀ {B F}, IsLineFace K B → IsLineFace K F → p ∉ B → p ∈ F →
      meet B F ∈ (F ∩ K.extremePoints ℝ) \ {p} ∧ meet B F ∈ B ∧ B ∩ F = {meet B F} := by
    intro B F hB hF' hpB hpF
    have hBF : B ≠ F := fun h => hpB (h ▸ hpF)
    obtain ⟨hint, hm⟩ := meet_spec hA hB hF' hBF
    have hmem : meet B F ∈ B ∩ F := by rw [hint]; rfl
    exact ⟨⟨⟨hmem.2, hm⟩, fun h => hpB (h ▸ hmem.1)⟩, hmem.1, hint⟩
  refine ⟨fun B hB hpB => ?_, fun y₁ hy₁ y₂ hy₂ => ?_⟩
  · obtain ⟨h₁, h₁B, -⟩ := hmeet hB hF₁ hpB hpF₁
    obtain ⟨h₂, h₂B, -⟩ := hmeet hB hF₂ hpB hpF₂
    refine ⟨h₁, h₂, ?_⟩
    have hne := hpoint h₁.1.1 h₂.1.1 h₁.2
    exact (eq_join hK hA h₁.1.2 h₂.1.2 hne hB h₁B h₂B).symm
  · have hne := hpoint hy₁.1.1 hy₂.1.1 hy₁.2
    obtain ⟨hG, h₁G, h₂G⟩ := join_spec hK hA hy₁.1.2 hy₂.1.2 hne
    have hpG : p ∉ (join K y₁ y₂ : Set V) := by
      intro hpG
      have := LineAxioms.eq_of_mem hA hG hF₁ (Ne.symm hy₁.2) hpG hpF₁ h₁G hy₁.1.1
      exact hy₂.2 (by
        have : y₂ ∈ F₁ ∩ F₂ := ⟨this ▸ h₂G, hy₂.1.1⟩
        rw [hF] at this; exact this)
    refine ⟨hG, hpG, h₁G, h₂G, ?_, ?_⟩
    · obtain ⟨-, -, hint⟩ := hmeet hG hF₁ hpG hpF₁
      have : y₁ ∈ (join K y₁ y₂ : Set V) ∩ F₁ := ⟨h₁G, hy₁.1.1⟩
      rw [hint] at this; exact this.symm
    · obtain ⟨-, -, hint⟩ := hmeet hG hF₂ hpG hpF₂
      have : y₂ ∈ (join K y₁ y₂ : Set V) ∩ F₂ := ⟨h₂G, hy₂.1.1⟩
      rw [hint] at this; exact this.symm

omit hcv in
/-- Extreme points of `K` on a line face of affine dimension `d + 1`: `d + 2` of them are affinely
independent. -/
theorem exists_affineIndependent_lineFace {d : ℕ} {B : Set V} (hB : IsLineFace K B)
    (hBd : finrank ℝ (vectorSpan ℝ B) = d + 1) :
    ∃ z : Fin (d + 2) → V, AffineIndependent ℝ z ∧ ∀ i, z i ∈ B ∩ K.extremePoints ℝ := by
  classical
  set S := B ∩ K.extremePoints ℝ with hSdef
  have hS : vectorSpan ℝ S = vectorSpan ℝ B := by
    have h1 : convexHull ℝ (B ∩ K.extremePoints ℝ) = B := lf_convexHull_eq hB hK
    rw [← direction_affineSpan, ← direction_affineSpan, ← affineSpan_convexHull, h1]
  obtain ⟨t, htS, hspan, hind⟩ := exists_affineIndependent ℝ V S
  have hfin : t.Finite := (finiteDimensional_iff_setFinite ℝ hind).mp inferInstance
  have := hfin.fintype
  have hvt : vectorSpan ℝ (range ((↑) : t → V)) = vectorSpan ℝ B := by
    rw [Subtype.range_coe, ← direction_affineSpan, hspan, direction_affineSpan, hS]
  have hne : Nonempty t := by
    obtain ⟨a, b, c, ha, -, -, haB, -⟩ := hP.2.2.2.1 B hB
    by_contra h
    rw [not_nonempty_iff, isEmpty_coe_sort] at h
    have hbot : affineSpan ℝ S = ⊥ := by rw [← hspan, h, AffineSubspace.span_empty]
    rw [affineSpan_eq_bot] at hbot
    have : a ∈ S := ⟨haB, ha⟩
    rw [hbot] at this
    exact this
  have hc := hind.finrank_vectorSpan_add_one
  rw [hvt, hBd] at hc
  let e : Fin (d + 2) ≃ t := (Fintype.equivFinOfCardEq hc.symm).symm
  exact ⟨fun i => (e i : V), hind.comp_embedding e.toEmbedding, fun i => htS (e i).2⟩

end Setup

/-- The perspectivity of a fixed extreme point onto a moving line face missing the centre is
continuous in the line face. -/
theorem persp_continuousOn_line (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) {p x : V}
    (hp : p ∈ K.extremePoints ℝ) (hx : x ∈ K.extremePoints ℝ) (hxp : x ≠ p) :
    ContinuousOn (fun C : NonemptyCompacts V => persp K p (C : Set V) x)
      {C | IsLineFace K (C : Set V) ∧ p ∉ (C : Set V)} := by
  obtain ⟨hG, hpG, -⟩ := join_spec hK hP.lineAxioms hp hx hxp.symm
  exact meet_comp hK hcv hP (g₁ := fun _ => join K p x) (g₂ := id) continuousOn_const
    continuousOn_id (fun C hC => ⟨hG, hC.1, fun e => hC.2 (e ▸ hpG)⟩)

/-- `σ`, `τ` are mutually inverse maps between `S \ {p}` and `ℝ^k`, continuous there. -/
def IsPunctChart (S : Set V) (p : V) {k : ℕ} (σ : V → EuclideanSpace ℝ (Fin k))
    (τ : EuclideanSpace ℝ (Fin k) → V) : Prop :=
  ContinuousOn σ (S \ {p}) ∧ Continuous τ ∧ (∀ u, τ u ∈ S \ {p}) ∧ (∀ u, σ (τ u) = u) ∧
    ∀ x ∈ S \ {p}, τ (σ x) = x

/-! ### The two charts -/

section Charts

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {d : ℕ} (hd : ∀ L, IsLineFace K L → finrank ℝ (vectorSpan ℝ L) = d + 1)
  {p : V} (hp : p ∈ K.extremePoints ℝ) {F₁ F₂ : Set V} (hF₁ : IsLineFace K F₁)
  (hF₂ : IsLineFace K F₂) (hF : F₁ ∩ F₂ = {p})
  {B₀ : Set V} (hB₀ : IsLineFace K B₀) (hpB₀ : p ∉ B₀)
  {z : Fin (d + 2) → V} (hzB : ∀ i, z i ∈ B₀ ∩ K.extremePoints ℝ)
  {P : V →ₗ[ℝ] (Fin (d + 1) → ℝ)} (hPz : AffineIndependent ℝ (P ∘ z))
  {σ₁ σ₂ : V → EuclideanSpace ℝ (Fin d)} {τ₁ τ₂ : EuclideanSpace ℝ (Fin d) → V}
  (h₁ : IsPunctChart (F₁ ∩ K.extremePoints ℝ) p σ₁ τ₁)
  (h₂ : IsPunctChart (F₂ ∩ K.extremePoints ℝ) p σ₂ τ₂)
  {n : ℕ} {σK : V → EuclideanSpace ℝ (Fin n)} {τK : EuclideanSpace ℝ (Fin n) → V}
  (hKc : IsPunctChart (intrinsicFrontier ℝ K) p σK τK)

include hcv hB₀ hzB hPz in
/-- The barycentre of the chosen simplex on `B₀` lies on `B₀` and is not an extreme point. -/
theorem barycentre_spec : ∑ i, (1 / ((d : ℝ) + 2)) • z i ∈ B₀ ∧
    ∑ i, (1 / ((d : ℝ) + 2)) • z i ∉ K.extremePoints ℝ := by
  have hpos : (0 : ℝ) < 1 / ((d : ℝ) + 2) := by positivity
  have hsum : ∑ _i : Fin (d + 2), (1 / ((d : ℝ) + 2)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hz01 : z 0 ≠ z 1 := by
    intro h
    have := hPz.injective (a₁ := 0) (a₂ := 1) (by simp [Function.comp, h])
    exact absurd this (by simp)
  refine ⟨(lf_convex hB₀).sum_mem (fun _ _ => hpos.le) hsum (fun i _ => (hzB i).1), ?_⟩
  exact not_mem_extremePoints_of_sum hcv (fun i => lf_subset hB₀ (hzB i).1) (fun _ => hpos) hsum
    hz01

include hK hcv hP hp hF₁ hF₂ hF hB₀ hpB₀ hzB hPz h₁ h₂ hKc in
/-- **First chart.** The barycentric parametrization of points of line faces near `B₀`: a
continuous injection of a nonempty open subset of `ℝ^d × ℝ^d × ℝ^{d+1}` into the punctured
relative boundary of `K`, hence `3d + 1 ≤ dim K - 1`. -/
theorem dimB : d + d + (d + 1) ≤ n := by
  classical
  have hA := hP.lineAxioms
  obtain ⟨-, hτ₁, hτ₁m, hστ₁, hτσ₁⟩ := h₁
  obtain ⟨-, hτ₂, hτ₂m, hστ₂, hτσ₂⟩ := h₂
  obtain ⟨hσK, -, -, -, hτσK⟩ := hKc
  have hBPC := boundaryProductChart hK hP hF₁ hF₂ hF
  have hpF₁ : p ∈ F₁ := (hF.symm ▸ mem_singleton p : p ∈ F₁ ∩ F₂).1
  have hzp : ∀ i, z i ≠ p := fun i h => hpB₀ (h ▸ (hzB i).1)
  let E := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (Fin (d + 1) → ℝ)
  let Bu : E → NonemptyCompacts V := fun u => join K (τ₁ u.1.1) (τ₂ u.1.2)
  have hBu : ∀ u, IsLineFace K (Bu u : Set V) ∧ p ∉ (Bu u : Set V) ∧
      τ₁ u.1.1 ∈ (Bu u : Set V) := fun u =>
    let h := hBPC.2 _ (hτ₁m u.1.1) _ (hτ₂m u.1.2)
    ⟨h.1, h.2.1, h.2.2.1⟩
  have hne12 : ∀ u : E, τ₁ u.1.1 ≠ τ₂ u.1.2 := by
    intro u e
    have : τ₁ u.1.1 ∈ F₁ ∩ F₂ := ⟨(hτ₁m _).1.1, e ▸ (hτ₂m _).1.1⟩
    rw [hF] at this
    exact (hτ₁m _).2 this
  have hBuc : Continuous Bu :=
    (joinContinuous hK hcv hA).comp_continuous
      ((hτ₁.comp (continuous_fst.comp continuous_fst)).prodMk
        (hτ₂.comp (continuous_snd.comp continuous_fst)))
      (fun u => ⟨(hτ₁m _).1.2, (hτ₂m _).1.2, hne12 u⟩)
  let w : E → Fin (d + 2) → V := fun u i => persp K p (Bu u : Set V) (z i)
  have hwc : Continuous w := continuous_pi fun i =>
    (persp_continuousOn_line hK hcv hP hp (hzB i).2 (hzp i)).comp_continuous hBuc
      (fun u => ⟨(hBu u).1, (hBu u).2.1⟩)
  have hwB : ∀ u i, w u i ∈ (Bu u : Set V) := fun u i =>
    (persp_spec hK hP hp (hBu u).1 (hBu u).2.1 (hzB i).2 (hzp i)).1.1
  let lam : (Fin (d + 1) → ℝ) → Fin (d + 2) → ℝ := fun μ => Fin.cons (1 - ∑ j, μ j) μ
  have hlam_sum : ∀ μ, ∑ i, lam μ i = 1 := fun μ => by simp [lam, Fin.sum_cons]
  have hlamc : ∀ i, Continuous fun μ : Fin (d + 1) → ℝ => lam μ i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [lam, Fin.cons_zero]; fun_prop
    · simp only [lam, Fin.cons_succ]; fun_prop
  let Ψ : E → V := fun u => ∑ i, lam u.2 i • w u i
  have hΨc : Continuous Ψ := continuous_finsetSum _ fun i _ =>
    ((hlamc i).comp continuous_snd).smul ((continuous_apply i).comp hwc)
  have hPw : Continuous fun u => P ∘ w u := continuous_pi fun i =>
    (LinearMap.continuous_of_finiteDimensional P).comp ((continuous_apply i).comp hwc)
  let O : Set E := {u | AffineIndependent ℝ (P ∘ w u)} ∩
    ((fun u : E => u.2) ⁻¹' (univ.pi fun _ => Ioi 0)) ∩ {u | ∑ j, u.2 j < 1}
  have hOopen : IsOpen O :=
    ((isOpen_setOfPred_affineIndependent (𝕜 := ℝ)).preimage hPw).inter
      (continuous_snd.isOpen_preimage _ (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)) |>.inter
      (isOpen_lt (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd)
        continuous_const)
  have hlampos : ∀ u ∈ O, ∀ i, 0 < lam u.2 i := by
    intro u hu i
    refine Fin.cases ?_ (fun j => ?_) i
    · have : ∑ j, u.2 j < 1 := hu.2
      simp only [lam, Fin.cons_zero]; linarith
    · simp only [lam, Fin.cons_succ]; exact hu.1.2 j (mem_univ j)
  have hΨB : ∀ u ∈ O, Ψ u ∈ (Bu u : Set V) := fun u hu =>
    (lf_convex (hBu u).1).sum_mem (fun i _ => (hlampos u hu i).le) (hlam_sum _)
      (fun i _ => hwB u i)
  have hΨm : ∀ u ∈ O, Ψ u ∈ intrinsicFrontier ℝ K \ {p} := fun u hu =>
    ⟨lf_subset_intrinsicFrontier (hBu u).1 (hΨB u hu), fun h => (hBu u).2.1 (h ▸ hΨB u hu)⟩
  -- nonemptiness
  obtain ⟨hm₁, hm₂, hjoin⟩ := hBPC.1 B₀ hB₀ hpB₀
  let u₀ : E := ((σ₁ (meet B₀ F₁), σ₂ (meet B₀ F₂)), fun _ => 1 / ((d : ℝ) + 2))
  have hBu₀ : (Bu u₀ : Set V) = B₀ := by
    show (join K (τ₁ (σ₁ (meet B₀ F₁))) (τ₂ (σ₂ (meet B₀ F₂))) : Set V) = B₀
    rw [hτσ₁ _ hm₁, hτσ₂ _ hm₂, hjoin]
  have hu₀ : u₀ ∈ O := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : w u₀ = z := by
        funext i
        show persp K p (Bu u₀ : Set V) (z i) = z i
        rw [hBu₀]
        exact persp_self hK hP hp hB₀ hpB₀ (hzB i)
      show AffineIndependent ℝ (P ∘ w u₀)
      rw [this]; exact hPz
    · intro j _
      show (0 : ℝ) < 1 / ((d : ℝ) + 2)
      positivity
    · show ∑ _j : Fin (d + 1), (1 / ((d : ℝ) + 2)) < 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
  -- injectivity of `Ψ` on `O`
  have hΨinj : InjOn Ψ O := by
    intro u hu v hv huv
    have hAIu : AffineIndependent ℝ (w u) := AffineIndependent.of_comp P.toAffineMap hu.1.1
    have hw01 : w u 0 ≠ w u 1 := fun h => absurd (hAIu.injective h) (by simp)
    have hxM : Ψ u ∉ K.extremePoints ℝ :=
      not_mem_extremePoints_of_sum hcv (fun i => lf_subset (hBu u).1 (hwB u i))
        (hlampos u hu) (hlam_sum _) hw01
    obtain ⟨-, -, huniq⟩ := containingLine_spec hK hcv hA (hΨm u hu).1 hxM
    have hBuv : (Bu u : Set V) = Bu v := by
      rw [huniq _ (hBu u).1 (hΨB u hu), huniq _ (hBu v).1 (huv ▸ hΨB v hv)]
    -- the first coordinates agree
    have hcoord : ∀ {F : Set V}, IsLineFace K F → p ∈ F → ∀ {a b : V}, a ∈ (Bu u : Set V) ∩ F →
        b ∈ (Bu u : Set V) ∩ F → a = b := by
      intro F hF' hpF a b ha hb
      have hne : (Bu u : Set V) ≠ F := fun h => (hBu u).2.1 (h ▸ hpF)
      obtain ⟨hint, -⟩ := meet_spec hA (hBu u).1 hF' hne
      rw [hint] at ha hb
      exact ha.trans hb.symm
    have hpF₂ : p ∈ F₂ := (hF.symm ▸ mem_singleton p : p ∈ F₁ ∩ F₂).2
    have h1 : u.1.1 = v.1.1 := by
      rw [← hστ₁ u.1.1, ← hστ₁ v.1.1, hcoord hF₁ hpF₁ ⟨(hBu u).2.2, (hτ₁m _).1.1⟩
        ⟨hBuv ▸ (hBu v).2.2, (hτ₁m _).1.1⟩]
    have h2 : u.1.2 = v.1.2 := by
      have hu2 := (hBPC.2 _ (hτ₁m u.1.1) _ (hτ₂m u.1.2)).2.2.2.1
      have hv2 := (hBPC.2 _ (hτ₁m v.1.1) _ (hτ₂m v.1.2)).2.2.2.1
      rw [← hστ₂ u.1.2, ← hστ₂ v.1.2, hcoord hF₂ hpF₂ ⟨hu2, (hτ₂m _).1.1⟩
        ⟨hBuv ▸ hv2, (hτ₂m _).1.1⟩]
    have hfst : u.1 = v.1 := Prod.ext h1 h2
    have hw : w u = w v := by
      funext i
      show persp K p (Bu u : Set V) (z i) = persp K p (Bu v : Set V) (z i)
      rw [hBuv]
    have hlam : lam u.2 = lam v.2 := by
      refine eq_of_affineIndependent_sum hAIu (hlam_sum _) (hlam_sum _) ?_
      have : Ψ u = Ψ v := huv
      simp only [Ψ] at this
      rw [this, hw]
    have hsnd : u.2 = v.2 := by
      funext j
      have := congrFun hlam j.succ
      simpa [lam] using this
    exact Prod.ext hfst hsnd
  -- the chart
  have hcont : ContinuousOn (fun u => σK (Ψ u)) O :=
    hσK.comp hΨc.continuousOn (fun u hu => hΨm u hu)
  have hinj : InjOn (fun u => σK (Ψ u)) O := by
    intro u hu v hv huv
    apply hΨinj hu hv
    rw [← hτσK _ (hΨm u hu), ← hτσK _ (hΨm v hv)]
    exact congrArg τK huv
  have hle := ProjectiveFaces.Topology.chartDimLe hOopen ⟨u₀, hu₀⟩ hcont hinj
  simpa [E, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun] using hle

include hK hcv hP hd hp hF₁ hF₂ hF hB₀ hpB₀ hzB hPz h₁ h₂ hKc in
/-- **Second chart.** The map `x ↦ (B ∩ F₁, B ∩ F₂, P x)`, for `B` the line face through a
nonextreme boundary point `x`, is a continuous injection on a nonempty relatively open part of the
punctured relative boundary of `K`, hence `dim K - 1 ≤ 3d + 1`. -/
theorem dimA : n ≤ d + d + (d + 1) := by
  classical
  have hA := hP.lineAxioms
  obtain ⟨hσ₁, -, hτ₁m, -, hτσ₁⟩ := h₁
  obtain ⟨hσ₂, -, hτ₂m, -, hτσ₂⟩ := h₂
  obtain ⟨-, hτK, hτKm, hστK, hτσK⟩ := hKc
  have hBPC := boundaryProductChart hK hP hF₁ hF₂ hF
  have hpF₁ : p ∈ F₁ := (hF.symm ▸ mem_singleton p : p ∈ F₁ ∩ F₂).1
  have hpF₂ : p ∈ F₂ := (hF.symm ▸ mem_singleton p : p ∈ F₁ ∩ F₂).2
  have hzp : ∀ i, z i ≠ p := fun i h => hpB₀ (h ▸ (hzB i).1)
  set D := intrinsicFrontier ℝ K \ K.extremePoints ℝ with hDdef
  have hcl : ContinuousOn (containingLine K) D := containingLineContinuous hK hcv hA
  have hspec : ∀ x ∈ D, IsLineFace K (containingLine K x : Set V) ∧
      x ∈ (containingLine K x : Set V) ∧
      ∀ L, IsLineFace K L → x ∈ L → L = containingLine K x :=
    fun x hx => containingLine_spec hK hcv hA hx.1 hx.2
  -- lines missing `p`
  obtain ⟨W₁, hW₁o, hW₁⟩ := continuousOn_iff'.mp hcl
    {C : NonemptyCompacts V | (C : Set V) ⊆ {p}ᶜ}
    (NonemptyCompacts.isOpen_subsets_of_isOpen isOpen_compl_singleton)
  set D₁ := W₁ ∩ D with hD₁def
  have hD₁p : ∀ x ∈ D₁, p ∉ (containingLine K x : Set V) := by
    intro x hx hpx
    have : x ∈ containingLine K ⁻¹' {C : NonemptyCompacts V | (C : Set V) ⊆ {p}ᶜ} ∩ D := by
      rw [hW₁]; exact hx
    exact this.1 hpx rfl
  have hD₁mem : ∀ x ∈ D, p ∉ (containingLine K x : Set V) → x ∈ D₁ := by
    intro x hx hpx
    have : x ∈ containingLine K ⁻¹' {C : NonemptyCompacts V | (C : Set V) ⊆ {p}ᶜ} ∩ D :=
      ⟨fun y hy (hyp : y = p) => hpx (hyp ▸ hy), hx⟩
    rw [hW₁] at this
    exact this
  have hD₁line : MapsTo (containingLine K) D₁
      {C : NonemptyCompacts V | IsLineFace K (C : Set V) ∧ p ∉ (C : Set V)} :=
    fun x hx => ⟨(hspec x hx.2).1, hD₁p x hx⟩
  have hclD₁ : ContinuousOn (containingLine K) D₁ := hcl.mono inter_subset_right
  -- the moved simplex and the open condition
  let Θ : V → Fin (d + 2) → (Fin (d + 1) → ℝ) := fun x =>
    P ∘ fun i => persp K p (containingLine K x : Set V) (z i)
  have hΘc : ContinuousOn Θ D₁ := continuousOn_pi.mpr fun i =>
    (LinearMap.continuous_of_finiteDimensional P).comp_continuousOn
      ((persp_continuousOn_line hK hcv hP hp (hzB i).2 (hzp i)).comp hclD₁ hD₁line)
  obtain ⟨W₂, hW₂o, hW₂⟩ := continuousOn_iff'.mp hΘc
    {f : Fin (d + 2) → (Fin (d + 1) → ℝ) | AffineIndependent ℝ f}
    (isOpen_setOfPred_affineIndependent (𝕜 := ℝ))
  have hW₂mem : ∀ x ∈ D₁, x ∈ W₂ → AffineIndependent ℝ (Θ x) := by
    intro x hx hxW
    have : x ∈ Θ ⁻¹' {f | AffineIndependent ℝ f} ∩ D₁ := by rw [hW₂]; exact ⟨hxW, hx⟩
    exact this.1
  let W : Set V := (K.extremePoints ℝ)ᶜ ∩ W₁ ∩ W₂
  have hWo : IsOpen W :=
    ((compactExt hK hcv hA).1.isOpen_compl.inter hW₁o).inter hW₂o
  let O : Set (EuclideanSpace ℝ (Fin n)) := τK ⁻¹' W
  have hOo : IsOpen O := hτK.isOpen_preimage _ hWo
  have hOD₁ : ∀ u ∈ O, τK u ∈ D₁ := fun u hu =>
    ⟨hu.1.2, (hτKm u).1, hu.1.1⟩
  have hOΘ : ∀ u ∈ O, AffineIndependent ℝ (Θ (τK u)) := fun u hu =>
    hW₂mem _ (hOD₁ u hu) hu.2
  -- the coordinates
  have hm : ∀ {F : Set V}, IsLineFace K F → p ∈ F → ∀ x ∈ D₁,
      meet (containingLine K x : Set V) F ∈ (F ∩ K.extremePoints ℝ) \ {p} ∧
      meet (containingLine K x : Set V) F ∈ (containingLine K x : Set V) := by
    intro F hF' hpF x hx
    have hne : (containingLine K x : Set V) ≠ F := fun h => hD₁p x hx (h ▸ hpF)
    obtain ⟨hint, hmM⟩ := meet_spec hA (hspec x hx.2).1 hF' hne
    have hmem : meet (containingLine K x : Set V) F ∈ (containingLine K x : Set V) ∩ F := by
      rw [hint]; rfl
    exact ⟨⟨⟨hmem.2, hmM⟩, fun h => hD₁p x hx (h ▸ hmem.1)⟩, hmem.1⟩
  have hmc : ∀ {F : Set V}, IsLineFace K F → p ∈ F →
      ContinuousOn (fun x => meet (containingLine K x : Set V) F) D₁ := by
    intro F hF' hpF
    refine (meet_comp hK hcv hP (g₂ := fun _ => lf_toNC hF' hK) hclD₁ continuousOn_const
      (fun x hx => ⟨(hspec x hx.2).1, by simpa using hF', ?_⟩)).congr ?_
    · intro h
      apply hD₁p x hx
      have : (containingLine K x : Set V) = F := by simpa using h
      rw [this]; exact hpF
    · intro x _
      simp
  let g : V → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (Fin (d + 1) → ℝ) :=
    fun x => ((σ₁ (meet (containingLine K x : Set V) F₁),
      σ₂ (meet (containingLine K x : Set V) F₂)), P x)
  have hgc : ContinuousOn g D₁ :=
    ((hσ₁.comp (hmc hF₁ hpF₁) (fun x hx => (hm hF₁ hpF₁ x hx).1)).prodMk
      (hσ₂.comp (hmc hF₂ hpF₂) (fun x hx => (hm hF₂ hpF₂ x hx).1))).prodMk
      (LinearMap.continuous_of_finiteDimensional P).continuousOn
  have hcont : ContinuousOn (fun u => g (τK u)) O := hgc.comp hτK.continuousOn hOD₁
  have hinj : InjOn (fun u => g (τK u)) O := by
    intro u hu v hv huv
    set x := τK u
    set y := τK v
    have hx := hOD₁ u hu
    have hy := hOD₁ v hv
    simp only [g, Prod.mk.injEq] at huv
    obtain ⟨⟨e₁, e₂⟩, e₃⟩ := huv
    have m₁ : meet (containingLine K x : Set V) F₁ = meet (containingLine K y : Set V) F₁ := by
      rw [← hτσ₁ _ (hm hF₁ hpF₁ x hx).1, ← hτσ₁ _ (hm hF₁ hpF₁ y hy).1, e₁]
    have m₂ : meet (containingLine K x : Set V) F₂ = meet (containingLine K y : Set V) F₂ := by
      rw [← hτσ₂ _ (hm hF₂ hpF₂ x hx).1, ← hτσ₂ _ (hm hF₂ hpF₂ y hy).1, e₂]
    have hne : meet (containingLine K x : Set V) F₁ ≠ meet (containingLine K x : Set V) F₂ := by
      intro e
      have h₁' := (hm hF₁ hpF₁ x hx).1
      have h₂' := (hm hF₂ hpF₂ x hx).1
      have : meet (containingLine K x : Set V) F₁ ∈ F₁ ∩ F₂ := ⟨h₁'.1.1, e ▸ h₂'.1.1⟩
      rw [hF] at this
      exact h₁'.2 this
    have hLL : (containingLine K x : Set V) = containingLine K y :=
      LineAxioms.eq_of_mem hA (hspec x hx.2).1 (hspec y hy.2).1 hne
        (hm hF₁ hpF₁ x hx).2 (m₁ ▸ (hm hF₁ hpF₁ y hy).2)
        (hm hF₂ hpF₂ x hx).2 (m₂ ▸ (hm hF₂ hpF₂ y hy).2)
    have hxy : x - y = 0 := by
      refine eq_zero_of_affineIndependent_comp (hd _ (hspec x hx.2).1) P
        (w := fun i => persp K p (containingLine K x : Set V) (z i)) ?_ (hOΘ u hu) ?_ ?_
      · intro i
        exact (persp_spec hK hP hp (hspec x hx.2).1 (hD₁p x hx) (hzB i).2 (hzp i)).1.1
      · exact vsub_mem_vectorSpan ℝ (hspec x hx.2).2.1 (hLL ▸ (hspec y hy.2).2.1)
      · rw [map_sub, e₃, sub_self]
    have : x = y := sub_eq_zero.mp hxy
    rw [← hστK u, ← hστK v]
    exact congrArg σK this
  -- nonemptiness
  obtain ⟨hbB, hbM⟩ := barycentre_spec hcv hB₀ hzB hPz
  set b := ∑ i, (1 / ((d : ℝ) + 2)) • z i
  have hbF : b ∈ intrinsicFrontier ℝ K := lf_subset_intrinsicFrontier hB₀ hbB
  have hbD : b ∈ D := ⟨hbF, hbM⟩
  have hbL : (containingLine K b : Set V) = B₀ := ((hspec b hbD).2.2 B₀ hB₀ hbB).symm
  have hbD₁ : b ∈ D₁ := hD₁mem b hbD (by rw [hbL]; exact hpB₀)
  have hbΘ : Θ b = P ∘ z := by
    funext i
    show P (persp K p (containingLine K b : Set V) (z i)) = P (z i)
    rw [hbL, persp_self hK hP hp hB₀ hpB₀ (hzB i)]
  have hbW₂ : b ∈ W₂ := by
    have : b ∈ Θ ⁻¹' {f | AffineIndependent ℝ f} ∩ D₁ := ⟨by
      show AffineIndependent ℝ (Θ b)
      rw [hbΘ]; exact hPz, hbD₁⟩
    rw [hW₂] at this
    exact this.1
  have hbp : b ∈ intrinsicFrontier ℝ K \ {p} := ⟨hbF, fun h => hpB₀ (h ▸ hbB)⟩
  have hu₀ : σK b ∈ O := by
    show τK (σK b) ∈ W
    rw [hτσK b hbp]
    exact ⟨⟨hbM, hbD₁.1⟩, hbW₂⟩
  have hle := ProjectiveFaces.Topology.chartDimLe hOo ⟨_, hu₀⟩ hcont hinj
  simpa [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun] using hle

end Charts

/-- **Dimension of a projective plane of faces.** All line faces have one affine dimension
`d + 1` with `d ≥ 1`, and `dim K = 3d + 2`. -/
theorem finrank_eq_three_mul_add_two (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) :
    ∃ d : ℕ, 1 ≤ d ∧ (∀ L, IsLineFace K L → finrank ℝ (vectorSpan ℝ L) = d + 1) ∧
      finrank ℝ (vectorSpan ℝ K) = 3 * d + 2 := by
  have hA := hP.lineAxioms
  obtain ⟨d, hd1, hd⟩ := commonLineDim hK hcv hP
  refine ⟨d, hd1, hd, ?_⟩
  obtain ⟨p, hp, F₁, F₂, hF₁, hF₂, hF, ⟨x₁, hx₁, hx₁p⟩, ⟨x₂, hx₂, hx₂p⟩⟩ := exists_config hP
  have hBPC := boundaryProductChart hK hP hF₁ hF₂ hF
  obtain ⟨hB₀, hpB₀, -⟩ := hBPC.2 x₁ ⟨hx₁, hx₁p⟩ x₂ ⟨hx₂, hx₂p⟩
  obtain ⟨z, hz, hzB⟩ := exists_affineIndependent_lineFace hK hP hB₀ (hd _ hB₀)
  obtain ⟨P, hPz⟩ := exists_proj (hd _ hB₀) hz (fun i => (hzB i).1)
  have hpF₁ : p ∈ F₁ ∩ K.extremePoints ℝ := ⟨(hF.symm ▸ mem_singleton p : p ∈ F₁ ∩ F₂).1, hp⟩
  have hpF₂ : p ∈ F₂ ∩ K.extremePoints ℝ := ⟨(hF.symm ▸ mem_singleton p : p ∈ F₁ ∩ F₂).2, hp⟩
  obtain ⟨e₁⟩ := lineSphere hK hF₁
  rw [hd _ hF₁, (lineFace_frontier hK hcv hP hF₁).1] at e₁
  obtain ⟨e₂⟩ := lineSphere hK hF₂
  rw [hd _ hF₂, (lineFace_frontier hK hcv hP hF₂).1] at e₂
  obtain ⟨σ₁, τ₁, h₁⟩ := puncturedChart e₁ hpF₁
  obtain ⟨σ₂, τ₂, h₂⟩ := puncturedChart e₂ hpF₂
  obtain ⟨eK⟩ := ProjectiveFaces.Topology.relativeSphere hK hcv
  rw [direction_affineSpan] at eK
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ (vectorSpan ℝ K) = n + 1 :=
    ⟨_, (Nat.sub_add_cancel (LineAxioms.one_le_finrank hA)).symm⟩
  rw [hn] at eK
  have hpK : p ∈ intrinsicFrontier ℝ K := lf_subset_intrinsicFrontier hF₁ hpF₁.1
  obtain ⟨σK, τK, hKc⟩ := puncturedChart eK hpK
  have hB := dimB hK hcv hP hp hF₁ hF₂ hF hB₀ hpB₀ hzB hPz h₁ h₂ hKc
  have hA' := dimA hK hcv hP hd hp hF₁ hF₂ hF hB₀ hpB₀ hzB hPz h₁ h₂ hKc
  omega
