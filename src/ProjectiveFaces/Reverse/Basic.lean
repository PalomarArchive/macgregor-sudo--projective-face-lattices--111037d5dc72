module

public import ProjectiveFaces.Atlas
public import ProjectiveFaces.ModelFaces
public import ProjectiveFaces.SupportBase

/-!
# Affine copies of the order-three models: extreme points

Let `K ⊆ ℝ^N` have affine hull all of `ℝ^N` and be affinely isomorphic to `S₃(D)` through affine
maps `f : ℝ^N → Mat 3` and `g : Mat 3 → ℝ^N` (`Pres`). Because the hull of `K` is everything,
`g ∘ f` is the identity of `ℝ^N` and every `f x` is a Hermitian matrix of trace one. The extreme
points of `K` are the images under `g` of the trace-one idempotents, and form a compact connected
embedded smooth submanifold of dimension `2d`, charted through the pivot parametrizations of the
idempotents composed with `g`.

Reference: the paper's Lemma 2.7(iii) and the converse part of Theorem 6.1. For extreme points
under affine isomorphisms see R. T. Rockafellar, *Convex analysis*, Princeton 1970, §18.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Reverse

open ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.Spectral
    ProjectiveFaces.AnalyticContinuation
  ProjectiveFaces.Atlas ProjectiveFaces.ModelFaces Set

open scoped Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false

/-- An affine map with finite-dimensional source is smooth. -/
theorem contDiff_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E →ᵃ[ℝ] F)
    (j : WithTop ℕ∞) : ContDiff ℝ j φ := by
  rw [φ.decomp]
  exact (LinearMap.toContinuousLinearMap φ.linear).contDiff.add contDiff_const

/-- Extreme points pass through a pair of affine maps that are mutually inverse on two sets. -/
theorem extreme_transfer {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {A : Set E} {B : Set F} (φ : E →ᵃ[ℝ] F) (γ : F →ᵃ[ℝ] E) (hφ : MapsTo φ A B)
    (hγ : MapsTo γ B A) (hγφ : ∀ x ∈ A, γ (φ x) = x) (hφγ : ∀ y ∈ B, φ (γ y) = y) {x : E}
    (hx : x ∈ extremePoints ℝ A) : φ x ∈ extremePoints ℝ B := by
  rw [mem_extremePoints] at hx ⊢
  refine ⟨hφ hx.1, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hxy⟩ := hseg
  have h1 : x ∈ openSegment ℝ (γ y₁) (γ y₂) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [← hγφ x hx.1, ← hxy]
    exact (Convex.combo_affine_apply hab).symm
  obtain ⟨e1, e2⟩ := hx.2 _ (hγ hy₁) _ (hγ hy₂) h1
  exact ⟨by rw [← hφγ y₁ hy₁, e1], by rw [← hφγ y₂ hy₂, e2]⟩

/-- An affine isomorphism of `K ⊆ ℝ^N` with `S₃(D)`, as in `AffIsoOn`. -/
structure Pres (d N : ℕ) (K : Set (U N)) where
  f : U N →ᵃ[ℝ] Mat 3
  g : Mat 3 →ᵃ[ℝ] U N
  hf : MapsTo f K (St 3 d)
  hg : MapsTo g (St 3 d) K
  hgf : ∀ x ∈ K, g (f x) = x
  hfg : ∀ y ∈ St 3 d, f (g y) = y

theorem nonempty_pres {d N : ℕ} {K : Set (U N)} (hK : AffIsoOn K (St 3 d)) :
    Nonempty (Pres d N K) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := hK
  exact ⟨⟨f, g, hf, hg, hgf, hfg⟩⟩

variable {d N : ℕ} {K : Set (U N)}

namespace Pres

variable (Pf : Pres d N K)
include Pf

/-- With full affine hull, `g ∘ f` is the identity of `ℝ^N`. -/
theorem gf_all (hfull : affineSpan ℝ K = ⊤) (x : U N) : Pf.g (Pf.f x) = x := by
  have := AffineMap.ext_on (f := Pf.g.comp Pf.f) (g := AffineMap.id ℝ (U N)) hfull
    (fun y hy => Pf.hgf y hy)
  exact congrArg (fun φ : U N →ᵃ[ℝ] U N => φ x) this

/-- With full affine hull, every `f x` is Hermitian of trace one. -/
theorem f_herm (hfull : affineSpan ℝ K = ⊤) (x : U N) :
    Pf.f x ∈ Herm 3 d ∧ htr (Pf.f x) = 1 := by
  constructor
  · have := AffineMap.ext_on (f := ((hermSub 3 d).mkQ.toAffineMap).comp Pf.f)
      (g := AffineMap.const ℝ (U N) (0 : Mat 3 ⧸ hermSub 3 d)) hfull (fun y hy => by
        simp only [AffineMap.coe_comp, Function.comp_apply, LinearMap.coe_toAffineMap,
          Submodule.mkQ_apply, AffineMap.const_apply]
        exact (Submodule.Quotient.mk_eq_zero _).2 (Pf.hf hy).1.1)
    have h2 := congrArg (fun φ : U N →ᵃ[ℝ] (Mat 3 ⧸ hermSub 3 d) => φ x) this
    simp only [AffineMap.coe_comp, Function.comp_apply, LinearMap.coe_toAffineMap,
      Submodule.mkQ_apply, AffineMap.const_apply] at h2
    exact (Submodule.Quotient.mk_eq_zero _).1 h2
  · have := AffineMap.ext_on (f := ((htrL 3).toAffineMap).comp Pf.f)
      (g := AffineMap.const ℝ (U N) (1 : ℝ)) hfull (fun y hy => by
        simp only [AffineMap.coe_comp, Function.comp_apply, LinearMap.coe_toAffineMap,
          htrL_apply, AffineMap.const_apply]
        exact (Pf.hf hy).2)
    have h2 := congrArg (fun φ : U N →ᵃ[ℝ] ℝ => φ x) this
    simpa using h2

/-- The extreme points of `K` are the images of the trace-one idempotents. -/
theorem ext_eq (h : Allowed 3 d) (hfull : affineSpan ℝ K = ⊤) :
    extremePoints ℝ K = Pf.g '' Idem 3 d := by
  have hE : extremePoints ℝ (St 3 d) = Idem 3 d := (coneByIdempotents h).2.2.2.2.2
  ext x
  constructor
  · intro hx
    have := extreme_transfer Pf.f Pf.g Pf.hf Pf.hg Pf.hgf Pf.hfg hx
    rw [hE] at this
    exact ⟨Pf.f x, this, Pf.gf_all hfull x⟩
  · rintro ⟨P, hP, rfl⟩
    rw [← hE] at hP
    exact extreme_transfer Pf.g Pf.f Pf.hg Pf.hf Pf.hfg Pf.hgf hP

theorem continuous_g : Continuous Pf.g := AffineMap.continuous_of_finiteDimensional _

theorem continuous_f : Continuous Pf.f := AffineMap.continuous_of_finiteDimensional _

/-- The extreme points of `K` form an embedded `C^j` submanifold of dimension `2d`. -/
theorem embedded_ext (h : Allowed 3 d) (hfull : affineSpan ℝ K = ⊤) (j : WithTop ℕ∞)
    (hj : 1 ≤ j) : Embedded j (extremePoints ℝ K) (2 * d) := by
  obtain ⟨-, -, -, hcov, hk⟩ := Atlas.pivotAtlas h
  have pkg := allowedPackage h
  rw [Pf.ext_eq h hfull]
  rintro p ⟨P, hP, rfl⟩
  rw [hcov] at hP
  obtain ⟨k, hPk⟩ := mem_iUnion.1 hP
  obtain ⟨hfin, hrange, -, hpp, hinv, hleft⟩ := hk k
  rw [← hrange] at hPk
  obtain ⟨s, rfl⟩ := hPk
  have hmem : ∀ t : Param 3 d k, pivotParam k t ∈ Idem 3 d := fun t => by
    have : pivotParam k t ∈ chart 3 d k := hrange ▸ mem_range_self t
    exact this.1
  have hfin' : Module.finrank ℝ (Param 3 d k) = 2 * d := by rw [hfin]
  have := graphOfParam (X := U N) (E := Param 3 d k) hj hfin' (M := Pf.g '' Idem 3 d)
    (O := Pf.f ⁻¹' {x | 0 < (x k k).1.re}) (V := univ) (φ := fun t => Pf.g (pivotParam k t))
    (ψ := fun x => pivotInv (d := d) k (Pf.f x)) isOpen_univ
    ((isOpen_pivotOpen k).preimage Pf.continuous_f)
    ((contDiff_affine Pf.g j).comp (hpp j)).contDiffOn
    ((hinv j).comp (contDiff_affine Pf.f j).contDiffOn (fun x hx => hx))
    (fun t _ => by
      show 0 < (Pf.f (Pf.g (pivotParam k t)) k k).1.re
      rw [Pf.hfg _ (pkg.idem_subset_st (hmem t))]
      have : pivotParam k t ∈ chart 3 d k := hrange ▸ mem_range_self t
      exact this.2)
    (fun t _ => by
      show pivotInv k (Pf.f (Pf.g (pivotParam k t))) = t
      rw [Pf.hfg _ (pkg.idem_subset_st (hmem t)), hleft])
    (by
      ext x
      constructor
      · rintro ⟨⟨Q, hQ, rfl⟩, hQO⟩
        have hQO' : 0 < (Q k k).1.re := by
          have : 0 < (Pf.f (Pf.g Q) k k).1.re := hQO
          rwa [Pf.hfg _ (pkg.idem_subset_st hQ)] at this
        have : Q ∈ range (pivotParam (d := d) k) := hrange ▸ ⟨hQ, hQO'⟩
        obtain ⟨t, rfl⟩ := this
        exact ⟨t, mem_univ _, rfl⟩
      · rintro ⟨t, -, rfl⟩
        refine ⟨⟨pivotParam k t, hmem t, rfl⟩, ?_⟩
        show 0 < (Pf.f (Pf.g (pivotParam k t)) k k).1.re
        rw [Pf.hfg _ (pkg.idem_subset_st (hmem t))]
        have : pivotParam k t ∈ chart 3 d k := hrange ▸ mem_range_self t
        exact this.2) (mem_univ s)
  exact this

/-- The extreme points of `K` are compact and connected. -/
theorem ext_compact_connected (h : Allowed 3 d) (hfull : affineSpan ℝ K = ⊤) :
    IsCompact (extremePoints ℝ K) ∧ IsConnected (extremePoints ℝ K) := by
  obtain ⟨hc, hconn, -⟩ := Atlas.pivotAtlas h
  rw [Pf.ext_eq h hfull]
  exact ⟨hc.image Pf.continuous_g, hconn.image _ Pf.continuous_g.continuousOn⟩

end Pres

end ProjectiveFaces.Reverse
