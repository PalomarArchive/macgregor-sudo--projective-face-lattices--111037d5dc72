module

public import ProjectiveFaces.PlaneMap
public import ProjectiveFaces.Peaks
public import ProjectiveFaces.PlaneTopology

/-!
# Theorem 4.7: a projective plane of faces is a state body of order three

Let `K` be a compact convex set whose faces form a projective plane. For a triangle on which the
height `η(t, x) = t` is the sum of the three vertex coordinates (Lemma 4.6, `exists_traceTriangle`)
the cone equivalence of Theorem 4.5 takes the height to the trace, so it restricts to an affine
isomorphism of `K` onto `St₃(D)` (`affIsoOn_of_cone`). With Theorem 2.4 (`planeTopology`) this
gives `dim K = 3d + 2` and spheres `S^d` as the relative boundaries of the line faces, for the same
`d = dim D` (`planeState`).
-/

@[expose] public section

namespace ProjectiveFaces.Plane

open Set Module Metric
open ProjectiveFacesTargets (Coef Mat coef Herm PosCone htr Allowed St AffIsoOn)
open ProjectiveFaces.Herm ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Projection ProjectiveFaces.Triangle ProjectiveFaces.PlaneMap

theorem htr_upperMat (a : Fin 3 → ℝ) (w u v : Coef) : htr (upperMat a w u v) = a 0 + a 1 + a 2 := by
  simp [htr, upperMat, Fin.sum_univ_three]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- **From a cone equivalence to an affine isomorphism.** If a linear equivalence `Φ` of the lifted
span `E_K` onto `Herm₃(D)` maps the cone over a convex `K` exactly onto the positive cone and the
height to the trace, then `K` is affinely isomorphic to `St₃(D)`. -/
theorem affIsoOn_of_cone {d : ℕ} (hcv : Convex ℝ K) (Φ : spanLift K ≃ₗ[ℝ] hermSub 3 d)
    (hC : ∀ v : spanLift K, (v : ℝ × V) ∈ liftCone K ↔ (Φ v : Mat 3) ∈ PosCone 3 d)
    (htrΦ : ∀ v : spanLift K, htr (Φ v : Mat 3) = (v : ℝ × V).1) : AffIsoOn K (St 3 d) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (spanLift K)
  obtain ⟨q', hq'⟩ := Submodule.exists_isCompl (hermSub 3 d)
  let pr := Submodule.projectionOnto (spanLift K) q hq
  let pr' := Submodule.projectionOnto (hermSub 3 d) q' hq'
  let L : ℝ × V →ₗ[ℝ] Mat 3 := (hermSub 3 d).subtype ∘ₗ Φ.toLinearMap ∘ₗ pr
  let M : Mat 3 →ₗ[ℝ] V :=
    LinearMap.snd ℝ ℝ V ∘ₗ (spanLift K).subtype ∘ₗ Φ.symm.toLinearMap ∘ₗ pr'
  have hL : ∀ v : spanLift K, L v = Φ v := fun v => by
    show ((Φ (pr v) : hermSub 3 d) : Mat 3) = _
    rw [Submodule.projectionOnto_apply_left]
  have hM : ∀ A : hermSub 3 d, M A = (Φ.symm A : ℝ × V).2 := fun A => by
    show ((Φ.symm (pr' A) : spanLift K) : ℝ × V).2 = _
    rw [Submodule.projectionOnto_apply_left]
  have hmem : ∀ x ∈ K, liftPt x ∈ spanLift K := fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
  let f : V →ᵃ[ℝ] Mat 3 :=
    { toFun := fun x => L (liftPt x)
      linear := L ∘ₗ LinearMap.inr ℝ ℝ V
      map_vadd' := fun p v => by
        show L (liftPt (v + p)) = L (LinearMap.inr ℝ ℝ V v) + L (liftPt p)
        rw [← map_add]
        congr 1
        ext <;> simp [liftPt] }
  have hf : ∀ x (hx : x ∈ K), f x = Φ ⟨liftPt x, hmem x hx⟩ := fun x hx =>
    hL ⟨liftPt x, hmem x hx⟩
  -- every state comes from a point of `K`
  have hback : ∀ A ∈ St 3 d, ∃ x ∈ K, ∃ hA : A ∈ hermSub 3 d,
      (Φ.symm ⟨A, hA⟩ : ℝ × V) = liftPt x := by
    intro A ⟨hpos, htr1⟩
    have hA : A ∈ hermSub 3 d := hpos.1
    set w := Φ.symm ⟨A, hA⟩
    have hw : (Φ w : Mat 3) = A := by simp [w]
    have hwc : (w : ℝ × V) ∈ liftCone K := (hC w).2 (hw ▸ hpos)
    have hw1 : (w : ℝ × V).1 = 1 := by rw [← htrΦ w, hw, htr1]
    rcases (mem_liftCone hcv).1 hwc with h0 | ⟨t, ht, x, hx, hxe⟩
    · rw [h0] at hw1; simp at hw1
    · have ht1 : t = 1 := by rw [hxe] at hw1; simpa [liftPt] using hw1
      exact ⟨x, hx, hA, by rw [hxe, ht1, one_smul]⟩
  refine ⟨f, M.toAffineMap, fun x hx => ?_, fun A hA => ?_, fun x hx => ?_, fun A hA => ?_⟩
  · rw [hf x hx]
    exact ⟨(hC _).1 (liftPt_mem_liftCone hx), by rw [htrΦ]; rfl⟩
  · obtain ⟨x, hx, hA', hxe⟩ := hback A hA
    show M A ∈ K
    rw [show M A = M ((⟨A, hA'⟩ : hermSub 3 d) : Mat 3) from rfl, hM, hxe]
    exact hx
  · show M (f x) = x
    rw [hf x hx, hM, LinearEquiv.symm_apply_apply]
    rfl
  · obtain ⟨x, hx, hA', hxe⟩ := hback A hA
    show f (M A) = A
    have hMA : M A = x := by
      rw [show M A = M ((⟨A, hA'⟩ : hermSub 3 d) : Mat 3) from rfl, hM, hxe]
      rfl
    rw [hMA, hf x hx]
    have : (⟨liftPt x, hmem x hx⟩ : spanLift K) = Φ.symm ⟨A, hA'⟩ := Subtype.ext hxe.symm
    rw [this, LinearEquiv.apply_symm_apply]

/-- **Theorem 4.7.** A compact convex set `K` whose faces form a projective plane is affinely
isomorphic to the state body `St₃(D)` of Hermitian matrices of order three over `D = ℝ, ℂ, ℍ` or
`𝕆` (`d = dim D ∈ {1, 2, 4, 8}`); `dim K = 3d + 2`, and the relative boundary of every line face is
homeomorphic to the sphere `S^d`. -/
theorem planeState (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) :
    ∃ d : ℕ, Allowed 3 d ∧ AffIsoOn K (St 3 d) ∧ finrank ℝ (vectorSpan ℝ K) = 3 * d + 2 ∧
      ∀ L, IsLineFace K L →
        Nonempty (intrinsicFrontier ℝ L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨h, hh⟩ := exists_exposingFamily hcv
  obtain ⟨e, hT, htrT⟩ := ProjectiveFaces.Peaks.exists_traceTriangle hK hcv hP hh
  obtain ⟨d, hA, hdZ, F, S, T, Φ, -, -, -, hΦ, hC⟩ := triangleConeEquiv hK hcv hP hh hT
  obtain ⟨d', -, hd'K, hdim⟩ := finrank_sideSpace hK hcv hP hh hT
  obtain ⟨-, -, -, -, -, d'', -, hd''K, hLf⟩ :=
    ProjectiveFaces.PlaneTopology.planeTopology hK hcv hP
  have hdd : d = d' := hdZ.symm.trans (hdim 2)
  let tE := triangleEquiv hK hcv hP hh hT
  have htrΦ : ∀ v : spanLift K, htr (Φ v : Mat 3) = (v : ℝ × V).1 := by
    intro v
    have := hΦ (tE v).1 (tE v).2.1 (tE v).2.2.1 (tE v).2.2.2
    simp only [Prod.mk.eta] at this
    rw [show (triangleEquiv hK hcv hP hh hT).symm (tE v) = v from tE.symm_apply_apply v] at this
    rw [this, htr_upperMat, htrT _ v.2, Fin.sum_univ_three]
    rfl
  refine ⟨d, hA, affIsoOn_of_cone hcv Φ hC htrΦ, by rw [hdd]; exact hd'K, fun L hL => ?_⟩
  obtain rfl : d'' = d := by omega
  exact (hLf L hL).2.2

end ProjectiveFaces.Plane
