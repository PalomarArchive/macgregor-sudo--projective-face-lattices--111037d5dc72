module

public import ProjectiveFaces.PlaneMap

/-!
# Theorem 4.5 in full: the algebra on `Z` and the cone of Hermitian matrices

For a triangle `e` of a compact convex body whose faces form a projective plane (the paper's
`e₁, e₂, e₃` are `e 0, e 1, e 2`; `X, Y, Z` are `sideSpace K h e 1, 0, 2`), Proposition 4.3
(`ProjectiveFaces.Norm.chartComposition`) gives the gauges `q_X, q_Y, q_Z`, positive definite
quadratic forms, and the bilinear map `μ : X × Y → Z` of the chart off `L₁₂`, with
`q_Z(μ(x, y)) = q_X(x) q_Y(y)`.

For unit vectors `x₀, y₀` put `S x = μ(x, y₀)` and `T y = μ(x₀, y)`. Both are isometries onto `Z`,
so `S x ∗ T y = μ(x, y)` is a product on all of `Z`, with unit `S x₀ = T y₀`. Hurwitz's theorem
gives an isometry `f` of `(Z, q_Z)` onto a copy `coef d` of `ℝ, ℂ, ℍ` or `𝕆` that carries this
product to the product of the algebra: `f(S x ∗ T y) = f(S x) f(T y)`. With `u = f(S x)`,
`v̄ = f(T y)`, `w = f(z)` the linear map
`(a, x, y, z) ↦ [[a₁, w, u], [w̄, a₂, v], [ū, v̄, a₃]]`
is a linear isomorphism of `E_K` onto the Hermitian matrices of order three over `coef d`
carrying the cone over `K` onto the positive cone (`triangleAlgebra`).

The passage from a composition of quadratic forms to a unital algebra by two unit vectors is
standard (Baez, *The octonions*, Bull. AMS 39 (2002), §2.4); Hurwitz's theorem is Hurwitz,
*Über die Composition der quadratischen Formen von beliebig vielen Variabeln* (1898).

The proof of the cone statement repeats the proof of
`ProjectiveFaces.PlaneMap.triangleConeEquiv` (same package, `PlaneMap/Main.lean`), keeping the
witnesses visible and the unit vectors arbitrary.
-/

@[expose] public section

namespace ProjectiveFaces.PlaneAlgebra

open Set Module
open ProjectiveFacesTargets (Coef Mat cmul cconj coef Herm PosCone Idem htr Allowed St)
open ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral ProjectiveFaces.Minors
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines ProjectiveFaces.Projection ProjectiveFaces.Triangle
open ProjectiveFaces.Charts ProjectiveFaces.Norm ProjectiveFaces.PlaneMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h)
include hK hcv hP hh

/-- Theorem 4.5 from the chart data of Proposition 4.3, for given unit vectors `x₀`, `y₀`. -/
theorem algebraOfCharts {e : Fin 3 → V} (hT : IsTriangle K e)
    (QX : QuadraticForm ℝ (sideSpace K h e 1)) (QY : QuadraticForm ℝ (sideSpace K h e 0))
    (QZ : QuadraticForm ℝ (sideSpace K h e 2))
    (μ : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 2)
    (hXp : QX.PosDef) (hYp : QY.PosDef) (hZp : QZ.PosDef)
    (hZ1 : ∀ z, ∃! σ, σ ∈ side K e 2 ∩ K.extremePoints ℝ ∧ σ ≠ e 0 ∧
        ∃ t : ℝ, 0 < t ∧ t • liftPt σ = QZ z • liftPt (e 0) + liftPt (e 1) + (z : ℝ × V))
    (hZ2 : ∀ σ ∈ side K e 2 ∩ K.extremePoints ℝ, σ ≠ e 0 →
        ∃! z : sideSpace K h e 2, ∃ t : ℝ, 0 < t ∧
          t • liftPt σ = QZ z • liftPt (e 0) + liftPt (e 1) + (z : ℝ × V))
    (hXY1 : ∀ x y, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 2 ∧ ∃ t : ℝ, 0 < t ∧
        t • liftPt p = QX x • liftPt (e 0) + QY y • liftPt (e 1) + liftPt (e 2) +
          (x : ℝ × V) + (y : ℝ × V) + (μ x y : ℝ × V))
    (hXY2 : ∀ p ∈ K.extremePoints ℝ, p ∉ side K e 2 →
        ∃! xy : sideSpace K h e 1 × sideSpace K h e 0, ∃ t : ℝ, 0 < t ∧
          t • liftPt p = QX xy.1 • liftPt (e 0) + QY xy.2 • liftPt (e 1) + liftPt (e 2) +
            (xy.1 : ℝ × V) + (xy.2 : ℝ × V) + (μ xy.1 xy.2 : ℝ × V))
    (hprod : ∀ x y, QZ (μ x y) = QX x * QY y)
    (x₀ : sideSpace K h e 1) (y₀ : sideSpace K h e 0) (hx₀ : QX x₀ = 1) (hy₀ : QY y₀ = 1) :
    ∃ d : ℕ, Allowed 3 d ∧ finrank ℝ (sideSpace K h e 2) = d ∧
    ∃ (F : sideSpace K h e 2 →ₗ[ℝ] Coef) (S : sideSpace K h e 1 ≃ₗ[ℝ] sideSpace K h e 2)
      (T : sideSpace K h e 0 ≃ₗ[ℝ] sideSpace K h e 2) (Φ : spanLift K ≃ₗ[ℝ] hermSub 3 d),
      (∀ x, S x = μ x y₀) ∧ (∀ y, T y = μ x₀ y) ∧
      (∀ x, QZ (S x) = QX x) ∧ (∀ y, QZ (T y) = QY y) ∧
      Function.Injective F ∧ range F = coef d ∧ (∀ z, csq (F z) = QZ z) ∧
      F (S x₀) = cone ∧
      (∀ x y, F (μ x y) = cmul (F (S x)) (F (T y))) ∧
      (∀ z z', F (μ (S.symm z) (T.symm z')) = cmul (F z) (F z')) ∧
      (∀ c x y z, (Φ ((triangleEquiv hK hcv hP hh hT).symm (c, x, y, z)) : Mat 3) =
        upperMat c (F z) (F (S x)) (cconj (F (T y)))) ∧
      ∀ v : spanLift K, (v : ℝ × V) ∈ liftCone K ↔ (Φ v : Mat 3) ∈ PosCone 3 d := by
  obtain ⟨d', hd'1, -, hdim⟩ := finrank_sideSpace hK hcv hP hh hT
  obtain ⟨d, hd, hdZ, F, hFi, hFr, hFq, hF1, hFm⟩ := compositionCoef QX QY QZ hXp hYp hZp
    (by rw [hdim, hdim]) (by rw [hdim, hdim]) (by rw [hdim]; omega) μ hprod x₀ y₀ hx₀ hy₀
  have hd1 : 1 ≤ d := by rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  have hA : Allowed 3 d := by
    rcases hd with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by norm_num, Or.inl rfl⟩
    · exact Or.inl ⟨by norm_num, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨by norm_num, Or.inr (Or.inr rfl)⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have pkg := allowedPackage hA
  have hcone : cone ∈ coef d := by simpa using smul_cone_mem_coef hd1 1
  -- the slot maps, composed with `F`
  set S : sideSpace K h e 1 →ₗ[ℝ] Coef := F ∘ₗ μ.flip y₀ with hSdef
  set T : sideSpace K h e 0 →ₗ[ℝ] Coef := F ∘ₗ μ x₀ with hTdef
  have hSa : ∀ x, S x = F (μ x y₀) := fun x => rfl
  have hTa : ∀ y, T y = F (μ x₀ y) := fun y => rfl
  have hSq : ∀ x, csq (S x) = QX x := fun x => by rw [hSa, hFq, hprod, hy₀, mul_one]
  have hTq : ∀ y, csq (T y) = QY y := fun y => by rw [hTa, hFq, hprod, hx₀, one_mul]
  have hSi : Function.Injective S := injective_of_csq S QX hXp hSq
  have hTi : Function.Injective T := injective_of_csq T QY hYp hTq
  have hSZi : Function.Injective (μ.flip y₀) :=
    Function.Injective.of_comp (f := F) (by rw [← LinearMap.coe_comp]; exact hSi)
  have hTZi : Function.Injective (μ x₀) :=
    Function.Injective.of_comp (f := F) (by rw [← LinearMap.coe_comp]; exact hTi)
  have hSZ : Function.Surjective (μ.flip y₀) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdim, hdim])).1 hSZi
  have hTZ : Function.Surjective (μ x₀) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdim, hdim])).1 hTZi
  have hSr : range S = coef d := by
    rw [← hFr]; ext w; constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := hSZ z
      exact ⟨x, by rw [← hx]; rfl⟩
  have hTr : range T = coef d := by
    rw [← hFr]; ext w; constructor
    · rintro ⟨y, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨y, hy⟩ := hTZ z
      exact ⟨y, by rw [← hy]; rfl⟩
  have hFmem : ∀ z, F z ∈ coef d := fun z => hFr ▸ mem_range_self z
  have hSmem : ∀ x, S x ∈ coef d := fun x => hSr ▸ mem_range_self x
  have hTmem : ∀ y, T y ∈ coef d := fun y => hTr ▸ mem_range_self y
  -- the linear map of Theorem 4.5 in triangle coordinates
  let ψ₀ : ((Fin 3 → ℝ) × sideSpace K h e 1 × sideSpace K h e 0 × sideSpace K h e 2) →ₗ[ℝ]
      Mat 3 :=
    { toFun := fun q => upperMat q.1 (F q.2.2.2) (S q.2.1) (cconj (T q.2.2.1))
      map_add' := fun q q' => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, cconj_add]
        exact upperMat_add _ _ _ _ _ _ _ _
      map_smul' := fun r q => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, cconj_smul, RingHom.id_apply]
        exact upperMat_smul _ _ _ _ _ }
  have hψmem : ∀ q, ψ₀ q ∈ hermSub 3 d := fun q =>
    upperMat_mem_herm hd1 _ (hFmem _) (hSmem _) (cconj_mem_coef (hTmem _))
  let ψ := LinearMap.codRestrict (hermSub 3 d) ψ₀ hψmem
  have hψinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c, x, y, z⟩ hq
    have h0 : upperMat c (F z) (S x) (cconj (T y)) = 0 :=
      congrArg (fun A : hermSub 3 d => (A : Mat 3)) hq
    obtain ⟨rfl, hz, hx, hy⟩ := (upperMat_eq_zero_iff _ _ _ _).1 h0
    obtain rfl : z = 0 := hFi (by rw [hz, map_zero])
    obtain rfl : x = 0 := hSi (by rw [hx, map_zero])
    obtain rfl : y = 0 := hTi (by rw [← cconj_cconj (T y), hy, cconj_zero, map_zero])
    rfl
  have hψsurj : Function.Surjective ψ := by
    rintro ⟨A, hA'⟩
    have hAh : A ∈ Herm 3 d := hA'
    obtain ⟨z, hz⟩ : A 0 1 ∈ range F := hFr ▸ hAh.1 0 1
    obtain ⟨x, hx⟩ : A 0 2 ∈ range S := hSr ▸ hAh.1 0 2
    obtain ⟨y, hy⟩ : cconj (A 1 2) ∈ range T := hTr ▸ cconj_mem_coef (hAh.1 1 2)
    refine ⟨(fun i => (A i i).1.re, x, y, z), Subtype.ext ?_⟩
    show upperMat _ (F z) (S x) (cconj (T y)) = A
    rw [hz, hx, hy, cconj_cconj]
    exact (eq_upperMat hAh).symm
  let tE := triangleEquiv hK hcv hP hh hT
  let Φ : spanLift K ≃ₗ[ℝ] hermSub 3 d := tE.trans (LinearEquiv.ofBijective ψ ⟨hψinj, hψsurj⟩)
  have hΦ : ∀ q, (Φ (tE.symm q) : Mat 3) =
      upperMat q.1 (F q.2.2.2) (S q.2.1) (cconj (T q.2.2.1)) := fun q => by
    show ((LinearEquiv.ofBijective ψ ⟨hψinj, hψsurj⟩) (tE (tE.symm q)) : Mat 3) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  -- the three kinds of representatives
  have hrepXY : ∀ x y, (tE.symm (![QX x, QY y, 1], x, y, μ x y) : ℝ × V) =
      QX x • liftPt (e 0) + QY y • liftPt (e 1) + liftPt (e 2) + (x : ℝ × V) + (y : ℝ × V) +
        (μ x y : ℝ × V) := fun x y => by
    rw [triangleSymm_coe hK hcv hP hh hT]; simp
  have hrepZ : ∀ z, (tE.symm (![QZ z, 1, 0], 0, 0, z) : ℝ × V) =
      QZ z • liftPt (e 0) + liftPt (e 1) + (z : ℝ × V) := fun z => by
    rw [triangleSymm_coe hK hcv hP hh hT]; simp
  have hrep0 : (tE.symm (![1, 0, 0], 0, 0, 0) : ℝ × V) = liftPt (e 0) := by
    rw [triangleSymm_coe hK hcv hP hh hT]; simp
  have hdXY : ∀ x y, (Φ (tE.symm (![QX x, QY y, 1], x, y, μ x y)) : Mat 3) =
      dyad ![S x, cconj (T y), cone] := fun x y => by
    rw [hΦ]; dsimp only
    rw [dyad_three, csq_cconj, hSq, hTq, cconj_cconj, hFm, hSa, hTa]
  have hdZ' : ∀ z, (Φ (tE.symm (![QZ z, 1, 0], 0, 0, z)) : Mat 3) = dyad ![F z, cone, 0] :=
    fun z => by
    rw [hΦ]; dsimp only
    rw [dyad_two, hFq, map_zero, map_zero, cconj_zero]
  have hd0 : (Φ (tE.symm (![1, 0, 0], 0, 0, 0)) : Mat 3) = dyad ![cone, 0, 0] := by
    rw [hΦ]; dsimp only
    rw [dyad_one, map_zero, map_zero, map_zero, cconj_zero]
  have hpos3 : ∀ x y, dyad ![S x, cconj (T y), cone] ∈ PosCone 3 d := fun x y =>
    dyad_mem_posCone hA (fun i => by
      fin_cases i
      exacts [hSmem x, cconj_mem_coef (hTmem y), hcone]) (k := 2) rfl
  have hpos2 : ∀ z, dyad ![F z, cone, 0] ∈ PosCone 3 d := fun z =>
    dyad_mem_posCone hA (fun i => by
      fin_cases i
      exacts [hFmem z, hcone, (coefSub d).zero_mem]) (k := 1) rfl
  have hpos1 : dyad ![cone, 0, 0] ∈ PosCone 3 d :=
    dyad_mem_posCone hA (fun i => by
      fin_cases i
      exacts [hcone, (coefSub d).zero_mem, (coefSub d).zero_mem]) (k := 0) rfl
  -- forward: every extreme point is sent into the positive cone
  have hext : ∀ p ∈ K.extremePoints ℝ, ∃ W : spanLift K, (W : ℝ × V) = liftPt p ∧
      (Φ W : Mat 3) ∈ PosCone 3 d := by
    intro p hp
    have key : ∀ q (t : ℝ), 0 < t → t • liftPt p = (tE.symm q : ℝ × V) →
        (Φ (tE.symm q) : Mat 3) ∈ PosCone 3 d →
        ∃ W : spanLift K, (W : ℝ × V) = liftPt p ∧ (Φ W : Mat 3) ∈ PosCone 3 d := by
      intro q t ht heq hq
      refine ⟨t⁻¹ • tE.symm q, ?_, ?_⟩
      · rw [Submodule.coe_smul, ← heq, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      · rw [map_smul, Submodule.coe_smul]
        exact pkg.smul_mem _ (inv_nonneg.2 ht.le) _ hq
    by_cases h2 : p ∈ side K e 2
    · by_cases h0 : p = e 0
      · exact key (![1, 0, 0], 0, 0, 0) 1 one_pos (by rw [one_smul, hrep0, h0])
          (by rw [hd0]; exact hpos1)
      · obtain ⟨z, ⟨t, ht, heq⟩, -⟩ := hZ2 p ⟨h2, hp⟩ h0
        exact key (![QZ z, 1, 0], 0, 0, z) t ht (by rw [heq, hrepZ])
          (by rw [hdZ']; exact hpos2 z)
    · obtain ⟨⟨x, y⟩, ⟨t, ht, heq⟩, -⟩ := hXY2 p hp h2
      exact key (![QX x, QY y, 1], x, y, μ x y) t ht (by rw [heq, hrepXY])
        (by rw [hdXY]; exact hpos3 x y)
  let Kc : Set V := {x | ∃ W : spanLift K, (W : ℝ × V) = liftPt x ∧ (Φ W : Mat 3) ∈ PosCone 3 d}
  have hKc : Convex ℝ Kc := by
    rintro x ⟨W, hW, hWp⟩ y ⟨W', hW', hW'p⟩ a b ha hb hab
    refine ⟨a • W + b • W', ?_, ?_⟩
    · rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, hW, hW']
      ext <;> simp [liftPt, hab]
    · rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
      exact pkg.convex_posCone hWp hW'p ha hb hab
  have hKsub : K ⊆ Kc := by
    intro x hx
    rw [← ProjectiveFaces.Hull.exactExt hK hcv] at hx
    exact convexHull_min (s := K.extremePoints ℝ) (t := Kc) (fun p hp => hext p hp) hKc hx
  -- backward: every trace-one idempotent comes from the cone
  have hgen : ∀ P ∈ Idem 3 d, ∃ W : spanLift K, (W : ℝ × V) ∈ liftCone K ∧ (Φ W : Mat 3) = P := by
    intro P hP
    have hrc : ∀ q {ξ : Fin 3 → Coef}, (Φ (tE.symm q) : Mat 3) = dyad ξ →
        (tE.symm q : ℝ × V) ∈ liftCone K → P = (htr (dyad ξ))⁻¹ • dyad ξ →
        ∃ W : spanLift K, (W : ℝ × V) ∈ liftCone K ∧ (Φ W : Mat 3) = P := by
      intro q ξ hq hc hPe
      refine ⟨(htr (dyad ξ))⁻¹ • tE.symm q, ?_, ?_⟩
      · rw [Submodule.coe_smul]
        refine smul_mem_liftCone hc (inv_nonneg.2 ?_)
        rw [htr_dyad]; exact Finset.sum_nonneg fun i _ => csq_nonneg _
      · rw [map_smul, Submodule.coe_smul, hq, hPe]
    rcases idem_cases hA hP with ⟨u, hu, v, hv, hPe⟩ | ⟨w, hw, hPe⟩ | hPe
    · obtain ⟨x, rfl⟩ : u ∈ range S := hSr ▸ hu
      obtain ⟨y, hy⟩ : cconj v ∈ range T := hTr ▸ cconj_mem_coef hv
      obtain ⟨p, hp, -, t, ht, heq⟩ := hXY1 x y
      have hv' : v = cconj (T y) := by rw [hy, cconj_cconj]
      subst hv'
      refine hrc _ (hdXY x y) ?_ hPe
      rw [hrepXY, ← heq]
      exact smul_mem_liftCone (liftPt_mem_liftCone hp.1) ht.le
    · obtain ⟨z, rfl⟩ : w ∈ range F := hFr ▸ hw
      obtain ⟨σ, ⟨⟨-, hσ⟩, -, t, ht, heq⟩, -⟩ := hZ1 z
      refine hrc _ (hdZ' z) ?_ hPe
      rw [hrepZ, ← heq]
      exact smul_mem_liftCone (liftPt_mem_liftCone hσ.1) ht.le
    · refine hrc _ hd0 ?_ hPe
      rw [hrep0]
      exact liftPt_mem_liftCone (hT.1 0).1
  -- the slot maps as linear isomorphisms onto `Z`
  let Se := LinearEquiv.ofBijective (μ.flip y₀) ⟨hSZi, hSZ⟩
  let Te := LinearEquiv.ofBijective (μ x₀) ⟨hTZi, hTZ⟩
  have hSe : ∀ x, Se x = μ x y₀ := fun x => rfl
  have hTe : ∀ y, Te y = μ x₀ y := fun y => rfl
  refine ⟨d, hA, hdZ, F, Se, Te, Φ, hSe, hTe, fun x => by rw [hSe, hprod, hy₀, mul_one],
    fun y => by rw [hTe, hprod, hx₀, one_mul], hFi, hFr, hFq, by rw [hSe]; exact hF1,
    fun x y => by rw [hSe, hTe]; exact hFm x y, fun z z' => ?_, fun c x y z => hΦ (c, x, y, z),
    fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · have h1 := hFm (Se.symm z) (Te.symm z')
    rw [← hSe, ← hTe, Se.apply_symm_apply, Te.apply_symm_apply] at h1
    exact h1
  · rcases (mem_liftCone hcv).1 hv with h0 | ⟨t, ht, x, hx, hxe⟩
    · have : v = 0 := Subtype.ext h0
      rw [this, map_zero]
      exact pkg.zero_mem
    · obtain ⟨W, hW, hWp⟩ := hKsub hx
      have : v = t • W := Subtype.ext (by rw [Submodule.coe_smul, hW, hxe])
      rw [this, map_smul, Submodule.coe_smul]
      exact pkg.smul_mem _ ht.le _ hWp
  · rw [(coneByIdempotents hA).2.1] at hv
    obtain ⟨m, c, P, hc, hP, hsum⟩ := hv
    choose W hWc hWΦ using fun k => hgen (P k) (hP k)
    have hvW : v = ∑ k, c k • W k := Φ.injective (Subtype.ext (by
      rw [hsum, map_sum, Submodule.coe_sum]
      simp only [map_smul, Submodule.coe_smul, hWΦ]))
    rw [hvW, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun k _ => by
      rw [Submodule.coe_smul]; exact smul_mem_liftCone (hWc k) (hc k)

/-- **Theorem 4.5.** Let `e` be a triangle of a compact convex body `K` whose faces form a
projective plane, with `X, Y, Z = sideSpace K h e 1, 0, 2` (the paper's `e₁, e₂, e₃` are
`e 0, e 1, e 2`). Take the gauges `q_X, q_Y, q_Z` and the bilinear map `μ : X × Y → Z` of
Proposition 4.3, characterized by the charts of Proposition 4.2 (positive representatives
`q_X(x) e₁ + e₃ + x`, `q_Y(y) e₂ + e₃ + y`, `q_Z(z) e₁ + e₂ + z` of the extreme points of the sides
other than the poles, and `q_X(x) e₁ + q_Y(y) e₂ + e₃ + x + y + μ(x, y)` of the extreme points off
`L₁₂`, each parametrization bijective), so that `q_Z(μ(x, y)) = q_X(x) q_Y(y)`.

Then for all `x₀ ∈ X`, `y₀ ∈ Y` with `q_X(x₀) = q_Y(y₀) = 1`, with `S x = μ(x, y₀)` and
`T y = μ(x₀, y)`: `S`, `T` are linear isometries onto `Z`; there are `d ∈ {1, 2, 4, 8}`, the
dimension of `Z`, and a linear isometry `f` of `(Z, q_Z)` onto `coef d` (a copy of `ℝ, ℂ, ℍ` or
`𝕆` inside `Coef`, with squared norm `csq`) sending the unit `S x₀ = T y₀` to `1` and the product
`S x ∗ T y = μ(x, y)` to the product of `coef d`: `f(μ(x, y)) = f(S x) f(T y)`, equivalently
`f(μ(S⁻¹ z, T⁻¹ z')) = f(z) f(z')`. The linear isomorphism `Φ` of `E_K = spanLift K` onto
`Herm₃(coef d)` which in the coordinates `(a, x, y, z)` of Lemma 4.1 is
`[[a₁, w, u], [w̄, a₂, v], [ū, v̄, a₃]]` with `u = f(S x)`, `v̄ = f(T y)`, `w = f(z)`
maps the cone over `K` exactly onto the positive cone `P₃(coef d)`.

Hurwitz's theorem: Hurwitz (1898); the unital algebra from two unit vectors: Baez,
*The octonions*, §2.4. -/
theorem triangleAlgebra {e : Fin 3 → V} (hT : IsTriangle K e) :
    ∃ (QX : QuadraticForm ℝ (sideSpace K h e 1)) (QY : QuadraticForm ℝ (sideSpace K h e 0))
      (QZ : QuadraticForm ℝ (sideSpace K h e 2))
      (μ : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 2),
      QX.PosDef ∧ QY.PosDef ∧ QZ.PosDef ∧
      (∀ x, ∃! σ, σ ∈ side K e 1 ∩ K.extremePoints ℝ ∧ σ ≠ e 0 ∧
        ∃ t : ℝ, 0 < t ∧ t • liftPt σ = QX x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V)) ∧
      (∀ σ ∈ side K e 1 ∩ K.extremePoints ℝ, σ ≠ e 0 →
        ∃! x : sideSpace K h e 1, ∃ t : ℝ, 0 < t ∧
          t • liftPt σ = QX x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V)) ∧
      (∀ y, ∃! τ, τ ∈ side K e 0 ∩ K.extremePoints ℝ ∧ τ ≠ e 1 ∧
        ∃ t : ℝ, 0 < t ∧ t • liftPt τ = QY y • liftPt (e 1) + liftPt (e 2) + (y : ℝ × V)) ∧
      (∀ τ ∈ side K e 0 ∩ K.extremePoints ℝ, τ ≠ e 1 →
        ∃! y : sideSpace K h e 0, ∃ t : ℝ, 0 < t ∧
          t • liftPt τ = QY y • liftPt (e 1) + liftPt (e 2) + (y : ℝ × V)) ∧
      (∀ z, ∃! σ, σ ∈ side K e 2 ∩ K.extremePoints ℝ ∧ σ ≠ e 0 ∧
        ∃ t : ℝ, 0 < t ∧ t • liftPt σ = QZ z • liftPt (e 0) + liftPt (e 1) + (z : ℝ × V)) ∧
      (∀ σ ∈ side K e 2 ∩ K.extremePoints ℝ, σ ≠ e 0 →
        ∃! z : sideSpace K h e 2, ∃ t : ℝ, 0 < t ∧
          t • liftPt σ = QZ z • liftPt (e 0) + liftPt (e 1) + (z : ℝ × V)) ∧
      (∀ x y, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 2 ∧ ∃ t : ℝ, 0 < t ∧
        t • liftPt p = QX x • liftPt (e 0) + QY y • liftPt (e 1) + liftPt (e 2) +
          (x : ℝ × V) + (y : ℝ × V) + (μ x y : ℝ × V)) ∧
      (∀ p ∈ K.extremePoints ℝ, p ∉ side K e 2 →
        ∃! xy : sideSpace K h e 1 × sideSpace K h e 0, ∃ t : ℝ, 0 < t ∧
          t • liftPt p = QX xy.1 • liftPt (e 0) + QY xy.2 • liftPt (e 1) + liftPt (e 2) +
            (xy.1 : ℝ × V) + (xy.2 : ℝ × V) + (μ xy.1 xy.2 : ℝ × V)) ∧
      (∀ x y, QZ (μ x y) = QX x * QY y) ∧
      ∀ (x₀ : sideSpace K h e 1) (y₀ : sideSpace K h e 0), QX x₀ = 1 → QY y₀ = 1 →
      ∃ d : ℕ, Allowed 3 d ∧ finrank ℝ (sideSpace K h e 2) = d ∧
      ∃ (F : sideSpace K h e 2 →ₗ[ℝ] Coef) (S : sideSpace K h e 1 ≃ₗ[ℝ] sideSpace K h e 2)
        (T : sideSpace K h e 0 ≃ₗ[ℝ] sideSpace K h e 2) (Φ : spanLift K ≃ₗ[ℝ] hermSub 3 d),
        (∀ x, S x = μ x y₀) ∧ (∀ y, T y = μ x₀ y) ∧
        (∀ x, QZ (S x) = QX x) ∧ (∀ y, QZ (T y) = QY y) ∧
        Function.Injective F ∧ range F = coef d ∧ (∀ z, csq (F z) = QZ z) ∧
        F (S x₀) = cone ∧
        (∀ x y, F (μ x y) = cmul (F (S x)) (F (T y))) ∧
        (∀ z z', F (μ (S.symm z) (T.symm z')) = cmul (F z) (F z')) ∧
        (∀ c x y z, (Φ ((triangleEquiv hK hcv hP hh hT).symm (c, x, y, z)) : Mat 3) =
          upperMat c (F z) (F (S x)) (cconj (F (T y)))) ∧
        ∀ v : spanLift K, (v : ℝ × V) ∈ liftCone K ↔ (Φ v : Mat 3) ∈ PosCone 3 d := by
  obtain ⟨QX, QY, QZ, μ, ν, hXp, hYp, hZp, hX1, hX2, hY1, hY2, hZ1, hZ2, hXY1, hXY2, -, -,
    hprod⟩ := chartComposition hK hcv hP hh hT
  exact ⟨QX, QY, QZ, μ, hXp, hYp, hZp, hX1, hX2, hY1, hY2, hZ1, hZ2, hXY1, hXY2, hprod,
    fun x₀ y₀ hx₀ hy₀ => algebraOfCharts hK hcv hP hh hT QX QY QZ μ hXp hYp hZp hZ1 hZ2 hXY1
      hXY2 hprod x₀ y₀ hx₀ hy₀⟩

end Plane

end ProjectiveFaces.PlaneAlgebra
