module

public import ProjectiveFaces.Norm
public import ProjectiveFaces.Hull
public import ProjectiveFaces.PlaneMap.Euclid
public import ProjectiveFaces.PlaneMap.Matrix

/-!
# Theorem 4.5: the cone over a plane is a cone of Hermitian matrices of order three

For a triangle `e` (the paper's `e₁, e₂, e₃` are `e 0, e 1, e 2`; `X, Y, Z` are
`sideSpace K h e 1, 0, 2`) the gauges of Proposition 4.3 compose: `q_Z(μ(x, y)) = q_X(x) q_Y(y)`.
Hurwitz's theorem (`compositionCoef`) gives `d ∈ {1, 2, 4, 8}` and an isometry `f : Z → coef d`
with `f(μ(x, y)) = f(Sx) f(Ty)`, where `Sx = μ(x, y₀)` and `Ty = μ(x₀, y)`. In the coordinates of
Lemma 4.1 the linear map
`(a, x, y, z) ↦ [[a₁, f z, f(Sx)], [·, a₂, conj f(Ty)], [·, ·, a₃]]`
sends the representatives of the extreme points to rank-one matrices `ξξ*` and is onto
`Herm₃(D)`; it carries the cone over `K` onto the positive cone (`triangleConeEquiv`).
-/

@[expose] public section

namespace ProjectiveFaces.PlaneMap

open Set Module
open ProjectiveFacesTargets (Coef Mat cmul cconj coef Herm PosCone Idem htr Allowed St)
open ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral ProjectiveFaces.Minors
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines ProjectiveFaces.Projection ProjectiveFaces.Triangle
open ProjectiveFaces.Charts ProjectiveFaces.Norm

/-- A positive definite form takes the value `1`. -/
theorem exists_unit {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    (hQ : Q.PosDef) {v : M} (hv : v ≠ 0) : ∃ u, Q u = 1 := by
  have hp := hQ v hv
  refine ⟨(Real.sqrt (Q v))⁻¹ • v, ?_⟩
  rw [QuadraticMap.map_smul, smul_eq_mul, ← mul_inv, Real.mul_self_sqrt hp.le,
    inv_mul_cancel₀ hp.ne']

/-- A linear map whose squared norm is a positive definite form is injective. -/
theorem injective_of_csq {M : Type*} [AddCommGroup M] [Module ℝ M] (L : M →ₗ[ℝ] Coef)
    (Q : QuadraticForm ℝ M) (hQ : Q.PosDef) (hL : ∀ m, csq (L m) = Q m) :
    Function.Injective L := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  by_contra hne
  have := hQ m hne
  rw [← hL, hm, csq_eq_zero_iff.2 rfl] at this
  exact lt_irrefl _ this

theorem smul_mem_liftCone {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V} {w : ℝ × V}
    (hw : w ∈ liftCone K) {r : ℝ} (hr : 0 ≤ r) : r • w ∈ liftCone K :=
  (liftCone K).smul_mem hr hw

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h)
include hK hcv hP hh

/-- The inverse of the coordinates of Lemma 4.1, written out. -/
theorem triangleSymm_coe {e : Fin 3 → V} (hT : IsTriangle K e) (c : Fin 3 → ℝ)
    (x : sideSpace K h e 1) (y : sideSpace K h e 0) (z : sideSpace K h e 2) :
    (((triangleEquiv hK hcv hP hh hT).symm (c, x, y, z) : spanLift K) : ℝ × V) =
      c 0 • liftPt (e 0) + c 1 • liftPt (e 1) + c 2 • liftPt (e 2) + (x : ℝ × V) + y + z := by
  change ∑ k, c k • liftPt (e k) + ∑ k, (![(y : ℝ × V), x, z] k) = _
  simp [Fin.sum_univ_three]
  abel

/-- **Theorem 4.5.** For a triangle `e` of a compact convex body whose faces form a projective
plane, with `X, Y, Z = sideSpace K h e 1, 0, 2`: there are `d ∈ {1, 2, 4, 8}` (the dimension of
the side spaces), linear injections `f : Z → Coef`, `S : X → Coef`, `T : Y → Coef`, each onto
`coef d`, and a linear equivalence `Φ` of `E_K = spanLift K` onto `Herm₃(D)` which in the
coordinates `(a, x, y, z)` of Lemma 4.1 is
`[[a₁, f z, S x], [conj(f z), a₂, conj(T y)], [conj(S x), T y, a₃]]`
and maps the cone over `K` exactly onto the positive cone. (Here `f` is the isometry of `Z`
onto the composition algebra given by Hurwitz's theorem, `S x = f(μ(x, y₀))`,
`T y = f(μ(x₀, y))` for unit vectors `x₀, y₀`, and `f(μ(x, y)) = S x · T y`.) -/
theorem triangleConeEquiv {e : Fin 3 → V} (hT : IsTriangle K e) :
    ∃ d : ℕ, Allowed 3 d ∧ finrank ℝ (sideSpace K h e 2) = d ∧
    ∃ (F : sideSpace K h e 2 →ₗ[ℝ] Coef) (S : sideSpace K h e 1 →ₗ[ℝ] Coef)
      (T : sideSpace K h e 0 →ₗ[ℝ] Coef) (Φ : spanLift K ≃ₗ[ℝ] hermSub 3 d),
      (Function.Injective F ∧ range F = coef d) ∧ (Function.Injective S ∧ range S = coef d) ∧
      (Function.Injective T ∧ range T = coef d) ∧
      (∀ c x y z, (Φ ((triangleEquiv hK hcv hP hh hT).symm (c, x, y, z)) : Mat 3) =
        upperMat c (F z) (S x) (cconj (T y))) ∧
      ∀ v : spanLift K, (v : ℝ × V) ∈ liftCone K ↔ (Φ v : Mat 3) ∈ PosCone 3 d := by
  obtain ⟨QX, QY, QZ, μ, ν, hXp, hYp, hZp, -, -, -, -, hZ1, hZ2, hXY1, hXY2, -, -, hprod⟩ :=
    chartComposition hK hcv hP hh hT
  obtain ⟨d', hd'1, -, hdim⟩ := finrank_sideSpace hK hcv hP hh hT
  obtain ⟨x₁, hx₁⟩ := exists_ne_zero_sideSpace hK hcv hP hh hT 1
  obtain ⟨y₁, hy₁⟩ := exists_ne_zero_sideSpace hK hcv hP hh hT 0
  obtain ⟨x₀, hx₀⟩ := exists_unit QX hXp hx₁
  obtain ⟨y₀, hy₀⟩ := exists_unit QY hYp hy₁
  obtain ⟨d, hd, hdZ, F, hFi, hFr, hFq, -, hFm⟩ := compositionCoef QX QY QZ hXp hYp hZp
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
  -- the slot maps
  set S : sideSpace K h e 1 →ₗ[ℝ] Coef := F ∘ₗ μ.flip y₀ with hSdef
  set T : sideSpace K h e 0 →ₗ[ℝ] Coef := F ∘ₗ μ x₀ with hTdef
  have hSa : ∀ x, S x = F (μ x y₀) := fun x => rfl
  have hTa : ∀ y, T y = F (μ x₀ y) := fun y => rfl
  have hSq : ∀ x, csq (S x) = QX x := fun x => by rw [hSa, hFq, hprod, hy₀, mul_one]
  have hTq : ∀ y, csq (T y) = QY y := fun y => by rw [hTa, hFq, hprod, hx₀, one_mul]
  have hSi : Function.Injective S := injective_of_csq S QX hXp hSq
  have hTi : Function.Injective T := injective_of_csq T QY hYp hTq
  have hSZ : Function.Surjective (μ.flip y₀) := by
    have hi : Function.Injective (μ.flip y₀) :=
      Function.Injective.of_comp (f := F) (by rw [← LinearMap.coe_comp]; exact hSi)
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdim, hdim])).1 hi
  have hTZ : Function.Surjective (μ x₀) := by
    have hi : Function.Injective (μ x₀) :=
      Function.Injective.of_comp (f := F) (by rw [← LinearMap.coe_comp]; exact hTi)
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdim, hdim])).1 hi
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
  refine ⟨d, hA, hdZ, F, S, T, Φ, ⟨hFi, hFr⟩, ⟨hSi, hSr⟩, ⟨hTi, hTr⟩,
    fun c x y z => hΦ (c, x, y, z), fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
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

end Plane

end ProjectiveFaces.PlaneMap
