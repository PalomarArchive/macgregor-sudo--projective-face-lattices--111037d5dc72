module

public import ProjectiveFaces.Norm.Reverse

/-!
# Proposition 4.3: the three gauges compose

For a triangle `e` (the paper's `e₁, e₂, e₃` are `e 0, e 1, e 2`; `X, Y, Z` are
`sideSpace K h e 1, 0, 2`) the side charts `q_X`, `q_Y`, `q_Z` of Proposition 4.2 and the chart
after it are positive definite quadratic forms, and the bilinear map `μ` of the chart off `L₁₂`
satisfies `ν(x, μ(x, y)) = q_X(x) y` and `q_Z(μ(x, y)) = q_X(x) q_Y(y)` (`chartComposition`).

The route is the paper's. The reverse identity is `reverseComposition`; it makes `q_X` quadratic.
The same statement for the triangle with `e₁`, `e₂` interchanged makes `q_Y` quadratic, and for
the triangle with `e₂`, `e₃` interchanged it makes `q_Z` quadratic. The product identity compares
`φ(x, y)` with the representative normalized by `a₂ = 1` in the chart of that last triangle.
-/

@[expose] public section

namespace ProjectiveFaces.Norm

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle
open ProjectiveFaces.Charts

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h)
include hK hcv hP hh

/-- Each side space of a triangle has a nonzero vector. -/
theorem exists_ne_zero_sideSpace {e : Fin 3 → V} (hT : IsTriangle K e) (k : Fin 3) :
    ∃ v : sideSpace K h e k, v ≠ 0 := by
  obtain ⟨d, hd1, -, hdim⟩ := finrank_sideSpace hK hcv hP hh hT
  have : 0 < finrank ℝ (sideSpace K h e k) := by rw [hdim k]; omega
  exact Module.finrank_pos_iff_exists_ne_zero.1 this

/-- **Proposition 4.3.** For a triangle `e`, with `X, Y, Z = sideSpace K h e 1, 0, 2`: the side
charts of Proposition 4.2 (`q_X` on `L₁₃` with pole `e₁`, `q_Y` on `L₂₃` with pole `e₂`, both
normalized by `a₃ = 1`) and the side chart `q_Z` of `L₁₂` with pole `e₁` normalized by `a₂ = 1`
are positive definite quadratic forms. The bilinear map `μ` of the chart off `L₁₂` and the bilinear
map `ν : X × Z → Y` of the chart off `L₂₃` normalized by `a₁ = 1` satisfy
`ν(x, μ(x, y)) = q_X(x) y` and `q_Z(μ(x, y)) = q_X(x) q_Y(y)` for all `x`, `y`. -/
theorem chartComposition {e : Fin 3 → V} (hT : IsTriangle K e) :
    ∃ (QX : QuadraticForm ℝ (sideSpace K h e 1)) (QY : QuadraticForm ℝ (sideSpace K h e 0))
      (QZ : QuadraticForm ℝ (sideSpace K h e 2))
      (μ : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 2)
      (ν : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 2 →ₗ[ℝ] sideSpace K h e 0),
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
      (∃ (qX' : sideSpace K h e 1 → ℝ) (qZ' : sideSpace K h e 2 → ℝ),
        (∀ x z, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 0 ∧ ∃ t : ℝ, 0 < t ∧
          t • liftPt p = qX' x • liftPt (e 2) + qZ' z • liftPt (e 1) + liftPt (e 0) +
            (x : ℝ × V) + (z : ℝ × V) + (ν x z : ℝ × V)) ∧
        (∀ p ∈ K.extremePoints ℝ, p ∉ side K e 0 →
          ∃! xz : sideSpace K h e 1 × sideSpace K h e 2, ∃ t : ℝ, 0 < t ∧
            t • liftPt p = qX' xz.1 • liftPt (e 2) + qZ' xz.2 • liftPt (e 1) + liftPt (e 0) +
              (xz.1 : ℝ × V) + (xz.2 : ℝ × V) + (ν xz.1 xz.2 : ℝ × V))) ∧
      (∀ x y, ν x (μ x y) = QX x • y) ∧ (∀ x y, QZ (μ x y) = QX x * QY y) := by
  obtain ⟨qX, qY, μ, hX0, hXpos, hXex, hXu, hY0, hYpos, hYex, hYu, hex, hu⟩ :=
    bilinearChart hK hcv hP hh hT
  obtain ⟨qX', qZ', ν, hex', hu', hν⟩ := reverseComposition hK hcv hP hh hT qX qY μ hX0 hXpos hex
  obtain ⟨y₀, hy₀⟩ := exists_ne_zero_sideSpace hK hcv hP hh hT 0
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_sideSpace hK hcv hP hh hT 1
  obtain ⟨QX, hQX⟩ := quadratic_of_reverse qX μ ν hν hy₀
  -- `q_Y` is quadratic: the reverse map of the triangle with `e₁`, `e₂` interchanged.
  have HY := reverseComposition hK hcv hP hh (isTriangle_comp_perm hT (Equiv.swap 0 1))
  have a0 : sideSpace K h (e ∘ Equiv.swap 0 1) 0 = sideSpace K h e 1 := by
    rw [sideSpace_perm hK hcv hP hT, show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide]
  have a1 : sideSpace K h (e ∘ Equiv.swap 0 1) 1 = sideSpace K h e 0 := by
    rw [sideSpace_perm hK hcv hP hT, show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide]
  have a2 : sideSpace K h (e ∘ Equiv.swap 0 1) 2 = sideSpace K h e 2 := by
    rw [sideSpace_perm hK hcv hP hT, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
  have b0 : side K (e ∘ Equiv.swap 0 1) 0 = side K e 1 := by
    rw [side_perm hK hcv hP hT, show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide]
  have b2 : side K (e ∘ Equiv.swap 0 1) 2 = side K e 2 := by
    rw [side_perm hK hcv hP hT, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
  rw [a0, a1, a2, b0, b2] at HY
  simp only [Function.comp_apply, show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide,
    show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
    show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide] at HY
  obtain ⟨-, -, νY, -, -, hνY⟩ := HY qY qX μ.flip hY0 hYpos (fun y x => by
    obtain ⟨p, hp, hp2, t, ht, hpt⟩ := hex x y
    refine ⟨p, hp, hp2, t, ht, ?_⟩
    rw [hpt, LinearMap.flip_apply]
    abel)
  obtain ⟨QY, hQY⟩ := quadratic_of_reverse qY μ.flip νY hνY hx₀
  -- `q_Z`: the chart of the triangle with `e₂`, `e₃` interchanged.
  have HB := bilinearChart hK hcv hP hh (isTriangle_comp_perm hT (Equiv.swap 1 2))
  have HR := reverseComposition hK hcv hP hh (isTriangle_comp_perm hT (Equiv.swap 1 2))
  have c0 : sideSpace K h (e ∘ Equiv.swap 1 2) 0 = sideSpace K h e 0 := by
    rw [sideSpace_perm hK hcv hP hT, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
  have c1 : sideSpace K h (e ∘ Equiv.swap 1 2) 1 = sideSpace K h e 2 := by
    rw [sideSpace_perm hK hcv hP hT, show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]
  have c2 : sideSpace K h (e ∘ Equiv.swap 1 2) 2 = sideSpace K h e 1 := by
    rw [sideSpace_perm hK hcv hP hT, show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]
  have d0 : side K (e ∘ Equiv.swap 1 2) 0 = side K e 0 := by
    rw [side_perm hK hcv hP hT, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
  have d1 : side K (e ∘ Equiv.swap 1 2) 1 = side K e 2 := by
    rw [side_perm hK hcv hP hT, show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]
  have d2 : side K (e ∘ Equiv.swap 1 2) 2 = side K e 1 := by
    rw [side_perm hK hcv hP hT, show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]
  rw [c0, c1, c2, d0, d1, d2] at HB
  rw [c0, c1, c2, d0, d2] at HR
  simp only [Function.comp_apply, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide,
    show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide,
    show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide] at HB HR
  obtain ⟨qZ, qW, μZ, hZ0, hZpos, hZex, hZu, -, -, -, -, hexZ, huZ⟩ := HB
  obtain ⟨-, -, νZ, -, -, hνZ⟩ := HR qZ qW μZ hZ0 hZpos hexZ
  obtain ⟨QZ, hQZ⟩ := quadratic_of_reverse qZ μZ νZ hνZ hy₀
  have hQXe : ∀ x, QX x = qX x := hQX
  have hQYe : ∀ y, QY y = qY y := hQY
  have hQZe : ∀ z, QZ z = qZ z := hQZ
  refine ⟨QX, QY, QZ, μ, ν, fun x hx => (hQXe x).symm ▸ hXpos x hx,
    fun y hy => (hQYe y).symm ▸ hYpos y hy, fun z hz => (hQZe z).symm ▸ hZpos z hz, ?_⟩
  simp only [hQXe, hQYe, hQZe]
  refine ⟨hXex, hXu, hYex, hYu, hZex, hZu, hex, hu, ⟨qX', qZ', hex', hu'⟩, hν, fun x y => ?_⟩
  -- the product identity
  by_cases hy : y = 0
  · subst hy
    simp [hY0, ← hQZe]
  obtain ⟨p, hp, -, t, ht, hpt⟩ := hex x y
  have hφ : qX x • liftPt (e 0) + qY y • liftPt (e 1) + liftPt (e 2) + (x : ℝ × V) +
      (y : ℝ × V) + (μ x y : ℝ × V) = cvec e (qX x) (qY y) 1 y x (μ x y) := by
    simp only [cvec, one_smul]
    abel
  rw [hφ] at hpt
  have hp1 : p ∉ side K e 1 := by
    intro hps
    have h0 := vcoord_eq_zero_of_mem_side hK hcv hP hh hT 1 hps
    have h1 := congrArg (vcoord K h e 1) hpt
    rw [map_smul, h0, smul_zero, vcoord_cvec hK hcv hP hh hT y.2 x.2 (μ x y).2] at h1
    exact (hYpos y hy).ne (by simpa using h1)
  obtain ⟨⟨z, w⟩, ⟨t₁, ht₁, hpt₁⟩, -⟩ := huZ p hp hp1
  simp only at hpt₁
  have hψ : qZ z • liftPt (e 0) + qW w • liftPt (e 2) + liftPt (e 1) + (z : ℝ × V) +
      (w : ℝ × V) + (μZ z w : ℝ × V) = cvec e (qZ z) 1 (qW w) w (μZ z w) z := by
    simp only [cvec, one_smul]
    abel
  rw [hψ] at hpt₁
  obtain ⟨e0, e1, -, -, -, ez⟩ := cvec_ray hK hcv hP hh hT y.2 x.2 (μ x y).2 w.2 (μZ z w).2 z.2
    hpt hpt₁
  rw [mul_one] at e1
  have ht₁ne : t₁ ≠ 0 := ht₁.ne'
  have htne : t ≠ 0 := ht.ne'
  have hμ : μ x y = (t / t₁) • z := by
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← ez, smul_smul, inv_mul_cancel₀ ht₁ne, one_smul]
  have hqY : qY y ≠ 0 := (hYpos y hy).ne'
  rw [hμ, ← hQZe, QuadraticMap.map_smul, hQZe]
  -- `t₁ q_X(x) = t q_Z(z)` and `t₁ q_Y(y) = t`
  have hz : qZ z = t₁ * qX x / t := by rw [e0]; field_simp
  rw [hz, ← e1, smul_eq_mul]
  field_simp

end Plane

end ProjectiveFaces.Norm
