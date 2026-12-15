module

public import ProjectiveFaces.ProjExample.Regular
public import ProjectiveFaces.Projection.Main
public import Mathlib.Analysis.Matrix.Normed

/-!
# The projection from a regular centre need not be affine on line faces (Remark 3.3)

In the body `St 3 1` of positive semidefinite real symmetric matrices of order three and trace one,
take the centre `p` to be the projector onto the first coordinate axis and `B` the line face on the
other two axes. Setting the first row and column to zero takes the cone into itself, kills `p` and
fixes the span of `B` pointwise, so it is the projection from `p` onto `B` (Proposition 3.2 and the
uniqueness in Remark 3.3). On the line face `B'` supported on the plane `v₁ = v₂`, which misses
`p`, the projected traces are `1/2` at the projector onto `(1, 1, 0)` and `1` at the projector
onto `(0, 0, 1)`. The midpoint of these two projectors goes, after normalization, to the average
of their normalized images with weights `1/3` and `2/3`, not to their midpoint.

The same data show that `St 3 1` satisfies all hypotheses of the projection theorem at an
explicit centre (`projection_hypotheses`).

The matrix space carries the sup norm over its entries (`Matrix.normedAddCommGroup`, a local
instance); the statements only use its topology, which is the product topology.
-/

@[expose] public section

namespace ProjectiveFaces.ProjExample

open ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.Spectral ProjectiveFaces.ModelFaces
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Homogeneous (liftPt liftCone liftPt_fst liftPt_snd)
open ProjectiveFaces.Regular (IsRegularCentre)
open Matrix
open ProjectiveFaces.Projection

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The map induced on a line face by a linear map `P` of the lifted space, `b ↦ P b / η(P b)`,
where `η` is the height (first coordinate) and `b` is lifted to `(1, b)`. -/
noncomputable def normalizedImage (P : ℝ × Mat 3 →ₗ[ℝ] ℝ × Mat 3) (x : Mat 3) : Mat 3 :=
  (P (liftPt x)).1⁻¹ • (P (liftPt x)).2


/-! ### Setting the first row and column to zero -/

/-- `zeroFirst` maps `St 3 1` into the positive cone. -/
theorem zeroFirst_mem_posCone {x : Mat 3} (hx : x ∈ St 3 1) : zeroFirst x ∈ PosCone 3 1 := by
  obtain ⟨M, rfl⟩ := exists_realMat hx.1.1
  rw [realMat_mem_St] at hx
  obtain ⟨hH, hP, -⟩ := hx
  have hs : ∀ a b, M b a = M a b := fun a b => by simpa using congrFun (congrFun hH a) b
  rw [zeroFirst_realMat, realMat_mem_posCone]
  refine ⟨?_, fun y => ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [zeroFirstR, Matrix.conjTranspose_apply, hs]
  · have h := hP (fun i => if i = 0 then 0 else y i)
    rw [quad_expand] at h ⊢
    simp [Fin.sum_univ_three, zeroFirstR] at h ⊢
    linarith

/-- A positive matrix of positive trace, rescaled to trace one, lies in `St 3 1`. -/
theorem inv_smul_mem_St {N : Mat 3} (hN : N ∈ PosCone 3 1) (hs : 0 < htr N) :
    (htr N)⁻¹ • N ∈ St 3 1 := by
  obtain ⟨M, rfl⟩ := exists_realMat hN.1
  rw [realMat_mem_posCone] at hN
  obtain ⟨hH, hP⟩ := hN
  rw [htr_realMat] at hs ⊢
  rw [← map_smul, realMat_mem_St]
  refine ⟨?_, fun x => ?_, ?_⟩
  · ext a b
    simpa [Matrix.conjTranspose_apply] using congrArg (fun r => (M.trace)⁻¹ * r)
      (congrFun (congrFun hH a) b)
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hs.le) (hP x)
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hs.ne']

theorem zeroFirst_centre : zeroFirst centre = 0 := by
  rw [centre, eDiag_eq, zeroFirst_realMat, ← map_zero realMat]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [zeroFirstR, diagR]

/-- `zeroFirst` fixes the line face orthogonal to the centre. -/
theorem zeroFirst_of_mem_baseFace {b : Mat 3} (hb : b ∈ baseFace) : zeroFirst b = b := by
  obtain ⟨M, rfl⟩ := exists_realMat hb.1.1.1
  have hb' : realMat M ∈ lineSet 3 1 (eDiag 0) := hb
  rw [mem_lineSet_eDiag] at hb'
  obtain ⟨⟨hH, hP, -⟩, h00⟩ := hb'
  have hr := psd_row_zero hH hP h00
  have hc := psd_col_zero hH hP h00
  rw [zeroFirst_realMat]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [zeroFirstR, hr, hc]

theorem liftPt_mem_spanLift {K : Set (Mat 3)} {x : Mat 3} (hx : x ∈ K) : liftPt x ∈ spanLift K :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem centre_not_mem_baseFace : centre ∉ baseFace := by
  intro h
  have h1 : hinner centre centre = 1 := hinner_idem_self (eDiag_mem_idem 0)
  have h0 : hinner centre centre = 0 := h.2
  linarith

theorem isLineFace_baseFace : IsLineFace (St 3 1) baseFace :=
  (isLineFace_iff allowed31).2 ⟨centre, eDiag_mem_idem 0, rfl⟩


/-! ### The explicit computation -/

theorem isHermitian_A : (!![1/2, 1/2, 0; 1/2, 1/2, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]

theorem isHermitian_R : (!![1/2, -1/2, 0; -1/2, 1/2, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]

theorem hinner_centre_projR : hinner centre projR = 1 / 2 := by
  rw [centre, eDiag_eq, projR, hinner_realMat (M := diagR 0) (isHermitian_diag 0) isHermitian_R]
  simp [Fin.sum_univ_three, diagR]

theorem hinner_projA_projR : hinner projA projR = 0 := by
  rw [projA, projR, hinner_realMat isHermitian_A isHermitian_R]
  simp [Fin.sum_univ_three]; norm_num

theorem hinner_e2_projR : hinner (eDiag 2) projR = 0 := by
  rw [eDiag_eq, projR, hinner_realMat (M := diagR 2) (isHermitian_diag 2) isHermitian_R]
  simp [Fin.sum_univ_three, diagR]

/-- After setting the first row and column to zero, `projA` becomes half the projector onto the
second axis. -/
theorem zeroFirst_projA : zeroFirst projA = (1 / 2 : ℝ) • eDiag 1 := by
  rw [projA, zeroFirst_realMat, eDiag_eq, ← map_smul]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [zeroFirstR, diagR]

theorem zeroFirst_e2 : zeroFirst (eDiag 2) = eDiag 2 := by
  rw [eDiag_eq, zeroFirst_realMat]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [zeroFirstR, diagR]

theorem htr_eDiag (i : Fin 3) : htr (eDiag i) = 1 := (eDiag_mem_idem i).2.2

theorem e1_ne_e2_entry : (eDiag 1 2 2).1.re = 0 ∧ (eDiag 2 2 2).1.re = 1 := by
  simp [eDiag_eq, diagR]

/-- **Non-vacuity of Proposition 3.2.** `St 3 1` is a compact convex set whose faces form a
projective plane; the projector onto the first coordinate axis is a regular centre (it is smooth on
the two line faces orthogonal to the second and to the third axis), and the line face orthogonal
to it misses it. -/
theorem projection_hypotheses :
    IsCompact (St 3 1) ∧ Convex ℝ (St 3 1) ∧ PlaneFaces (St 3 1) ∧
      IsRegularCentre (St 3 1) centre ∧ IsLineFace (St 3 1) baseFace ∧ centre ∉ baseFace := by
  obtain ⟨-, -, -, -, ⟨hc, hcv, -⟩, -⟩ := coneByIdempotents (n := 3) (d := 1) allowed31
  exact ⟨hc, hcv, modelPlane allowed31, isRegularCentre_centre, isLineFace_baseFace,
    centre_not_mem_baseFace⟩

/-- Setting the first row and column to zero, lifted to `ℝ × Mat 3`, has the three properties of
Remark 3.3: it takes the cone over `St 3 1` into itself, kills the lift of the centre and fixes the
lifted span of the line face `baseFace` pointwise. -/
theorem zeroFirstLift_spec :
    (∀ z ∈ liftCone (St 3 1), zeroFirstLift z ∈ liftCone (St 3 1)) ∧
      zeroFirstLift (liftPt centre) = 0 ∧ ∀ b ∈ spanLift baseFace, zeroFirstLift b = b := by
  have hcv : Convex ℝ (St 3 1) := (allowedPackage allowed31).convex_st
  refine ⟨fun z hz => ?_, ?_, fun b hb => ?_⟩
  · rcases (ProjectiveFaces.Homogeneous.mem_liftCone hcv).1 hz with rfl | ⟨t, ht, x, hx, rfl⟩
    · rw [map_zero]; exact zero_mem _
    have hN := zeroFirst_mem_posCone hx
    obtain ⟨hnn, hzero⟩ := tracePos allowed31 hN
    rw [map_smul, zeroFirstLift_apply]
    simp only [liftPt_snd]
    rcases hnn.lt_or_eq with hpos | h0
    · have : (htr (zeroFirst x), zeroFirst x) =
          htr (zeroFirst x) • liftPt ((htr (zeroFirst x))⁻¹ • zeroFirst x) := by
        refine Prod.ext ?_ ?_
        · simp [liftPt]
        · simp [liftPt, smul_smul, mul_inv_cancel₀ hpos.ne']
      rw [this, smul_smul]
      exact ProjectiveFaces.Homogeneous.smul_liftPt_mem (mul_nonneg ht.le hpos.le)
        (inv_smul_mem_St hN hpos)
    · rw [← h0, hzero h0.symm]
      rw [show ((0 : ℝ), (0 : Mat 3)) = 0 from rfl, smul_zero]
      exact (liftCone (St 3 1)).zero_mem
  · rw [zeroFirstLift_apply]
    simp [liftPt, zeroFirst_centre, htr_zero]
  · refine LinearMap.eqOn_span' (g := LinearMap.id) ?_ hb
    rintro _ ⟨x, hx, rfl⟩
    rw [zeroFirstLift_apply]
    simp only [liftPt_snd, zeroFirst_of_mem_baseFace hx, LinearMap.id_apply]
    exact Prod.ext hx.1.2 rfl

/-- **Remark 3.3, second paragraph.** In `St 3 1`, with centre `p` the projector onto the first
axis and `B` the line face on the other two axes, the projection `P` from `p` onto `E_B` is setting
the first row and column to zero (on the span of the cone), and it maps the cone onto the cone over
`B`. The line face `B'` on the plane `v₁ = v₂` misses `p` and contains the projectors `projA` onto
`(1, 1, 0)` and `eDiag 2` onto `(0, 0, 1)`. Their projected traces are `1/2` and `1`, and the
induced map `b ↦ P b / η(P b)` sends the midpoint of the two projectors to the average of their
images with weights `1/3` and `2/3`, which is not the midpoint of the images: the induced map is
not affine. -/
theorem midpointDistortion {h : Set (Mat 3) → (ℝ × Mat 3 →ₗ[ℝ] ℝ)}
    (hh : IsExposingFamily (St 3 1) h) :
    (∀ z ∈ spanLift (St 3 1), projection (St 3 1) h centre baseFace z = zeroFirstLift z) ∧
    projection (St 3 1) h centre baseFace '' (liftCone (St 3 1) : Set (ℝ × Mat 3)) =
      liftCone baseFace ∧
    IsLineFace (St 3 1) planeFace ∧ centre ∉ planeFace ∧
    projA ∈ Idem 3 1 ∧ eDiag 2 ∈ Idem 3 1 ∧ projA ∈ planeFace ∧ eDiag 2 ∈ planeFace ∧
    (projection (St 3 1) h centre baseFace (liftPt projA)).1 = 1 / 2 ∧
    (projection (St 3 1) h centre baseFace (liftPt (eDiag 2))).1 = 1 ∧
    normalizedImage (projection (St 3 1) h centre baseFace) (midpoint ℝ projA (eDiag 2)) =
      (1 / 3 : ℝ) • normalizedImage (projection (St 3 1) h centre baseFace) projA +
        (2 / 3 : ℝ) • normalizedImage (projection (St 3 1) h centre baseFace) (eDiag 2) ∧
    normalizedImage (projection (St 3 1) h centre baseFace) (midpoint ℝ projA (eDiag 2)) ≠
      midpoint ℝ (normalizedImage (projection (St 3 1) h centre baseFace) projA)
        (normalizedImage (projection (St 3 1) h centre baseFace) (eDiag 2)) := by
  obtain ⟨hK, hcv, hPl, hreg, hB, hpB⟩ := projection_hypotheses
  obtain ⟨hC, hp, hfix⟩ := zeroFirstLift_spec
  have hPZ : ∀ z ∈ spanLift (St 3 1), projection (St 3 1) h centre baseFace z = zeroFirstLift z :=
    fun z hz => ((uniquePositiveProjection hK hcv hPl hh hreg hB hpB).2.2.2 _ hC hp hfix z hz).symm
  have hA : projA ∈ St 3 1 := (allowedPackage allowed31).idem_subset_st projA_mem_idem
  have hE : eDiag 2 ∈ St 3 1 := (allowedPackage allowed31).idem_subset_st (eDiag_mem_idem 2)
  have hM : midpoint ℝ projA (eDiag 2) ∈ St 3 1 := hcv.midpoint_mem hA hE
  have hmid : midpoint ℝ projA (eDiag 2) = (1 / 2 : ℝ) • (projA + eDiag 2) := by
    rw [midpoint_eq_smul_add]; norm_num
  -- the projected lifts
  have hPa : projection (St 3 1) h centre baseFace (liftPt projA) =
      ((1 / 2 : ℝ), (1 / 2 : ℝ) • eDiag 1) := by
    rw [hPZ _ (liftPt_mem_spanLift hA), zeroFirstLift_apply, liftPt_snd, zeroFirst_projA]
    refine Prod.ext ?_ rfl
    show htr ((1 / 2 : ℝ) • eDiag 1) = 1 / 2
    rw [← htrL_apply, map_smul, htrL_apply, htr_eDiag]; norm_num
  have hPb : projection (St 3 1) h centre baseFace (liftPt (eDiag 2)) = ((1 : ℝ), eDiag 2) := by
    rw [hPZ _ (liftPt_mem_spanLift hE), zeroFirstLift_apply, liftPt_snd, zeroFirst_e2, htr_eDiag]
  have hPm : projection (St 3 1) h centre baseFace (liftPt (midpoint ℝ projA (eDiag 2))) =
      ((3 / 4 : ℝ), (1 / 4 : ℝ) • eDiag 1 + (1 / 2 : ℝ) • eDiag 2) := by
    rw [hPZ _ (liftPt_mem_spanLift hM), zeroFirstLift_apply, liftPt_snd, hmid, map_smul, map_add,
      zeroFirst_projA, zeroFirst_e2]
    refine Prod.ext ?_ ?_
    · show htr _ = _
      rw [← htrL_apply]
      simp only [map_smul, map_add, htrL_apply, htr_eDiag, smul_eq_mul]
      norm_num
    · show _ = _
      simp only [smul_add, smul_smul]
      norm_num
  have hna : normalizedImage (projection (St 3 1) h centre baseFace) projA = eDiag 1 := by
    rw [normalizedImage, hPa]; simp [smul_smul]
  have hnb : normalizedImage (projection (St 3 1) h centre baseFace) (eDiag 2) = eDiag 2 := by
    rw [normalizedImage, hPb]; simp
  have hnm : normalizedImage (projection (St 3 1) h centre baseFace) (midpoint ℝ projA (eDiag 2)) =
      (1 / 3 : ℝ) • eDiag 1 + (2 / 3 : ℝ) • eDiag 2 := by
    rw [normalizedImage, hPm]
    simp only [smul_add, smul_smul]
    norm_num
  refine ⟨hPZ, (projection_spec hK hcv hPl hh hreg hB hpB).2.2.2.2,
    (isLineFace_iff allowed31).2 ⟨projR, projR_mem_idem, rfl⟩, ?_, projA_mem_idem,
    eDiag_mem_idem 2, ⟨hA, hinner_projA_projR⟩, ⟨hE, hinner_e2_projR⟩, by rw [hPa], by rw [hPb],
    ?_, ?_⟩
  · intro h'
    have h0 : hinner centre projR = 0 := h'.2
    rw [hinner_centre_projR] at h0
    norm_num at h0
  · rw [hnm, hna, hnb]
  · rw [hnm, hna, hnb, midpoint_eq_smul_add]
    intro heq
    have := congrArg (fun A : Mat 3 => (A 2 2).1.re) heq
    simp [e1_ne_e2_entry] at this
    norm_num at this

end ProjectiveFaces.ProjExample
