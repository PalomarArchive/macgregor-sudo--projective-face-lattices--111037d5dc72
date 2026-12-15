module

public import ProjectiveFaces.PointwiseExamples.QuarticLift

/-!
# Example 8.1: moving the point over `e₂` to the point over any `w`

A local graph is carried by an affine isomorphism `x ↦ Lx + c` (`isGraphAt_affine`). A
reflection `R = 1 − 2nnᵀ/|n|²` of `ℝ³` acts on the trace-one symmetric matrices by
`X ↦ RXRᵀ`, an affine map of the coordinates; with the last coordinate kept, it carries
`M_{h∘ψ}` onto `M_h` (`ψ` the action in coordinates) and the point over `e₂` to the point over
`Re₂`. With `n = w − e₂` (and `w₂ ≤ 0`), `Re₂ = w`.
-/

@[expose] public section

noncomputable section

open ProjectiveFacesTargets
open scoped ContDiff Matrix

namespace ProjectiveFaces.PointwiseExamples

/-- An affine isomorphism carries a local graph to a local graph with the same function. -/
theorem isGraphAt_affine {N m b : ℕ} {j : WithTop ℕ∞} {M : Set (U N)} {p : U N}
    {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)}
    (L : U N ≃L[ℝ] U N) (c : U N) (hG : IsGraphAt j M p A Ω f W) :
    IsGraphAt j ((fun x => L x + c) '' M) (L p + c) (L.symm.trans A) Ω f
      ((fun x => L x + c) '' W) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hG
  have hT : IsOpenMap (fun x => L x + c) :=
    (isOpenMap_add_right c).comp L.toHomeomorph.isOpenMap
  have hinj : Function.Injective (fun x => L x + c) :=
    fun x y hxy => L.injective (add_right_cancel hxy)
  refine ⟨h1, h2, h3, h4, h5, hT _ h6, ⟨p, h7, rfl⟩, ?_⟩
  rw [← Set.image_inter hinj, h8, Set.image_image]
  refine Set.image_congr fun s _ => ?_
  simp only [map_add, ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm]
  abel

/-- `3 × 3` real matrices. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The coordinates `(X₀₀, X₁₁, X₀₁, X₀₂, X₁₂)` of a matrix. -/
def enc (X : M3) : U 5 := ![X 0 0, X 1 1, X 0 1, X 0 2, X 1 2]

/-- The symmetric trace-zero matrix with coordinates `z`. -/
def decL (z : U 5) : M3 := !![z 0, z 2, z 3; z 2, z 1, z 4; z 3, z 4, -z 0 - z 1]

/-- The matrix `e₂e₂ᵀ`. -/
def dec0 : M3 := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

theorem enc_add (X Y : M3) : enc (X + Y) = enc X + enc Y := by
  funext i; fin_cases i <;> simp [enc]

theorem enc_decL (z : U 5) : enc (decL z) = z := by funext i; fin_cases i <;> rfl

theorem decL_enc {S : M3} (hS : Sᵀ = S) (htr : S.trace = 0) : decL (enc S) = S := by
  have hs : ∀ i j, S j i = S i j := fun i j => by
    have := congrFun (congrFun hS i) j; simpa using this
  have ht : S 2 2 = -S 0 0 - S 1 1 := by
    simp [Matrix.trace, Fin.sum_univ_three] at htr; linarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [decL, enc, ht] <;>
    first | exact hs _ _ | exact (hs _ _).symm

/-- The linear part `z ↦ (R decL(z) Rᵀ)` of the action of `R` in coordinates. -/
def psiC (R : M3) : U 5 →L[ℝ] U 5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => enc (R * decL z * Rᵀ)
      map_add' := fun z w => by
        rw [show decL (z + w) = decL z + decL w by
          ext i j; fin_cases i <;> fin_cases j <;> simp [decL]; ring]
        rw [Matrix.mul_add, Matrix.add_mul, enc_add]
      map_smul' := fun c z => by
        rw [show decL (c • z) = c • decL z by
          ext i j; fin_cases i <;> fin_cases j <;> simp [decL]; ring]
        rw [Matrix.mul_smul, Matrix.smul_mul]
        funext i; fin_cases i <;> simp [enc] }

theorem psiC_apply (R : M3) (z : U 5) : psiC R z = enc (R * decL z * Rᵀ) := rfl

/-- The constant part of the action. -/
def c5 (R : M3) : U 5 := enc (R * dec0 * Rᵀ)

section Involution

variable {R : M3} (hRs : Rᵀ = R) (hR2 : R * R = 1)
include hRs hR2

theorem psiC_psiC (z : U 5) : psiC R (psiC R z) = z := by
  set D := decL z
  have hD : Dᵀ = D := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hS : (R * D * Rᵀ)ᵀ = R * D * Rᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hD, Matrix.mul_assoc]
  have htr : (R * D * Rᵀ).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRs, hR2, Matrix.one_mul]
    simp [D, decL, Matrix.trace, Fin.sum_univ_three]
  rw [psiC_apply, psiC_apply, decL_enc hS htr, hRs]
  rw [show R * (R * D * R) * R = (R * R) * D * (R * R) by simp only [Matrix.mul_assoc], hR2,
    Matrix.one_mul, Matrix.mul_one]
  exact enc_decL z

theorem mulVec_unit {v : U 3} (hv : v ∈ unitSphere 3) : R *ᵥ v ∈ unitSphere 3 := by
  have e : ∀ x : U 3, ∑ i, x i ^ 2 = x ⬝ᵥ x := fun x => by simp [dotProduct, sq]
  simp only [unitSphere, Set.mem_ofPred_eq, e] at hv ⊢
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRs, Matrix.mulVec_mulVec, hR2,
    Matrix.one_mulVec, hv]

omit hRs in
theorem mulVec_mulVec_self (v : U 3) : R *ᵥ (R *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, hR2, Matrix.one_mulVec]

/-- The linear part `x ↦ (ψ(x₀, …, x₄), x₅)` of the action on `ℝ⁶`; an involution. -/
def bigL : U 6 ≃L[ℝ] U 6 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => pt (psiC R (first5 x)) (x 5)
      invFun := fun x => pt (psiC R (first5 x)) (x 5)
      map_add' := fun x y => by funext i; fin_cases i <;> simp [pt]
      map_smul' := fun c x => by funext i; fin_cases i <;> simp [pt]
      left_inv := fun x => by
        simp only [first5_pt, psiC_psiC hRs hR2]
        funext i; fin_cases i <;> rfl
      right_inv := fun x => by
        simp only [first5_pt, psiC_psiC hRs hR2]
        funext i; fin_cases i <;> rfl }

theorem bigL_apply (x : U 6) : bigL hRs hR2 x = pt (psiC R (first5 x)) (x 5) := rfl

end Involution

theorem pt_add (z z' : U 5) (y y' : ℝ) : pt z y + pt z' y' = pt (z + z') (y + y') := by
  funext i; fin_cases i <;> simp [pt]

theorem psi_vero (R : M3) {v : U 3} (hv : v ∈ unitSphere 3) :
    psiC R (veroCoord v) + c5 R = veroCoord (R *ᵥ v) := by
  simp only [unitSphere, Set.mem_ofPred_eq, Fin.sum_univ_three] at hv
  have h1 : decL (veroCoord v) + dec0 = Matrix.vecMulVec v v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [decL, dec0, veroCoord, Matrix.vecMulVec] <;>
      nlinarith
  have h2 : R * Matrix.vecMulVec v v * Rᵀ = Matrix.vecMulVec (R *ᵥ v) (R *ᵥ v) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec, Fin.sum_univ_three]
    ring
  rw [psiC_apply, c5, ← enc_add, ← Matrix.add_mul, ← Matrix.mul_add, h1, h2]
  funext i; fin_cases i <;> simp [enc, veroCoord, Matrix.vecMulVec, sq]

/-- The reflection `R = 1 − 2nnᵀ/|n|²`, `n = w − e₂`, written with `|n|² = 2 − 2w₂` (valid for
unit `w`). -/
def house (w : U 3) : M3 :=
  Matrix.of fun i j => (1 : M3) i j - 2 * ![w 0, w 1, w 2 - 1] i * ![w 0, w 1, w 2 - 1] j /
    (2 - 2 * w 2)

theorem house_symm (w : U 3) : (house w)ᵀ = house w := by
  ext i j; simp [house, Matrix.one_apply, eq_comm]; ring

theorem house_sq {w : U 3} (hw : w ∈ unitSphere 3) (hw2 : w 2 ≤ 0) :
    house w * house w = 1 := by
  simp only [unitSphere, Set.mem_ofPred_eq, Fin.sum_univ_three] at hw
  have hs : (2 - 2 * w 2) ≠ 0 := by linarith
  have hs1 : (1 - w 2) ≠ 0 := by linarith
  have hs2 : (1 - w 2 * 2 + w 2 ^ 2) ≠ 0 := by nlinarith
  have key : ∀ i j : Fin 3, (house w * house w) i j = (1 : M3) i j +
      4 * ![w 0, w 1, w 2 - 1] i * ![w 0, w 1, w 2 - 1] j * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 - 1) /
        (2 - 2 * w 2) ^ 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [house, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      field_simp <;> ring
  ext i j
  rw [key, hw]; simp

theorem house_e2 {w : U 3} (hw2 : w 2 ≤ 0) : house w *ᵥ Pi.single 2 1 = w := by
  have hs : (2 - 2 * w 2) ≠ 0 := by linarith
  have hs1 : (1 - w 2) ≠ 0 := by linarith
  have hs2 : (-1 + w 2) ≠ 0 := by linarith
  funext i
  fin_cases i <;> simp [house, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] <;>
    field_simp <;> ring

/-- `h(z) = z₀²`: on `M` the last coordinate `u₀⁴` is `X₀₀²`. -/
def hq (z : U 5) : ℝ := z 0 ^ 2

/-- The function of the moved graph. -/
def moveH (w : U 3) (z : U 5) : ℝ := hq (psiC (house w) z + c5 (house w))

theorem contDiff_moveH (w : U 3) : ContDiff ℝ ∞ (moveH w) := by
  have h1 : ContDiff ℝ ∞ (fun z => psiC (house w) z + c5 (house w)) :=
    (psiC (house w)).contDiff.add contDiff_const
  exact (contDiff_pi.mp h1 0).pow 2

/-- At the point over each unit `w` with `w₂ ≤ 0`, `M_{hq}` is locally the graph of
`liftF (moveH w)`. -/
theorem move_graph {w : U 3} (hw : w ∈ unitSphere 3) (hw2 : w 2 ≤ 0) :
    GraphAt ∞ (liftH hq) (pt (veroCoord w) (hq (veroCoord w))) 2 4 (liftF (moveH w)) := by
  set R := house w
  have hRs : Rᵀ = R := house_symm w
  have hR2 : R * R = 1 := house_sq hw hw2
  have hG := isGraphAt_affine (bigL hRs hR2) (pt (c5 R) 0) (lift_isGraph (contDiff_moveH w))
  have key : ∀ v ∈ unitSphere 3, bigL hRs hR2 (pt (veroCoord v) (moveH w (veroCoord v))) +
      pt (c5 R) 0 = pt (veroCoord (R *ᵥ v)) (hq (veroCoord (R *ᵥ v))) := by
    intro v hv
    rw [bigL_apply, first5_pt, pt_add, psi_vero R hv]
    congr 1
    simp only [moveH, pt, add_zero]
    simp [psi_vero R hv, R]
  have himg : (fun x => bigL hRs hR2 x + pt (c5 R) 0) '' liftH (moveH w) = liftH hq := by
    ext x
    simp only [liftH, Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨R *ᵥ v, mulVec_unit hRs hR2 hv, (key v hv).symm⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨R *ᵥ u, mulVec_unit hRs hR2 hu, ?_⟩
      rw [key _ (mulVec_unit hRs hR2 hu), mulVec_mulVec_self hR2]
  have hbase : bigL hRs hR2 (pt 0 (moveH w 0)) + pt (c5 R) 0 =
      pt (veroCoord w) (hq (veroCoord w)) := by
    have := key (Pi.single 2 1) (by simp [unitSphere, Fin.sum_univ_three])
    rw [veroCoord_e2, house_e2 hw2] at this
    exact this
  rw [himg, hbase] at hG
  exact ⟨_, _, _, hG⟩

end ProjectiveFaces.PointwiseExamples
