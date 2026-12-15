module

public import ProjectiveFaces.Glue.Bridge

/-!
# Theorem 4.5 on the plane face of three frame points, in frame coordinates

For frame indices `i < j < k`, Theorem 4.5 (`ProjectiveFaces.PlaneMap.triangleConeEquiv`) on the
plane face `F_{ijk}`, with the triangle and exposing family of `planeBridge`, gives linear maps
`F, S, T` of the side spaces `X_{ij}, X_{ik}, X_{jk}` onto `D = coef d` such that the array
`tmat F S T v` with diagonal `(v_i, v_j, v_k)` and upper entries `F(v_{ij}), S(v_{ik}),
conj T(v_{jk})` carries the cone over `F_{ijk}` onto the positive cone of order three
(`tripleGlued`). In particular extreme points of `F_{ijk}` go to rank-one arrays, and every
trace-one idempotent of order three is reached.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Glue

open Set Module Order
open ProjectiveFacesTargets (U Flat Face Coef Mat cconj coef Idem PosCone Allowed)
open ProjectiveFaces.Homogeneous ProjectiveFaces.Incidence ProjectiveFaces.Frame
  ProjectiveFaces.Compression ProjectiveFaces.Minors ProjectiveFaces.Herm
open ProjectiveFaces.Projection (spanLift IsExposingFamily)
open ProjectiveFaces.Triangle (IsTriangle side vcoord sideSpace triangleEquiv)
open ProjectiveFaces.PlaneMap (upperMat)

set_option linter.unusedSectionVars false

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}
  {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {e : Fin n → U N} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}

/-- The array of order three of a coordinate vector on the indices `i < j < k`. -/
def tmat {i j k : Fin n} (hij : i < j) (hik : i < k) (hjk : j < k)
    (F : sideSp hf p a i j →ₗ[ℝ] Coef) (S : sideSp hf p a i k →ₗ[ℝ] Coef)
    (T : sideSp hf p a j k →ₗ[ℝ] Coef) (v : FrameDom hf p a) : Mat 3 :=
  upperMat ![v.1 i, v.1 j, v.1 k] (F (v.2 ⟨(i, j), hij⟩)) (S (v.2 ⟨(i, k), hik⟩))
    (cconj (T (v.2 ⟨(j, k), hjk⟩)))

namespace Ctx

variable (C : Ctx hf r p e a)
include C

theorem side_mem_spanLift {i j : Fin n} {x : ℝ × U N} (hx : x ∈ sideSp hf p a i j) :
    x ∈ spanLift K :=
  spanLift_mono (face_subset hf _) hx.1.1

theorem vertex_mem_spanLiftK (i : Fin n) : liftPt (e i) ∈ spanLift K :=
  liftPt_mem (vertex_extreme hf (C.hF.vertex i)).1

/-- The frame coordinates of a combination of three vertices and their three side vectors. -/
theorem crd_three {i j k : Fin n} (hij : i < j) (hik : i < k) (hjk : j < k) (c : Fin 3 → ℝ)
    {w x y : ℝ × U N} (hw : w ∈ sideSp hf p a i j) (hx : x ∈ sideSp hf p a i k)
    (hy : y ∈ sideSp hf p a j k) (hz : c 0 • liftPt (e i) + c 1 • liftPt (e j) +
      c 2 • liftPt (e k) + (w + x + y) ∈ spanLift K) :
    let v := C.crd ⟨_, hz⟩
    v.1 i = c 0 ∧ v.1 j = c 1 ∧ v.1 k = c 2 ∧ (v.2 ⟨(i, j), hij⟩ : ℝ × U N) = w ∧
      (v.2 ⟨(i, k), hik⟩ : ℝ × U N) = x ∧ (v.2 ⟨(j, k), hjk⟩ : ℝ × U N) = y := by
  intro v
  have hsplit : (⟨_, hz⟩ : spanLift K) =
      c 0 • ⟨liftPt (e i), C.vertex_mem_spanLiftK i⟩ + c 1 • ⟨liftPt (e j), C.vertex_mem_spanLiftK j⟩ +
      c 2 • ⟨liftPt (e k), C.vertex_mem_spanLiftK k⟩ +
      (⟨w, C.side_mem_spanLift hw⟩ + ⟨x, C.side_mem_spanLift hx⟩ + ⟨y, C.side_mem_spanLift hy⟩) :=
    Subtype.ext rfl
  have hv : v = c 0 • (Pi.single i 1, 0) + c 1 • (Pi.single j 1, 0) + c 2 • (Pi.single k 1, 0) +
      ((0, Pi.single (⟨(i, j), hij⟩ : Pair n) ⟨w, hw⟩) +
        (0, Pi.single (⟨(i, k), hik⟩ : Pair n) ⟨x, hx⟩) +
        (0, Pi.single (⟨(j, k), hjk⟩ : Pair n) ⟨y, hy⟩)) := by
    simp only [v, hsplit, map_add, map_smul, C.crd_vertex]
    rw [C.crd_side hij hw, C.crd_side hik hx, C.crd_side hjk hy]
  have hij' := hij.ne
  have hik' := hik.ne
  have hjk' := hjk.ne
  have p1 : (⟨(i, j), hij⟩ : Pair n) ≠ ⟨(i, k), hik⟩ := by
    intro h; have := congrArg (fun q : Pair n => q.1.2) h; exact hjk' this
  have p2 : (⟨(i, j), hij⟩ : Pair n) ≠ ⟨(j, k), hjk⟩ := by
    intro h; have := congrArg (fun q : Pair n => q.1.1) h; exact hij' this
  have p3 : (⟨(i, k), hik⟩ : Pair n) ≠ ⟨(j, k), hjk⟩ := by
    intro h; have := congrArg (fun q : Pair n => q.1.1) h; exact hij' this
  rw [hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hij', hik']
  · simp [hij'.symm, hjk']
  · simp [hik'.symm, hjk'.symm]
  · simp [Pi.single_eq_of_ne p1, Pi.single_eq_of_ne p2]
  · simp [Pi.single_eq_of_ne p1.symm, Pi.single_eq_of_ne p3]
  · simp [Pi.single_eq_of_ne p2.symm, Pi.single_eq_of_ne p3.symm]

omit C in
theorem comp_equiv_onto {M M' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M']
    [Module ℝ M'] {d : ℕ} (L : M →ₗ[ℝ] Coef) (eq : M' ≃ₗ[ℝ] M)
    (hL : Function.Injective L ∧ Set.range L = coef d) :
    Function.Injective (L ∘ₗ eq.toLinearMap) ∧ Set.range (L ∘ₗ eq.toLinearMap) = coef d := by
  refine ⟨hL.1.comp eq.injective, ?_⟩
  rw [LinearMap.coe_comp, Set.range_comp, LinearEquiv.coe_coe, eq.surjective.range_eq, Set.image_univ, hL.2]

/-- **Theorem 4.5 on the plane face of the frame points `i < j < k`, in frame coordinates.** -/
theorem tripleGlued {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    ∃ d', Allowed 3 d' ∧ ∃ (F : sideSp hf p a i j →ₗ[ℝ] Coef) (S : sideSp hf p a i k →ₗ[ℝ] Coef)
      (T : sideSp hf p a j k →ₗ[ℝ] Coef),
      (Function.Injective F ∧ Set.range F = coef d') ∧
      (Function.Injective S ∧ Set.range S = coef d') ∧
      (Function.Injective T ∧ Set.range T = coef d') ∧
      (∀ (b : P) (x : U N) (hx : (hf (pt ℒ b)).1 = {x}), pt ℒ b ≤ cflatP ℒ p {i, j, k} →
        tmat hij (hij.trans hjk) hjk F S T
          (C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩) ∈ rankOne 3 d') ∧
      (∀ A ∈ Idem 3 d', ∃ (z : ℝ × U N) (hz : z ∈ spanLift K),
        z ∈ liftCone (hf (cflatP ℒ p {i, j, k})).1 ∧
          tmat hij (hij.trans hjk) hjk F S T (C.crd ⟨z, hz⟩) = A) := by
  have hik := hij.trans hjk
  have := isModularLattice C.hP
  obtain ⟨h', hh, hT, hs0, hs1, hs2, hv0, hv1, hv2⟩ := C.planeBridge hij.ne hik.ne hjk.ne
  set Q := cflatP ℒ p {i, j, k}
  have hQ : height Q = 3 := by
    have h3 := height_eq_of_rank C.hd (rank_cflatP C.hP C.hd C.hF {i, j, k})
    rw [h3, Finset.card_insert_of_notMem (by simp [hij.ne, hik.ne]),
      Finset.card_pair hjk.ne]; rfl
  set Pl := (hf Q).1
  have hPc := face_compact hf C.hKc Q
  have hPv := face_convex hf Q
  have hPP := planeRestriction C.hP C.hKc hf hQ
  set t : Fin 3 → U N := ![e i, e j, e k]
  have hX2 : sideSpace Pl h' t 2 = sideSp hf p a i j := by
    show spanLift (side Pl t 2) ⊓ LinearMap.ker (vcoord Pl h' t 0) ⊓
      LinearMap.ker (vcoord Pl h' t 1) = _
    rw [hs2, hv0, hv1]; rfl
  have hX1 : sideSpace Pl h' t 1 = sideSp hf p a i k := by
    show spanLift (side Pl t 1) ⊓ LinearMap.ker (vcoord Pl h' t 2) ⊓
      LinearMap.ker (vcoord Pl h' t 0) = _
    rw [hs1, hv2, hv0, inf_right_comm]; rfl
  have hX0 : sideSpace Pl h' t 0 = sideSp hf p a j k := by
    show spanLift (side Pl t 0) ⊓ LinearMap.ker (vcoord Pl h' t 1) ⊓
      LinearMap.ker (vcoord Pl h' t 2) = _
    rw [hs0, hv1, hv2]; rfl
  obtain ⟨d', hA, -, F0, S0, T0, Φ, hF0, hS0, hT0, hΦ, hC⟩ :=
    ProjectiveFaces.PlaneMap.triangleConeEquiv hPc hPv hPP hh hT
  let eZ := LinearEquiv.ofEq _ _ hX2.symm
  let eX := LinearEquiv.ofEq _ _ hX1.symm
  let eY := LinearEquiv.ofEq _ _ hX0.symm
  refine ⟨d', hA, F0 ∘ₗ eZ.toLinearMap, S0 ∘ₗ eX.toLinearMap, T0 ∘ₗ eY.toLinearMap,
    comp_equiv_onto _ _ hF0, comp_equiv_onto _ _ hS0, comp_equiv_onto _ _ hT0, ?_, ?_⟩
  all_goals
    have key : ∀ (z : ℝ × U N) (hzP : z ∈ spanLift Pl) (hzK : z ∈ spanLift K),
        tmat hij hik hjk (F0 ∘ₗ eZ.toLinearMap) (S0 ∘ₗ eX.toLinearMap) (T0 ∘ₗ eY.toLinearMap)
          (C.crd ⟨z, hzK⟩) = Φ ⟨z, hzP⟩ := by
      intro z hzP hzK
      set q := triangleEquiv hPc hPv hPP hh hT ⟨z, hzP⟩
      have hq : (triangleEquiv hPc hPv hPP hh hT).symm q = ⟨z, hzP⟩ := by simp [q]
      have hzq : z = q.1 0 • liftPt (e i) + q.1 1 • liftPt (e j) + q.1 2 • liftPt (e k) +
          ((q.2.2.2 : ℝ × U N) + q.2.1 + q.2.2.1) := by
        have h1 : (((triangleEquiv hPc hPv hPP hh hT).symm q : spanLift Pl) : ℝ × U N) = z :=
          congrArg Subtype.val hq
        rw [← h1]
        show ∑ l, q.1 l • liftPt (t l) + ∑ l, (![(q.2.2.1 : ℝ × U N), q.2.1, q.2.2.2] l) = _
        simp only [Fin.sum_univ_three]
        simp [t]
        abel
      have hw : (q.2.2.2 : ℝ × U N) ∈ sideSp hf p a i j := hX2 ▸ q.2.2.2.2
      have hx : (q.2.1 : ℝ × U N) ∈ sideSp hf p a i k := hX1 ▸ q.2.1.2
      have hy : (q.2.2.1 : ℝ × U N) ∈ sideSp hf p a j k := hX0 ▸ q.2.2.1.2
      have hzK' := hzK
      rw [hzq] at hzK'
      obtain ⟨c0, c1, c2, cw, cx, cy⟩ := C.crd_three hij hik hjk q.1 hw hx hy hzK'
      have hcrd : C.crd ⟨z, hzK⟩ = C.crd ⟨_, hzK'⟩ := by congr 1; exact Subtype.ext hzq
      rw [← hq, hΦ, hcrd]
      simp only [tmat, c0, c1, c2]
      have ew : eZ ((C.crd ⟨_, hzK'⟩).2 ⟨(i, j), hij⟩) = q.2.2.2 := Subtype.ext cw
      have ex : eX ((C.crd ⟨_, hzK'⟩).2 ⟨(i, k), hik⟩) = q.2.1 := Subtype.ext cx
      have ey : eY ((C.crd ⟨_, hzK'⟩).2 ⟨(j, k), hjk⟩) = q.2.2.1 := Subtype.ext cy
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, ew, ex, ey]
      congr 1
      funext l; fin_cases l <;> rfl
  · intro b x hx hb
    have hxe : x ∈ Pl.extremePoints ℝ := extreme_of_le hf hx (pt_le_iff.1 hb)
    have hxP : liftPt x ∈ spanLift Pl := Submodule.subset_span (mem_image_of_mem _ hxe.1)
    rw [key _ hxP]
    exact rankOne_of_extreme hPv hA Φ hC hxe hxP
  · intro A hAI
    have hAH : A ∈ hermSub 3 d' := hAI.1
    set w := Φ.symm ⟨A, hAH⟩
    have hwc : (w : ℝ × U N) ∈ liftCone Pl := (hC w).2 (by simpa [w] using idem_mem_posCone hA hAI)
    have hwK : (w : ℝ × U N) ∈ spanLift K := spanLift_mono (face_subset hf Q) w.2
    refine ⟨w, hwK, hwc, ?_⟩
    rw [key _ w.2 hwK]
    simp [w]

end Ctx

end ProjectiveFaces.Glue
