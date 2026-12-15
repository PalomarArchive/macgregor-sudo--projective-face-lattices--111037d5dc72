module

public import ProjectiveFaces.Triangle.Basic

/-!
# The decomposition along a triangle (Lemma 4.1): proofs

For a triangle `e` in a compact convex set whose faces form a projective plane:

* at each vertex `e k`, the tangent span of a side through it is the kernel of the third vertex
  coordinate on that side's lifted span (`isTangentSpan_side`), which gives the paper's
  implication (4.1) (`sideSupport`);
* the deletion map `P_k` keeps the two vertex coordinates of the opposite side and its side
  coordinate and kills the rest (`deletion_decomp`);
* every vector of `E_K` is the sum of its three vertex terms and three side terms, uniquely
  (`exists_decomp`, `vcoord_decomp`, `sideCoord_decomp`);
* each side space has dimension `d`, where `dim K = 3d + 2` (`finrank_sideSpace`).
-/

@[expose] public section

namespace ProjectiveFaces.Triangle

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Projection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- Cutting a subspace by the kernel of a functional that is nonzero on it lowers the dimension
by one. -/
theorem finrank_inf_ker_add_one {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (A : Submodule ℝ M) (f : M →ₗ[ℝ] ℝ) {v : M} (hv : v ∈ A) (hfv : f v ≠ 0) :
    finrank ℝ (A ⊓ LinearMap.ker f : Submodule ℝ M) + 1 = finrank ℝ A := by
  have hv0 : v ≠ 0 := fun h => hfv (by simp [h])
  have hsup : (A ⊓ LinearMap.ker f) ⊔ Submodule.span ℝ {v} = A := by
    apply le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hv))
    intro z hz
    have key : z - (f z / f v) • v ∈ A ⊓ LinearMap.ker f := by
      refine ⟨A.sub_mem hz (A.smul_mem _ hv), ?_⟩
      show f (z - (f z / f v) • v) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv, sub_self]
    convert Submodule.add_mem_sup key
      (Submodule.smul_mem _ (f z / f v) (Submodule.mem_span_singleton_self v)) using 1
    abel
  have hinf : (A ⊓ LinearMap.ker f) ⊓ Submodule.span ℝ {v} = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨-, hz⟩, hz'⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz'
    have : c * f v = 0 := by simpa using hz
    rcases mul_eq_zero.1 this with hc | hc
    · simp [hc]
    · exact absurd hc hfv
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ LinearMap.ker f) (Submodule.span ℝ {v})
  rw [hsup, hinf, finrank_bot, finrank_span_singleton hv0] at h1
  omega

/-- Membership in a side space: in the lifted span of the side, and killed by the vertex
coordinates of the two other vertices. -/
theorem mem_sideSpace_iff {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} {e : Fin 3 → V} {k : Fin 3}
    {s : ℝ × V} :
    s ∈ sideSpace K h e k ↔ s ∈ spanLift (side K e k) ∧ ∀ j, j ≠ k → vcoord K h e j s = 0 := by
  constructor
  · rintro ⟨⟨hs0, hs1⟩, hs2⟩
    refine ⟨hs0, fun j hj => ?_⟩
    rcases fin3_ne j k hj with rfl | rfl
    · exact hs1
    · exact hs2
  · rintro ⟨hs0, hs⟩
    exact ⟨⟨hs0, hs _ (fin3_succ_ne k)⟩, hs _ (fin3_succ_succ_ne k)⟩

/-- A sum over `Fin 3` omitting the index `k`. -/
theorem sum_fin3_ite_ne {M : Type*} [AddCommMonoid M] (k : Fin 3) (g : Fin 3 → M) :
    ∑ j, (if j = k then 0 else g j) = g (k + 1) + g (k + 2) := by
  fin_cases k <;> simp [Fin.sum_univ_three] <;> exact add_comm _ _

theorem sum_fin3_rot {M : Type*} [AddCommMonoid M] (k : Fin 3) (g : Fin 3 → M) :
    ∑ j, g j = g k + g (k + 1) + g (k + 2) := by
  fin_cases k <;> simp [Fin.sum_univ_three] <;> abel_nf

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {e : Fin 3 → V} (hT : IsTriangle K e)
include hK hcv hP hh hT

/-- **Tangent spans at a vertex.** For distinct `j, k` and the third index `m`, the tangent span
of the side opposite `e j` at its vertex `e k` is the kernel of `a_m` on that side's lifted span.
(Proof of Lemma 4.1: "at `e₃` the tangent spans of `L₁₃` and `L₂₃` are the kernels of `a₁` and
`a₂` there".) -/
theorem isTangentSpan_side {j k m : Fin 3} (hjk : j ≠ k) (hmj : m ≠ j) (hmk : m ≠ k) :
    IsTangentSpan (side K e j) (e k)
      (spanLift (side K e j) ⊓ LinearMap.ker (vcoord K h e m)) := by
  have hL := side_isLineFace hK hcv hP hT j
  have hek : e k ∈ side K e j ∩ K.extremePoints ℝ :=
    ⟨mem_side_of_ne hK hcv hP hT (Ne.symm hjk), hT.1 k⟩
  obtain ⟨f, hf⟩ := ProjectiveFaces.Regular.exists_support_of_mem hK hcv hP hL hek
  have hT0 := ProjectiveFaces.AllCentres.tangentSpan_of_extreme hK hcv hP hL hek hf
  have hle : tangentSpan (side K e j) (e k) f ≤
      spanLift (side K e j) ⊓ LinearMap.ker (vcoord K h e m) := by
    intro t ht
    refine ⟨hT0.2.1 ht, ?_⟩
    exact hT0.2.2.2 (vcoord K h e m)
      (fun x hx => vcoord_nonneg hK hcv hP hh hT m (liftPt_mem_liftCone (lf_subset hL hx)))
      (vcoord_of_ne hK hcv hP hh hT (Ne.symm hmk)) t ht
  have hfr := finrank_inf_ker_add_one (spanLift (side K e j)) (vcoord K h e m)
    (v := liftPt (e m)) (Submodule.subset_span (mem_image_of_mem _
      (mem_side_of_ne hK hcv hP hT hmj)))
    (by rw [vcoord_self hK hcv hP hh hT]; norm_num)
  have heq : tangentSpan (side K e j) (e k) f =
      spanLift (side K e j) ⊓ LinearMap.ker (vcoord K h e m) := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have := hT0.2.2.1
    omega
  exact heq ▸ hT0

/-- **Implication (4.1) of the paper.** For distinct `j, k` and the third index `m`: a linear
functional `f`, nonnegative on the cone over the side opposite `e j` and vanishing at `(1, e k)`,
equals `f (1, e m) · a_m` on the lifted span of that side. -/
theorem sideSupport {j k m : Fin 3} (hjk : j ≠ k) (hmj : m ≠ j) (hmk : m ≠ k)
    (f : ℝ × V →ₗ[ℝ] ℝ) (hf : ∀ z ∈ liftCone (side K e j), 0 ≤ f z)
    (hfk : f (liftPt (e k)) = 0) {z : ℝ × V} (hz : z ∈ spanLift (side K e j)) :
    f z = f (liftPt (e m)) * vcoord K h e m z := by
  have hTS := isTangentSpan_side hK hcv hP hh hT hjk hmj hmk
  have hem : liftPt (e m) ∈ spanLift (side K e j) :=
    Submodule.subset_span (mem_image_of_mem _ (mem_side_of_ne hK hcv hP hT hmj))
  have hw : z - vcoord K h e m z • liftPt (e m) ∈
      spanLift (side K e j) ⊓ LinearMap.ker (vcoord K h e m) := by
    refine ⟨Submodule.sub_mem _ hz (Submodule.smul_mem _ _ hem), ?_⟩
    simp [vcoord_self hK hcv hP hh hT]
  have h0 := hTS.2.2.2 f (fun x hx => hf _ (liftPt_mem_liftCone hx)) hfk _ hw
  rw [map_sub, map_smul, smul_eq_mul] at h0
  linarith

/-! ### The deletion maps -/

theorem deletion_spec (k : Fin 3) :
    (∀ z ∈ spanLift K, deletion K h e k z ∈ spanLift (side K e k) ∧
      z - deletion K h e k z ∈ centreSpace K h (e k)) ∧
    (∀ b ∈ spanLift (side K e k), deletion K h e k b = b) ∧
    (∀ w ∈ centreSpace K h (e k), deletion K h e k w = 0) := by
  obtain ⟨s1, s2, s3, -⟩ := ProjectiveFaces.AllCentres.allCentreProjection_spec hK hcv hP hh
    (hT.1 k) (side_isLineFace hK hcv hP hT k) (vertex_not_mem_side hK hcv hP hT k)
  exact ⟨s1, s2, s3⟩

/-- The other vertex coordinates vanish on `W_{e k}`. -/
theorem vcoord_centreSpace {j k : Fin 3} (hjk : j ≠ k) {w : ℝ × V}
    (hw : w ∈ centreSpace K h (e k)) : vcoord K h e j w = 0 := by
  rw [vcoord_apply, (mem_centreSpace.1 hw).2 _ (side_isLineFace hK hcv hP hT j)
    (mem_side_of_ne hK hcv hP hT (Ne.symm hjk)), mul_zero]

theorem sideSpace_le_centreSpace {j k : Fin 3} (hjk : j ≠ k) :
    sideSpace K h e j ≤ centreSpace K h (e k) := by
  obtain ⟨m, hmj, hmk, -⟩ := fin3_third j k hjk
  have hTS := isTangentSpan_side hK hcv hP hh hT hjk hmj hmk
  refine le_trans ?_ (tangent_le_centreSpace hh (side_isLineFace hK hcv hP hT j) hTS)
  intro s hs
  obtain ⟨hs0, hs1⟩ := mem_sideSpace_iff.1 hs
  exact ⟨hs0, hs1 m hmj⟩

theorem deletion_vertex (k j : Fin 3) :
    deletion K h e k (liftPt (e j)) = if j = k then 0 else liftPt (e j) := by
  obtain ⟨-, s2, s3⟩ := deletion_spec hK hcv hP hh hT k
  split_ifs with hjk
  · subst hjk
    obtain ⟨-, -, -, s4, -⟩ := ProjectiveFaces.AllCentres.allCentreProjection_spec hK hcv hP hh
      (hT.1 j) (side_isLineFace hK hcv hP hT j) (vertex_not_mem_side hK hcv hP hT j)
    exact s4
  · exact s2 _ (Submodule.subset_span (mem_image_of_mem _ (mem_side_of_ne hK hcv hP hT hjk)))

theorem deletion_sideSpace (k j : Fin 3) {s : ℝ × V} (hs : s ∈ sideSpace K h e j) :
    deletion K h e k s = if j = k then s else 0 := by
  obtain ⟨-, s2, s3⟩ := deletion_spec hK hcv hP hh hT k
  split_ifs with hjk
  · subst hjk
    exact s2 _ (mem_sideSpace_iff.1 hs).1
  · exact s3 _ (sideSpace_le_centreSpace hK hcv hP hh hT hjk hs)

/-- **The deletion maps.** `P_k` keeps the two vertex terms of the opposite side and its side
term, and sets the other three terms to zero. -/
theorem deletion_decomp (c : Fin 3 → ℝ) (s : Fin 3 → ℝ × V) (hs : ∀ j, s j ∈ sideSpace K h e j)
    (k : Fin 3) :
    deletion K h e k (∑ j, c j • liftPt (e j) + ∑ j, s j) =
      c (k + 1) • liftPt (e (k + 1)) + c (k + 2) • liftPt (e (k + 2)) + s k := by
  rw [map_add, map_sum, map_sum]
  have h1 : ∑ j, deletion K h e k (c j • liftPt (e j)) =
      ∑ j, (if j = k then 0 else c j • liftPt (e j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, deletion_vertex hK hcv hP hh hT]
    split_ifs <;> simp
  have h2 : ∑ j, deletion K h e k (s j) = ∑ j, (if j = k then s j else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [deletion_sideSpace hK hcv hP hh hT k j (hs j)]
  rw [h1, h2, sum_fin3_ite_ne, Finset.sum_ite_eq']
  simp

/-- **Vertex coordinates of a decomposed vector.** The coordinate along `e k` is `a_k`. -/
theorem vcoord_decomp (c : Fin 3 → ℝ) (s : Fin 3 → ℝ × V) (hs : ∀ j, s j ∈ sideSpace K h e j)
    (k : Fin 3) : vcoord K h e k (∑ j, c j • liftPt (e j) + ∑ j, s j) = c k := by
  rw [map_add, map_sum, map_sum]
  simp only [map_smul, vcoord_vertex hK hcv hP hh hT, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_zero fun j _ => vcoord_sideSpace hK hcv hP hh hT k j (hs j), add_zero]

/-- **Side coordinates of a decomposed vector.** -/
theorem sideCoord_decomp (c : Fin 3 → ℝ) (s : Fin 3 → ℝ × V) (hs : ∀ j, s j ∈ sideSpace K h e j)
    (k : Fin 3) : sideCoord K h e k (∑ j, c j • liftPt (e j) + ∑ j, s j) = s k := by
  rw [sideCoord_apply, deletion_decomp hK hcv hP hh hT c s hs, vcoord_decomp hK hcv hP hh hT c s hs,
    vcoord_decomp hK hcv hP hh hT c s hs]
  abel

/-- The side coordinate of a vector of `E_K` lies in the side space. -/
theorem sideCoord_mem (k : Fin 3) {z : ℝ × V} (hz : z ∈ spanLift K) :
    sideCoord K h e k z ∈ sideSpace K h e k := by
  obtain ⟨s1, -, -⟩ := deletion_spec hK hcv hP hh hT k
  obtain ⟨hPz, hW⟩ := s1 z hz
  have hmem : ∀ i, i ≠ k → liftPt (e i) ∈ spanLift (side K e k) := fun i hi =>
    Submodule.subset_span (mem_image_of_mem _ (mem_side_of_ne hK hcv hP hT hi))
  rw [mem_sideSpace_iff, sideCoord_apply]
  refine ⟨Submodule.sub_mem _ (Submodule.sub_mem _ hPz (Submodule.smul_mem _ _
    (hmem _ (fin3_succ_ne k)))) (Submodule.smul_mem _ _ (hmem _ (fin3_succ_succ_ne k))),
    fun j hj => ?_⟩
  have hPj : vcoord K h e j (deletion K h e k z) = vcoord K h e j z := by
    have := vcoord_centreSpace hK hcv hP hh hT hj hW
    rw [map_sub] at this
    linarith
  simp only [map_sub, map_smul, smul_eq_mul, hPj, vcoord_vertex hK hcv hP hh hT]
  rcases fin3_ne j k hj with rfl | rfl
  · simp [fin3_succ_ne_succ_succ k, (fin3_succ_ne_succ_succ k).symm]
  · simp [fin3_succ_ne_succ_succ k, (fin3_succ_ne_succ_succ k).symm]

/-- **Existence of the decomposition.** Every vector of `E_K` is a sum of multiples of the three
vertices and one vector from each side space. -/
theorem exists_decomp {z : ℝ × V} (hz : z ∈ spanLift K) :
    ∃ (c : Fin 3 → ℝ) (s : Fin 3 → ℝ × V), (∀ j, s j ∈ sideSpace K h e j) ∧
      z = ∑ j, c j • liftPt (e j) + ∑ j, s j := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨hW, -⟩ := ProjectiveFaces.Projection.core hK hcv hP hh
    (side_isLineFace hK hcv hP hT 1) (side_isLineFace hK hcv hP hT 2) (side_ne hK hcv hP hT h12)
    (mem_side_of_ne hK hcv hP hT h10.symm) (mem_side_of_ne hK hcv hP hT h20.symm)
    (isTangentSpan_side hK hcv hP hh hT h10 h12.symm h20)
    (isTangentSpan_side hK hcv hP hh hT h20 h12 h10)
    (side_isLineFace hK hcv hP hT 0) (vertex_not_mem_side hK hcv hP hT 0)
  obtain ⟨s1, -, -⟩ := deletion_spec hK hcv hP hh hT 0
  obtain ⟨-, hw⟩ := s1 z hz
  rw [hW] at hw
  obtain ⟨t₁, ht₁, t₂, ht₂, hsum⟩ := Submodule.mem_sup.1 hw
  have he0 : ∀ j, j ≠ 0 → liftPt (e 0) ∈ spanLift (side K e j) := fun j hj =>
    Submodule.subset_span (mem_image_of_mem _ (mem_side_of_ne hK hcv hP hT hj.symm))
  set u₁ := t₁ - vcoord K h e 0 t₁ • liftPt (e 0)
  set u₂ := t₂ - vcoord K h e 0 t₂ • liftPt (e 0)
  have hu₁ : u₁ ∈ sideSpace K h e 1 := by
    rw [mem_sideSpace_iff]
    refine ⟨Submodule.sub_mem _ ht₁.1 (Submodule.smul_mem _ _ (he0 1 h10)), fun j hj => ?_⟩
    have ht₁2 : vcoord K h e 2 t₁ = 0 := ht₁.2
    simp only [u₁, map_sub, map_smul, smul_eq_mul, vcoord_vertex hK hcv hP hh hT]
    fin_cases j
    · simp
    · exact absurd rfl hj
    · simp [ht₁2]
  have hu₂ : u₂ ∈ sideSpace K h e 2 := by
    rw [mem_sideSpace_iff]
    refine ⟨Submodule.sub_mem _ ht₂.1 (Submodule.smul_mem _ _ (he0 2 h20)), fun j hj => ?_⟩
    have ht₂1 : vcoord K h e 1 t₂ = 0 := ht₂.2
    simp only [u₂, map_sub, map_smul, smul_eq_mul, vcoord_vertex hK hcv hP hh hT]
    fin_cases j
    · simp
    · simp [ht₂1]
    · exact absurd rfl hj
  refine ⟨![vcoord K h e 0 t₁ + vcoord K h e 0 t₂, vcoord K h e 1 z, vcoord K h e 2 z],
    ![sideCoord K h e 0 z, u₁, u₂], fun j => ?_, ?_⟩
  · fin_cases j
    · exact sideCoord_mem hK hcv hP hh hT 0 hz
    · exact hu₁
    · exact hu₂
  · have hσ := sideCoord_apply h e 0 z (K := K)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h01 : (0 : Fin 3) + 1 = 1 := rfl
    have h02 : (0 : Fin 3) + 2 = 2 := rfl
    rw [h01, h02] at hσ
    have hz' : z = deletion K h e 0 z + (t₁ + t₂) := by rw [hsum]; abel
    have hPz : deletion K h e 0 z = sideCoord K h e 0 z +
        vcoord K h e 1 z • liftPt (e 1) + vcoord K h e 2 z • liftPt (e 2) := by rw [hσ]; abel
    conv_lhs => rw [hz', hPz]
    simp only [u₁, u₂, add_smul]
    abel

/-- **Each side space has dimension `d`**, where `dim K = 3d + 2`. -/
theorem finrank_sideSpace :
    ∃ d : ℕ, 1 ≤ d ∧ finrank ℝ (vectorSpan ℝ K) = 3 * d + 2 ∧
      ∀ k, finrank ℝ (sideSpace K h e k) = d := by
  obtain ⟨d, hd, hL, hKd⟩ := ProjectiveFaces.PlaneTopology.finrank_eq_three_mul_add_two hK hcv hP
  refine ⟨d, hd, hKd, fun k => ?_⟩
  have hLk := side_isLineFace hK hcv hP hT k
  have hE : finrank ℝ (spanLift (side K e k)) = d + 2 := by
    rw [lift_span (lf_nonempty hLk), hL _ hLk]
  have hmem : ∀ i, i ≠ k → liftPt (e i) ∈ spanLift (side K e k) := fun i hi =>
    Submodule.subset_span (mem_image_of_mem _ (mem_side_of_ne hK hcv hP hT hi))
  have h1 := finrank_inf_ker_add_one (spanLift (side K e k)) (vcoord K h e (k + 1))
    (hmem _ (fin3_succ_ne k)) (by rw [vcoord_self hK hcv hP hh hT]; norm_num)
  have h2 := finrank_inf_ker_add_one (spanLift (side K e k) ⊓ LinearMap.ker (vcoord K h e (k + 1)))
    (vcoord K h e (k + 2)) (v := liftPt (e (k + 2)))
    ⟨hmem _ (fin3_succ_succ_ne k), vcoord_of_ne hK hcv hP hh hT (fin3_succ_ne_succ_succ k).symm⟩
    (by rw [vcoord_self hK hcv hP hh hT]; norm_num)
  show finrank ℝ (spanLift (side K e k) ⊓ LinearMap.ker (vcoord K h e (k + 1)) ⊓
    LinearMap.ker (vcoord K h e (k + 2)) : Submodule ℝ (ℝ × V)) = d
  omega

end Plane

end ProjectiveFaces.Triangle
