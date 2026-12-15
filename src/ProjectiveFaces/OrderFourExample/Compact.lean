module

public import ProjectiveFaces.OrderFourExample.Family

/-!
# Compactness of the family

The family is the image under the first projection of the set of triples `(P, u, w)` with `P`
positive semidefinite of trace `N` and `u, w` an orthonormal pair in its kernel. That set is
closed, and bounded because every entry of a positive semidefinite matrix is bounded by its
trace and every entry of a unit vector by one.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open Matrix Set
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

theorem re_star_dot (v : n → 𝕜) : RCLike.re (star v ⬝ᵥ v) = ∑ l, ‖v l‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem unit_entry {u : n → 𝕜} (hu : star u ⬝ᵥ u = 1) (l : n) : ‖u l‖ ≤ 1 := by
  have h := re_star_dot u
  rw [hu, RCLike.one_re] at h
  have : ‖u l‖ ^ 2 ≤ 1 := h ▸ Finset.single_le_sum (fun i _ => sq_nonneg ‖u i‖)
    (Finset.mem_univ l)
  nlinarith [norm_nonneg (u l)]

/-- Every entry of a positive semidefinite matrix is bounded by the trace. -/
theorem entry_bound {P : Matrix n n 𝕜} (hP : P.PosSemidef) (i j : n) :
    ‖P i j‖ ≤ RCLike.re P.trace := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hP
  simp only [trace_sum, map_sum, Matrix.sum_apply, vecMulVec_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← pure, trace_pure, re_star_dot, norm_mul, Pi.star_apply, RCLike.star_def, RCLike.norm_conj]
  have hi : ‖v k i‖ ^ 2 ≤ ∑ l, ‖v k l‖ ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg ‖v k l‖) (Finset.mem_univ i)
  have hj : ‖v k j‖ ^ 2 ≤ ∑ l, ‖v k l‖ ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg ‖v k l‖) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖v k i‖ - ‖v k j‖)]

theorem posSemidef_iff_re {P : Matrix n n 𝕜} :
    P.PosSemidef ↔ Pᴴ = P ∧ ∀ x : n → 𝕜, 0 ≤ RCLike.re (star x ⬝ᵥ P *ᵥ x) := by
  refine ⟨fun h => ⟨h.isHermitian.eq, fun x => h.re_dotProduct_nonneg x⟩, fun ⟨hH, h⟩ =>
    PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_⟩
  rw [RCLike.nonneg_iff]; exact ⟨h x, IsHermitian.im_star_dotProduct_mulVec_self hH x⟩

variable (𝕜 n) in
/-- Triples `(P, u, w)`: `P` positive semidefinite of trace `N`, `u, w` orthonormal in its
kernel. -/
def triples : Set (Matrix n n 𝕜 × ((n → 𝕜) × (n → 𝕜))) :=
  {z | z.1ᴴ = z.1 ∧ (∀ x : n → 𝕜, 0 ≤ RCLike.re (star x ⬝ᵥ z.1 *ᵥ x)) ∧
    RCLike.re z.1.trace = Fintype.card n ∧ star z.2.1 ⬝ᵥ z.2.1 = 1 ∧ star z.2.2 ⬝ᵥ z.2.2 = 1 ∧
    star z.2.1 ⬝ᵥ z.2.2 = 0 ∧ z.1 *ᵥ z.2.1 = 0 ∧ z.1 *ᵥ z.2.2 = 0}

theorem kerPair_eq_image : kerPair 𝕜 n = Prod.fst '' triples 𝕜 n := by
  ext P
  constructor
  · rintro ⟨hP, htr, u, w, hu, hw, huw, h1, h2⟩
    exact ⟨(P, u, w), ⟨hP.isHermitian.eq, fun x => hP.re_dotProduct_nonneg x, htr, hu, hw, huw,
      h1, h2⟩, rfl⟩
  · rintro ⟨⟨P, u, w⟩, ⟨hH, hnn, htr, hu, hw, huw, h1, h2⟩, rfl⟩
    exact ⟨posSemidef_iff_re.2 ⟨hH, hnn⟩, htr, u, w, hu, hw, huw, h1, h2⟩

theorem isClosed_triples : IsClosed (triples 𝕜 n) := by
  have c1 : Continuous fun z : Matrix n n 𝕜 × ((n → 𝕜) × (n → 𝕜)) => z.1 := continuous_fst
  have cu : Continuous fun z : Matrix n n 𝕜 × ((n → 𝕜) × (n → 𝕜)) => z.2.1 :=
    continuous_fst.comp continuous_snd
  have cw : Continuous fun z : Matrix n n 𝕜 × ((n → 𝕜) × (n → 𝕜)) => z.2.2 :=
    continuous_snd.comp continuous_snd
  simp only [triples, ofPred_and, ofPred_forall]
  refine (isClosed_eq c1.matrix_conjTranspose c1).inter ?_
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_le continuous_const
    (RCLike.continuous_re.comp (continuous_const.dotProduct (c1.matrix_mulVec continuous_const))))
    ?_
  refine (isClosed_eq (RCLike.continuous_re.comp c1.matrix_trace) continuous_const).inter ?_
  refine (isClosed_eq (cu.star.dotProduct cu) continuous_const).inter ?_
  refine (isClosed_eq (cw.star.dotProduct cw) continuous_const).inter ?_
  refine (isClosed_eq (cu.star.dotProduct cw) continuous_const).inter ?_
  exact (isClosed_eq (c1.matrix_mulVec cu) continuous_const).inter
    (isClosed_eq (c1.matrix_mulVec cw) continuous_const)

theorem isCompact_triples : IsCompact (triples 𝕜 n) := by
  set N : ℝ := (Fintype.card n : ℝ)
  have hM : IsCompact (univ.pi fun _ : n => univ.pi fun _ : n => Metric.closedBall (0 : 𝕜) N) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hV : IsCompact (univ.pi fun _ : n => Metric.closedBall (0 : 𝕜) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine (hM.prod (hV.prod hV)).of_isClosed_subset isClosed_triples ?_
  rintro ⟨P, u, w⟩ ⟨hH, hnn, htr, hu, hw, -, -, -⟩
  have hP := posSemidef_iff_re.2 ⟨hH, hnn⟩
  refine ⟨fun i _ j _ => ?_, fun l _ => ?_, fun l _ => ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]; exact (entry_bound hP i j).trans_eq htr
  · rw [Metric.mem_closedBall, dist_zero_right]; exact unit_entry hu l
  · rw [Metric.mem_closedBall, dist_zero_right]; exact unit_entry hw l

/-- **The family is compact.** -/
theorem isCompact_famE : IsCompact (famE 𝕜 n) := by
  rw [famE_eq, kerPair_eq_image]; exact isCompact_triples.image continuous_fst

end ProjectiveFaces.OrderFourExample
