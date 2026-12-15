module

public import ProjectiveFaces.Projection.Cut

/-!
# The space `W_p` for a regular centre

Second paragraph of the proof of Proposition 3.2. On each line face on which `p` is smooth every
`h G`, `G ∋ p`, restricts to zero or to a support at `p`, so it kills the tangent span. The two
tangent spans have dimension `d + 1` and meet inside `ℝ (1, p)` (Lemma 3.1), so
`2d + 1 ≤ dim (T + T') ≤ dim W_p ≤ dim E_K - dim E_B = 2d + 1`.
-/

@[expose] public section

namespace ProjectiveFaces.Projection

open Set Module
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V} {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)}

/-- Every `h G` with `G ∋ p` kills the tangent span of a line face on which `p` is smooth. -/
theorem tangent_le_centreSpace (hh : IsExposingFamily K h) {p : V} {L : Set V}
    (hL : IsLineFace K L) {T : Submodule ℝ (ℝ × V)} (hT : IsTangentSpan L p T) :
    T ≤ centreSpace K h p := by
  intro t ht
  rw [mem_centreSpace]
  refine ⟨Submodule.span_mono (image_mono (lf_subset hL)) (hT.2.1 ht), fun G hG hpG => ?_⟩
  exact hT.2.2.2 (h G) (fun x hx => exposing_nonneg hh hG (lf_subset hL hx))
    (exposing_zero hh hG hpG) t ht

omit [FiniteDimensional ℝ V] in
/-- A point on two distinct line faces is an extreme point. -/
theorem extreme_of_two_lines (hP : PlaneFaces K) {L L' : Set V} (hL : IsLineFace K L)
    (hL' : IsLineFace K L') (hne : L ≠ L') {p : V} (hpL : p ∈ L) (hpL' : p ∈ L') :
    p ∈ K.extremePoints ℝ := by
  obtain ⟨hint, hm⟩ := meet_spec hP.lineAxioms hL hL' hne
  have : p ∈ L ∩ L' := ⟨hpL, hpL'⟩
  rw [hint, mem_singleton_iff] at this
  exact this ▸ hm

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem liftPt_ne_zero (x : V) : liftPt x ≠ 0 := fun e => by
  simpa using congrArg Prod.fst e

/-- **Proposition 3.2, linear part.** For `p` smooth on two distinct line faces `L`, `L'` with
tangent spans `T`, `T'`, and any line face `B` missing `p`: `W_p = T + T'`, of dimension `2d + 1`
where `dim K = 3d + 2`; and `E_B`, `W_p` are complementary in `E_K`. -/
theorem core (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    (hh : IsExposingFamily K h) {p : V} {L L' : Set V} {T T' : Submodule ℝ (ℝ × V)}
    (hL : IsLineFace K L) (hL' : IsLineFace K L') (hne : L ≠ L') (hpL : p ∈ L) (hpL' : p ∈ L')
    (hT : IsTangentSpan L p T) (hT' : IsTangentSpan L' p T') {B : Set V} (hB : IsLineFace K B)
    (hpB : p ∉ B) :
    centreSpace K h p = T ⊔ T' ∧
    (∃ d : ℕ, 1 ≤ d ∧ finrank ℝ (vectorSpan ℝ K) = 3 * d + 2 ∧
      finrank ℝ (centreSpace K h p) = 2 * d + 1) ∧
    spanLift B ⊓ centreSpace K h p = ⊥ ∧ spanLift B ⊔ centreSpace K h p = spanLift K := by
  have hp := extreme_of_two_lines hP hL hL' hne hpL hpL'
  obtain ⟨hmeet, d, hd1, hdK, hEK, hEL, hEL', -⟩ :=
    ProjectiveFaces.Spans.lineSpanMeet hK hcv hP hL hL' hne hpL hpL'
  obtain ⟨d', -, hd'⟩ := ProjectiveFaces.PlaneTopology.commonLineDim hK hcv hP
  have hEB : finrank ℝ (spanLift B) = d + 2 := by
    have h1 := lift_span (V := V) (lf_nonempty hL)
    have h2 := lift_span (V := V) (lf_nonempty hB)
    rw [hd' L hL] at h1; rw [hd' B hB] at h2
    simp only [spanLift] at hEL ⊢
    omega
  set W := centreSpace K h p
  have hT1 : finrank ℝ T = d + 1 := by have := hT.2.2.1; simp only [spanLift] at this; omega
  have hT2 : finrank ℝ T' = d + 1 := by have := hT'.2.2.1; simp only [spanLift] at this; omega
  have hinf : finrank ℝ (T ⊓ T' : Submodule ℝ (ℝ × V)) ≤ 1 := by
    have hle : T ⊓ T' ≤ Submodule.span ℝ {liftPt p} := hmeet ▸ inf_le_inf hT.2.1 hT'.2.1
    calc finrank ℝ (T ⊓ T' : Submodule ℝ (ℝ × V))
        ≤ finrank ℝ (Submodule.span ℝ {liftPt p}) := Submodule.finrank_mono hle
      _ = 1 := finrank_span_singleton (liftPt_ne_zero p)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq T T'
  have hTW : T ⊔ T' ≤ W :=
    sup_le (tangent_le_centreSpace hh hL hT) (tangent_le_centreSpace hh hL' hT')
  have hBW : spanLift B ⊓ W = ⊥ := centreSpace_inf_eq_bot hK hcv hP hh hp hB hpB
  have hBK : spanLift B ≤ spanLift K := Submodule.span_mono (image_mono (lf_subset hB))
  have hWK : W ≤ spanLift K := inf_le_left
  have hsupK : spanLift B ⊔ W ≤ spanLift K := sup_le hBK hWK
  have hsum2 := Submodule.finrank_sup_add_finrank_inf_eq (spanLift B) W
  rw [hBW, finrank_bot] at hsum2
  have hle1 := Submodule.finrank_mono hsupK
  have hle2 := Submodule.finrank_mono hTW
  simp only [spanLift] at hEK hEB hle1 hsum2
  have hWdim : finrank ℝ W = 2 * d + 1 := by omega
  refine ⟨(Submodule.eq_of_le_of_finrank_le hTW (by omega)).symm, ⟨d, hd1, hdK, hWdim⟩, hBW,
    Submodule.eq_of_le_of_finrank_le hsupK ?_⟩
  simp only [spanLift]; omega

/-- **Proposition 3.2, the cone.** For an extreme point `p`, a line face `B` missing it with
`E_B + W_p = E_K`: every element of `C` is congruent modulo `W_p` to an element of `C_B`. -/
theorem cone_decomp (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    (hh : IsExposingFamily K h) {p : V} (hp : p ∈ K.extremePoints ℝ) {B : Set V}
    (hB : IsLineFace K B) (hpB : p ∉ B) (hsup : spanLift B ⊔ centreSpace K h p = spanLift K)
    {z : ℝ × V} (hz : z ∈ liftCone K) : ∃ b ∈ liftCone B, z - b ∈ centreSpace K h p := by
  have hzE : z ∈ spanLift K := by
    show z ∈ Submodule.span ℝ (liftPt '' K)
    rw [← span_liftCone]; exact Submodule.subset_span hz
  rw [← hsup, Submodule.mem_sup] at hzE
  obtain ⟨b, hb, w, hw, rfl⟩ := hzE
  refine ⟨b, cutOut hK hcv hP hh hp hB hpB hb fun G hG hpG => ?_, by simpa using hw⟩
  have h1 := (hh G hG).1 _ hz
  have h2 := ((mem_centreSpace.1 hw).2 G hG hpG)
  rw [map_add, h2, add_zero] at h1
  exact h1

end ProjectiveFaces.Projection
