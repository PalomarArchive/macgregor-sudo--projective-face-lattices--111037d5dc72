module

public import ProjectiveFaces.Projection.Linear
public import ProjectiveFaces.Projection.Tangent

/-!
# Projection from a regular centre (Proposition 3.2 and Remark 3.3)

Main statements; the definitions are in `ProjectiveFaces.Projection.Defs`.
-/

@[expose] public section

namespace ProjectiveFaces.Projection

open Set Module
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.Homogeneous (liftPt liftCone)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.PlaneTopology (persp)
open ProjectiveFaces.Regular (IsRegularCentre SmoothAt IsSupportAt)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- The projection from `p` onto the lifted span `E_B`, with kernel `W_p` on `E_K`
(`(π_p|_{E_B})⁻¹ π_p` in the paper). It is defined on all of `ℝ × V` by first projecting onto
`E_K` along a fixed complement; it is junk (zero) when `E_B` and `W_p` are not complementary in
`E_K`. -/
noncomputable def projection (K : Set V) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ)) (p : V) (B : Set V) :
    ℝ × V →ₗ[ℝ] ℝ × V := by
  classical
  exact
    if hc : IsCompl (spanLift B)
        (centreSpace K h p ⊔ (Submodule.exists_isCompl (spanLift K)).choose) then
      (spanLift B).projection _ hc
    else 0

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem isCompl_aux {M : Type*} [AddCommGroup M] [Module ℝ M] {E EB W Q : Submodule ℝ M}
    (hBW : EB ⊓ W = ⊥) (hsup : EB ⊔ W = E) (hEQ : IsCompl E Q) : IsCompl EB (W ⊔ Q) := by
  have hWE : W ≤ E := hsup ▸ le_sup_right
  have hBE : EB ≤ E := hsup ▸ le_sup_left
  refine IsCompl.of_eq ?_ ?_
  · calc EB ⊓ (W ⊔ Q) = EB ⊓ ((W ⊔ Q) ⊓ E) := by
          rw [← inf_assoc, inf_comm EB (W ⊔ Q), inf_assoc, inf_eq_left.2 hBE, inf_comm]
      _ = EB ⊓ W := by rw [sup_inf_assoc_of_le Q hWE, inf_comm Q E, hEQ.inf_eq_bot, sup_bot_eq]
      _ = ⊥ := hBW
  · rw [← sup_assoc, hsup, hEQ.sup_eq_top]

omit [FiniteDimensional ℝ V] in
theorem liftCone_subset_spanLift (S : Set V) :
    (liftCone S : Set (ℝ × V)) ⊆ spanLift S := by
  intro z hz
  show z ∈ Submodule.span ℝ (liftPt '' S)
  rw [← ProjectiveFaces.Homogeneous.span_liftCone]
  exact Submodule.subset_span hz

/-- The data used throughout: for a regular centre `p` and a line face `B` missing it, `p` is
extreme, `E_B ∩ W_p = 0`, `E_B + W_p = E_K`, and the projection is characterized by
`P z = b` whenever `b ∈ E_B` and `z - b ∈ W_p`. -/
theorem regular_data (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {p : V}
    (hreg : IsTangentCentre K p) {B : Set V} (hB : IsLineFace K B) (hpB : p ∉ B) :
    p ∈ K.extremePoints ℝ ∧ spanLift B ⊓ centreSpace K h p = ⊥ ∧
      spanLift B ⊔ centreSpace K h p = spanLift K ∧
      ∀ z b, b ∈ spanLift B → z - b ∈ centreSpace K h p → projection K h p B z = b := by
  obtain ⟨L, L', T, T', hL, hL', hne, hpL, hpL', hT, hT'⟩ := hreg
  have hp := extreme_of_two_lines hP hL hL' hne hpL hpL'
  obtain ⟨-, -, hBW, hsup⟩ := core hK hcv hP hh hL hL' hne hpL hpL' hT hT' hB hpB
  have hc := isCompl_aux hBW hsup (Submodule.exists_isCompl (spanLift K)).choose_spec
  refine ⟨hp, hBW, hsup, fun z b hb hzb => ?_⟩
  have hP' : projection K h p B = (spanLift B).projection _ hc := by
    simp [projection, hc]
  have hz : z = b + (z - b) := by abel
  rw [hP', hz, map_add, Submodule.projection_apply_of_mem_left hc hb,
    Submodule.projection_apply_of_mem_right hc (Submodule.mem_sup_left hzb), add_zero]

/-- `(1, p)` lies in `W_p` for an extreme point `p` of `K`. -/
theorem liftPt_mem_centreSpace {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h)
    {p : V} (hpK : p ∈ K) : liftPt p ∈ centreSpace K h p :=
  mem_centreSpace.2 ⟨Submodule.subset_span (mem_image_of_mem _ hpK),
    fun _ hG hpG => exposing_zero hh hG hpG⟩

/-- Every vector `v` on which all linear functionals nonnegative on the closed pointed cone `C`
vanish is zero (the dual cone spans the dual space). -/
theorem eq_zero_of_dual (hK : IsCompact K) (hcv : Convex ℝ K) {v : ℝ × V}
    (hv : ∀ f : ℝ × V →ₗ[ℝ] ℝ, (∀ z ∈ liftCone K, 0 ≤ f z) → f v = 0) : v = 0 := by
  have hcl := ProjectiveFaces.Homogeneous.liftCone_isClosed hK hcv
  have key : ∀ u, (∀ f : ℝ × V →ₗ[ℝ] ℝ, (∀ z ∈ liftCone K, 0 ≤ f z) → 0 ≤ f u) →
      u ∈ liftCone K := by
    intro u hu
    by_contra hnot
    obtain ⟨f, s, hfs, hsu⟩ :=
      geometric_hahn_banach_closed_point (ProjectiveFaces.Homogeneous.liftCone_convex K) hcl hnot
    have h0 : 0 < s := by simpa using hfs 0 (liftCone K).zero_mem
    have hle : ∀ z ∈ liftCone K, f z ≤ 0 := by
      intro z hz
      by_contra hpos
      push Not at hpos
      have := hfs ((s / f z + 1) • z) ((liftCone K).smul_mem (by positivity) hz)
      rw [map_smul, smul_eq_mul, add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
      linarith
    have := hu (-(f.toLinearMap)) (fun z hz => by simpa using hle z hz)
    simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, Left.nonneg_neg_iff] at this
    linarith
  have h1 := key v (fun f hf => (hv f hf).ge)
  have h2 := key (-v) (fun f hf => by rw [map_neg, hv f hf, neg_zero])
  exact ProjectiveFaces.Homogeneous.liftCone_salient hcv h1 h2

/-- An element of the cones over two distinct line faces lies on the ray of their common point. -/
theorem ray_of_mem_inter (hP : PlaneFaces K) {B G : Set V} (hB : IsLineFace K B)
    (hG : IsLineFace K G) (hGB : G ≠ B) {x : V} (hxG : x ∈ G) (hxB : x ∈ B) {b : ℝ × V}
    (hbB : b ∈ liftCone B) (hbG : b ∈ liftCone G) : ∃ t : ℝ, 0 ≤ t ∧ b = t • liftPt x := by
  by_cases h0 : b = 0
  · exact ⟨0, le_rfl, by simp [h0]⟩
  obtain ⟨hpos, hyB, hb⟩ := ProjectiveFaces.Homogeneous.ray_norm (lf_convex hB) hbB h0
  have hyG := ProjectiveFaces.Homogeneous.mem_of_smul_liftPt_mem (lf_convex hG) hpos
    (hb ▸ hbG)
  obtain ⟨hint, -⟩ := meet_spec hP.lineAxioms hG hB hGB
  have e1 : b.1⁻¹ • b.2 ∈ G ∩ B := ⟨hyG, hyB⟩
  have e2 : x ∈ G ∩ B := ⟨hxG, hxB⟩
  rw [hint, mem_singleton_iff] at e1 e2
  refine ⟨b.1, hpos.le, ?_⟩
  conv_lhs => rw [hb]
  rw [e1, ← e2]

/-- **Proposition 3.2.** Let `K` be a compact convex set whose faces form a projective plane, and
`p` a regular centre. Then `W_p` is the sum `T_p(L) + T_p(L')` of the tangent spans of any two
distinct line faces on which `p` is smooth, and has dimension `2d + 1` where `dim K = 3d + 2`.
For every line face `B` missing `p`, the quotient map `π_p : E_K → E_K / W_p` maps `E_B`
isomorphically onto `E_K / W_p` (that is, `E_B` and `W_p` are complementary in `E_K`) and maps the
cone `C_B` onto `π_p(C)` (every element of `C` is congruent modulo `W_p` to an element of `C_B`). -/
theorem projectFromRegular (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {p : V}
    (hreg : IsRegularCentre K p) :
    (∀ (L L' : Set V) (T T' : Submodule ℝ (ℝ × V)), IsLineFace K L → IsLineFace K L' → L ≠ L' →
      p ∈ L → p ∈ L' → IsTangentSpan L p T → IsTangentSpan L' p T' →
      centreSpace K h p = T ⊔ T') ∧
    (∃ d : ℕ, 1 ≤ d ∧ finrank ℝ (vectorSpan ℝ K) = 3 * d + 2 ∧
      finrank ℝ (centreSpace K h p) = 2 * d + 1) ∧
    ∀ B, IsLineFace K B → p ∉ B →
      spanLift B ⊓ centreSpace K h p = ⊥ ∧ spanLift B ⊔ centreSpace K h p = spanLift K ∧
      ∀ z ∈ liftCone K, ∃ b ∈ liftCone B, z - b ∈ centreSpace K h p := by
  obtain ⟨L₀, L₀', T₀, T₀', hL₀, hL₀', hne₀, hpL₀, hpL₀', hT₀, hT₀'⟩ :=
    isTangentCentre_of_regular hreg
  have hp := extreme_of_two_lines hP hL₀ hL₀' hne₀ hpL₀ hpL₀'
  obtain ⟨B₀, hB₀, hpB₀⟩ := exists_lineFace_not_mem hK hcv hP hp
  refine ⟨fun L L' T T' hL hL' hne hpL hpL' hT hT' =>
      (core hK hcv hP hh hL hL' hne hpL hpL' hT hT' hB₀ hpB₀).1,
    (core hK hcv hP hh hL₀ hL₀' hne₀ hpL₀ hpL₀' hT₀ hT₀' hB₀ hpB₀).2.1, fun B hB hpB => ?_⟩
  obtain ⟨-, -, hBW, hsup⟩ := core hK hcv hP hh hL₀ hL₀' hne₀ hpL₀ hpL₀' hT₀ hT₀' hB hpB
  exact ⟨hBW, hsup, fun z hz => cone_decomp hK hcv hP hh hp hB hpB hsup hz⟩

/-- **Proposition 3.2, the projection.** For a regular centre `p` and a line face `B` missing it,
`P = projection K h p B` maps `E_K` onto `E_B` with `z - P z ∈ W_p`, fixes `E_B` pointwise, kills
`W_p` (in particular `(1, p)`), and maps the cone `C` onto `C_B`. -/
theorem projection_spec (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {p : V}
    (hreg : IsRegularCentre K p) {B : Set V} (hB : IsLineFace K B) (hpB : p ∉ B) :
    (∀ z ∈ spanLift K, projection K h p B z ∈ spanLift B ∧
      z - projection K h p B z ∈ centreSpace K h p) ∧
    (∀ b ∈ spanLift B, projection K h p B b = b) ∧
    (∀ w ∈ centreSpace K h p, projection K h p B w = 0) ∧
    projection K h p B (liftPt p) = 0 ∧
    projection K h p B '' (liftCone K : Set (ℝ × V)) = liftCone B := by
  obtain ⟨hp, hBW, hsup, hchar⟩ := regular_data hK hcv hP hh
    (isTangentCentre_of_regular hreg) hB hpB
  have hpK : p ∈ K := hp.1
  refine ⟨fun z hz => ?_, fun b hb => hchar b b hb (by simp), fun w hw => hchar w 0
    (Submodule.zero_mem _) (by simpa using hw), hchar _ 0 (Submodule.zero_mem _)
    (by simpa using liftPt_mem_centreSpace hh hpK), ?_⟩
  · rw [← hsup, Submodule.mem_sup] at hz
    obtain ⟨b, hb, w, hw, rfl⟩ := hz
    rw [hchar _ b hb (by simpa using hw)]
    exact ⟨hb, by simpa using hw⟩
  · ext b
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, hb, hzb⟩ := cone_decomp hK hcv hP hh hp hB hpB hsup hz
      rw [hchar z b (liftCone_subset_spanLift B hb) hzb]
      exact hb
    · intro hb
      exact ⟨b, ProjectiveFaces.Homogeneous.liftCone_mono (lf_subset hB) hb,
        hchar b b (liftCone_subset_spanLift B hb) (by simp)⟩

/-- **Proposition 3.2, the image cone.** The projection from a regular centre `p` onto a line face
`B` missing it maps the cone `C` of `K` onto the cone `C_B` over the line face `B`. -/
theorem imageCone (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {p : V}
    (hreg : IsRegularCentre K p) {B : Set V} (hB : IsLineFace K B) (hpB : p ∉ B) :
    projection K h p B '' (liftCone K : Set (ℝ × V)) = liftCone B :=
  (projection_spec hK hcv hP hh hreg hB hpB).2.2.2.2

/-- **Proposition 3.2, rays lift.** For a regular centre `p`, a line face `B` missing it and an
extreme point `x` of `K` on `B`, an element of `C` projects into the ray through `(1, x)` exactly
when it lies in the cone over the line face `px`. -/
theorem liftsRay (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {p : V}
    (hreg : IsRegularCentre K p) {B : Set V} (hB : IsLineFace K B) (hpB : p ∉ B)
    {x : V} (hx : x ∈ B ∩ K.extremePoints ℝ) {z : ℝ × V} (hz : z ∈ liftCone K) :
    (∃ t : ℝ, 0 ≤ t ∧ projection K h p B z = t • liftPt x) ↔
      z ∈ liftCone (join K p x : Set V) := by
  obtain ⟨hp, hBW, hsup, hchar⟩ := regular_data hK hcv hP hh
    (isTangentCentre_of_regular hreg) hB hpB
  have hA := hP.lineAxioms
  have hxp : x ≠ p := fun e => hpB (e ▸ hx.1)
  obtain ⟨hG, hpG, hxG⟩ := join_spec hK hA hp hx.2 hxp.symm
  set G := (join K p x : Set V)
  have hGB : G ≠ B := fun e => hpB (e ▸ hpG)
  obtain ⟨b, hb, hzb⟩ := cone_decomp hK hcv hP hh hp hB hpB hsup hz
  rw [hchar z b (liftCone_subset_spanLift B hb) hzb]
  have hhzb : h G z = h G b := by
    have := (mem_centreSpace.1 hzb).2 G hG hpG
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hbK : b ∈ liftCone K := ProjectiveFaces.Homogeneous.liftCone_mono (lf_subset hB) hb
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ((hh G hG).2 z).1 ⟨hz, ?_⟩
    rw [hhzb, map_smul, exposing_zero hh hG hxG, smul_zero]
  · intro hzG
    have h0 : h G b = 0 := hhzb ▸ (((hh G hG).2 z).2 hzG).2
    have hbG : b ∈ liftCone G := ((hh G hG).2 b).1 ⟨hbK, h0⟩
    exact ray_of_mem_inter hP hB hG hGB hxG hx.1 hb hbG

/-- **Proposition 3.2, perspectivities.** For a regular centre `p` and line faces `B`, `B'`
missing it, the linear map `A = (π_p|_{E_{B'}})⁻¹ π_p`, here `projection K h p B'`, is injective
on `E_B` and maps `C_B` onto `C_{B'}`. It sends the ray of each extreme point `x` of `B` to the
ray of its perspectivity image from `p` on `B'`, and on the faces it induces the map
`b ↦ A b / η(A b)` of `B` into `B'`. -/
theorem perspectivityLinear (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {p : V}
    (hreg : IsRegularCentre K p) {B B' : Set V} (hB : IsLineFace K B) (hB' : IsLineFace K B')
    (hpB : p ∉ B) (hpB' : p ∉ B') :
    Set.InjOn (projection K h p B') (spanLift B) ∧
    projection K h p B' '' (liftCone B : Set (ℝ × V)) = liftCone B' ∧
    (∀ x ∈ B ∩ K.extremePoints ℝ, ∃ t : ℝ, 0 < t ∧
      projection K h p B' (liftPt x) = t • liftPt (persp K p B' x)) ∧
    ∀ b ∈ B, 0 < (projection K h p B' (liftPt b)).1 ∧
      (projection K h p B' (liftPt b)).1⁻¹ • (projection K h p B' (liftPt b)).2 ∈ B' := by
  obtain ⟨hp, hBW, hsup, hchar⟩ := regular_data hK hcv hP hh
    (isTangentCentre_of_regular hreg) hB hpB
  obtain ⟨-, hBW', hsup', hchar'⟩ := regular_data hK hcv hP hh
    (isTangentCentre_of_regular hreg) hB' hpB'
  have hspec' := projection_spec hK hcv hP hh hreg hB' hpB'
  set P' := projection K h p B'
  have hBK : spanLift B ≤ spanLift K := Submodule.span_mono (image_mono (lf_subset hB))
  -- `P'` kills exactly `W_p` on `E_K`
  have hker : ∀ u ∈ spanLift K, P' u = 0 → u ∈ centreSpace K h p := by
    intro u hu h0
    simpa [h0] using (hspec'.1 u hu).2
  have hinj : Set.InjOn P' (spanLift B) := by
    intro u hu v hv huv
    have hd : u - v ∈ spanLift B := Submodule.sub_mem _ hu hv
    have hW := hker (u - v) (hBK hd) (by rw [map_sub, huv, sub_self])
    have : u - v ∈ spanLift B ⊓ centreSpace K h p := ⟨hd, hW⟩
    rw [hBW, Submodule.mem_bot, sub_eq_zero] at this
    exact this
  have hne0 : ∀ u ∈ spanLift B, u ≠ 0 → P' u ≠ 0 := fun u hu hu0 h0 =>
    hu0 (hinj hu (Submodule.zero_mem _) (by rw [h0, map_zero]))
  have hlift : ∀ b ∈ B, liftPt b ∈ spanLift B := fun b hb =>
    Submodule.subset_span (mem_image_of_mem _ hb)
  have himg : P' '' (liftCone B : Set (ℝ × V)) = liftCone B' := by
    apply Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      rw [← hspec'.2.2.2.2]
      exact ⟨b, ProjectiveFaces.Homogeneous.liftCone_mono (lf_subset hB) hb, rfl⟩
    · intro b' hb'
      have hb'K := ProjectiveFaces.Homogeneous.liftCone_mono (lf_subset hB') hb'
      obtain ⟨b, hb, hbb⟩ := cone_decomp hK hcv hP hh hp hB hpB hsup hb'K
      refine ⟨b, hb, hchar' b b' (liftCone_subset_spanLift B' hb') ?_⟩
      have : b - b' = -(b' - b) := by abel
      rw [this]; exact Submodule.neg_mem _ hbb
  refine ⟨hinj, himg, fun x hx => ?_, fun b hb => ?_⟩
  · have hA := hP.lineAxioms
    have hxp : x ≠ p := fun e => hpB (e ▸ hx.1)
    obtain ⟨hx', hx'G, hx'p⟩ := ProjectiveFaces.PlaneTopology.persp_spec hK hP hp hB' hpB' hx.2 hxp
    obtain ⟨hG, hpG, hxG⟩ := join_spec hK hA hp hx.2 hxp.symm
    have hGeq : (join K p x : Set V) = join K p (persp K p B' x) :=
      eq_join hK hA hp hx'.2 (Ne.symm hx'p) hG hpG hx'G
    have hxK : liftPt x ∈ liftCone K :=
      ProjectiveFaces.Homogeneous.liftPt_mem_liftCone (lf_subset hB hx.1)
    obtain ⟨t, ht, hPt⟩ := (liftsRay hK hcv hP hh hreg hB' hpB' hx' hxK).2
      (hGeq ▸ ProjectiveFaces.Homogeneous.liftPt_mem_liftCone hxG)
    refine ⟨t, ht.lt_of_ne fun e => ?_, hPt⟩
    exact hne0 _ (hlift x hx.1) (liftPt_ne_zero x) (by rw [hPt, ← e, zero_smul])
  · have hmem : P' (liftPt b) ∈ (liftCone B' : Set (ℝ × V)) := by
      rw [← himg]; exact ⟨liftPt b, ProjectiveFaces.Homogeneous.liftPt_mem_liftCone hb, rfl⟩
    obtain ⟨h1, h2, -⟩ := ProjectiveFaces.Homogeneous.ray_norm (lf_convex hB') hmem
      (hne0 _ (hlift b hb) (liftPt_ne_zero b))
    exact ⟨h1, h2⟩

/-- **Remark 3.3.** For a regular centre `p` and a line face `B` missing it, the projection from
`p` onto `E_B` takes `C` into itself, kills `(1, p)` and fixes `E_B` pointwise, and it is the
unique such linear map on `E_K`: any linear map `A` of `ℝ × V` taking `C` into `C`, killing
`(1, p)` and fixing `E_B` pointwise agrees with it on `E_K`. For Euclidean Jordan algebras compare
A. Westerbaan, B. Westerbaan, J. van de Wetering, *Pure maps between Euclidean Jordan algebras*,
Electron. Proc. Theor. Comput. Sci. 287 (2019), Corollary 22 and Proposition 19. -/
theorem uniquePositiveProjection (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {p : V}
    (hreg : IsRegularCentre K p) {B : Set V} (hB : IsLineFace K B) (hpB : p ∉ B) :
    (∀ z ∈ liftCone K, projection K h p B z ∈ liftCone K) ∧
    projection K h p B (liftPt p) = 0 ∧
    (∀ b ∈ spanLift B, projection K h p B b = b) ∧
    ∀ A : ℝ × V →ₗ[ℝ] ℝ × V, (∀ z ∈ liftCone K, A z ∈ liftCone K) → A (liftPt p) = 0 →
      (∀ b ∈ spanLift B, A b = b) → ∀ z ∈ spanLift K, A z = projection K h p B z := by
  have hspec := projection_spec hK hcv hP hh hreg hB hpB
  obtain ⟨hp, hBW, hsup, hchar⟩ := regular_data hK hcv hP hh
    (isTangentCentre_of_regular hreg) hB hpB
  refine ⟨fun z hz => ?_, hspec.2.2.2.1, hspec.2.1, fun A hA hAp hAB z hz => ?_⟩
  · have : projection K h p B z ∈ (liftCone B : Set (ℝ × V)) := by
      rw [← hspec.2.2.2.2]; exact ⟨z, hz, rfl⟩
    exact ProjectiveFaces.Homogeneous.liftCone_mono (lf_subset hB) this
  obtain ⟨L, L', T, T', hL, hL', hne, hpL, hpL', hT, hT'⟩ := isTangentCentre_of_regular hreg
  have hW := (core hK hcv hP hh hL hL' hne hpL hpL' hT hT' hB hpB).1
  -- `A` kills each tangent span, hence `W_p`
  have hkillT : ∀ {M : Set V} {S : Submodule ℝ (ℝ × V)}, IsLineFace K M → IsTangentSpan M p S →
      ∀ t ∈ S, A t = 0 := by
    intro M S hM hS t ht
    refine eq_zero_of_dual hK hcv fun f hf => ?_
    have := hS.2.2.2 (f ∘ₗ A) (fun x hx => hf _ (hA _
      (ProjectiveFaces.Homogeneous.liftPt_mem_liftCone (lf_subset hM hx))))
      (by simp [hAp]) t ht
    simpa using this
  have hkill : ∀ w ∈ centreSpace K h p, A w = 0 := by
    intro w hw
    rw [hW, Submodule.mem_sup] at hw
    obtain ⟨t, ht, t', ht', rfl⟩ := hw
    rw [map_add, hkillT hL hT t ht, hkillT hL' hT' t' ht', add_zero]
  obtain ⟨hPB, hzP⟩ := hspec.1 z hz
  have hz' : z = projection K h p B z + (z - projection K h p B z) := by abel
  rw [hz', map_add, hAB _ hPB, hkill _ hzP, add_zero, ← hz']

/-- **Proposition 3.2, first clause, with the tangent spans written out.** If `p` is smooth on two
distinct line faces `L`, `L'` through it, with supporting functionals `f`, `f'` there, then
`W_p = T_p(L) + T_p(L')`. -/
theorem centreSpace_eq_tangentSpans (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {p : V} {L L' : Set V}
    (hL : IsLineFace K L) (hL' : IsLineFace K L') (hne : L ≠ L') (hs : SmoothAt L p)
    (hs' : SmoothAt L' p) {f f' : V →ₗ[ℝ] ℝ} (hf : IsSupportAt L p f) (hf' : IsSupportAt L' p f') :
    centreSpace K h p = tangentSpan L p f ⊔ tangentSpan L' p f' := by
  have hp := extreme_of_two_lines hP hL hL' hne hs.1 hs'.1
  exact (projectFromRegular hK hcv hP hh ⟨hp, L, L', hL, hL', hne, hs, hs'⟩).1 L L' _ _ hL hL'
    hne hs.1 hs'.1 (isTangentSpan_tangentSpan hs hf) (isTangentSpan_tangentSpan hs' hf')

/-- `W_p` does not depend on the choice of exposing functionals, for a regular centre `p`. -/
theorem centreSpace_indep (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h h' : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) (hh' : IsExposingFamily K h')
    {p : V} (hreg : IsRegularCentre K p) : centreSpace K h p = centreSpace K h' p := by
  obtain ⟨L, L', T, T', hL, hL', hne, hpL, hpL', hT, hT'⟩ := isTangentCentre_of_regular hreg
  rw [(projectFromRegular hK hcv hP hh hreg).1 L L' T T' hL hL' hne hpL hpL' hT hT',
    (projectFromRegular hK hcv hP hh' hreg).1 L L' T T' hL hL' hne hpL hpL' hT hT']

end ProjectiveFaces.Projection
