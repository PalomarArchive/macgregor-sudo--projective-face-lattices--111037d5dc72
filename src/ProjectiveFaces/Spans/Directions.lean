module

public import ProjectiveFaces.PlaneTopology
public import ProjectiveFaces.Faces.Exposed
public import ProjectiveFaces.Faces.Support

/-!
# Two line faces share no direction

In a projective plane of faces, two distinct line faces `L`, `L'` have affine hulls with no common
nonzero direction: `vectorSpan L ⊓ vectorSpan L' = ⊥`. This is the affine form of Lemma 3.1; the
setting is that of D. Labardini-Fragoso, M. Neumann-Coto, M. Takane, *Cones and convex bodies with
modular face lattices*, Proc. Amer. Math. Soc. 140 (2012), 4337–4350.

Proof. Suppose `v ≠ 0` is a common direction. Through relative interior points of `L` and `L'`
take maximal chords parallel to `v`; their ends are extreme points of `K`, because the relative
boundary of a line face consists of extreme points. Joining the forward end `α` of a chord in `L`
to the backward end `β` of a chord in `L'` by a line face `G`, the exposing functional of `G` is
zero at `α` and positive further back along the first chord, so decreases along `v`; it is zero at
`β` and positive further along the second chord, so increases along `v`. For this both ends must
differ from the common point `p` of `L`, `L'`; when the choice fails for `v` it succeeds for `-v`,
unless both chords end at `p` on the same side, and then `L ∩ L'` contains a segment.
-/

@[expose] public section

namespace ProjectiveFaces.Spans

open Set Module
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Homogeneous (liftPt liftCone liftPt_mem_liftCone slice)
open ProjectiveFaces.PlaneTopology (lineFace_frontier)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- A maximal chord of a compact set through a relative interior point in a direction of its
affine hull ends, at positive distance, in the relative boundary. -/
theorem exists_chord_end {L : Set V} (hLc : IsCompact L) {c v : V}
    (hc : c ∈ intrinsicInterior ℝ L) (hv : v ∈ vectorSpan ℝ L) (hv0 : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ c + t • v ∈ intrinsicFrontier ℝ L := by
  have hcL : c ∈ L := intrinsicInterior_subset hc
  set T : Set ℝ := {t | 0 ≤ t ∧ c + t • v ∈ L} with hTdef
  have hTc : IsClosed T :=
    (isClosed_le continuous_const continuous_id).inter
      (hLc.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hLc.isBounded
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hTb : Bornology.IsBounded T := by
    refine (Metric.isBounded_Icc (0 : ℝ) ((R + ‖c‖) / ‖v‖)).subset ?_
    intro t ht
    refine ⟨ht.1, ?_⟩
    rw [le_div_iff₀ hvpos]
    have h1 : ‖t • v‖ ≤ ‖c + t • v‖ + ‖c‖ := by
      have := norm_sub_le (c + t • v) c
      simpa using this
    rw [norm_smul, Real.norm_of_nonneg ht.1] at h1
    linarith [hR _ ht.2]
  have hTk : IsCompact T := Metric.isCompact_of_isClosed_isBounded hTc hTb
  obtain ⟨t, ⟨ht0, htL⟩, htmax⟩ := hTk.exists_isGreatest ⟨0, le_refl 0, by simpa using hcL⟩
  have hcA : c ∈ affineSpan ℝ L := mem_affineSpan ℝ hcL
  have hdir : ∀ w ∈ vectorSpan ℝ L, c + w ∈ affineSpan ℝ L := by
    intro w hw
    have := AffineSubspace.vadd_mem_of_mem_direction
      (by rwa [direction_affineSpan]) hcA
    simpa [vadd_eq_add, add_comm] using this
  -- the chord has positive length
  obtain ⟨ε, hε, hεL⟩ := ProjectiveFaces.Faces.extend_past_intrinsicInterior hc
    (hdir (-v) (neg_mem hv))
  have hεT : ε ∈ T := ⟨hε.le, by simpa using hεL⟩
  have htpos : 0 < t := lt_of_lt_of_le hε (htmax hεT)
  refine ⟨t, htpos, ?_⟩
  rw [← intrinsicClosure_sdiff_intrinsicInterior]
  refine ⟨subset_intrinsicClosure htL, fun hint => ?_⟩
  obtain ⟨δ, hδ, hδL⟩ := ProjectiveFaces.Faces.extend_past_intrinsicInterior hint hcA
  have hmem : t * (1 + δ) ∈ T := by
    refine ⟨by positivity, ?_⟩
    have : c + t • v + δ • (c + t • v - c) = c + (t * (1 + δ)) • v := by
      rw [add_sub_cancel_left, smul_smul, add_assoc, ← add_smul]
      congr 2
      ring
    rw [← this]
    exact hδL
  have := htmax hmem
  nlinarith

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
include hK hcv hP

/-- A line face crossing two line faces in the pattern of a common direction is impossible: the
exposing functional of the join would both decrease and increase along `v`. -/
theorem no_cross {L L' : Set V} (hL : IsLineFace K L) (hL' : IsLineFace K L') {p : V}
    (hint : L ∩ L' = {p}) {v α β : V} (hv0 : v ≠ 0)
    (hα : α ∈ L ∩ K.extremePoints ℝ) (hβ : β ∈ L' ∩ K.extremePoints ℝ) (hαp : α ≠ p)
    (hβp : β ≠ p) {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 0 < τ') (hα' : α - τ • v ∈ L)
    (hβ' : β + τ' • v ∈ L') : False := by
  have hA := hP.lineAxioms
  have hsing : ∀ {x}, x ∈ L → x ∈ L' → x = p := by
    intro x hx hx'
    have : x ∈ L ∩ L' := ⟨hx, hx'⟩
    rw [hint] at this; exact this
  have hαβ : α ≠ β := fun h => hαp (hsing hα.1 (h ▸ hβ.1))
  obtain ⟨hG, hαG, hβG⟩ := join_spec hK hA hα.2 hβ.2 hαβ
  set G := (join K α β : Set V)
  have hGL : G ≠ L := fun h => hβp (hsing (h ▸ hβG) hβ.1)
  have hGL' : G ≠ L' := fun h => hαp (hsing hα.1 (h ▸ hαG))
  have hGLs : G ∩ L = {α} := by
    obtain ⟨hi, -⟩ := meet_spec hA hG hL hGL
    have : α ∈ G ∩ L := ⟨hαG, hα.1⟩
    rw [hi] at this ⊢
    rw [this]
  have hGL's : G ∩ L' = {β} := by
    obtain ⟨hi, -⟩ := meet_spec hA hG hL' hGL'
    have : β ∈ G ∩ L' := ⟨hβG, hβ.1⟩
    rw [hi] at this ⊢
    rw [this]
  have hτv : τ • v ≠ 0 := smul_ne_zero hτ.ne' hv0
  have hτ'v : τ' • v ≠ 0 := smul_ne_zero hτ'.ne' hv0
  have hαG' : α - τ • v ∉ G := by
    intro h
    have : α - τ • v ∈ G ∩ L := ⟨h, hα'⟩
    rw [hGLs] at this
    exact hτv (by simpa using this)
  have hβG' : β + τ' • v ∉ G := by
    intro h
    have : β + τ' • v ∈ G ∩ L' := ⟨h, hβ'⟩
    rw [hGL's] at this
    exact hτ'v (by simpa using this)
  obtain ⟨h, -, hpos, hzero⟩ := ProjectiveFaces.Faces.exposeCoatom hcv (lf_convex hG)
    (lf_isExtreme hG) (lf_nonempty hG) (lf_ne hG)
    (fun H hHc hH hGH => lf_max hG hHc hH hGH)
  have hval : ∀ y ∈ K, y ∉ G → 0 < h (liftPt y) := by
    intro y hy hyG
    refine lt_of_le_of_ne (hpos _ (liftPt_mem_liftCone hy)) (fun e => hyG ?_)
    have := (hzero (liftPt y)).mp ⟨liftPt_mem_liftCone hy, e.symm⟩
    have hs := slice (lf_convex hG)
    rw [← hs]
    exact this
  have hval0 : ∀ y ∈ G, h (liftPt y) = 0 := fun y hy =>
    ((hzero (liftPt y)).mpr (liftPt_mem_liftCone hy)).2
  have e1 : liftPt (α - τ • v) = liftPt α - τ • ((0 : ℝ), v) := by
    ext <;> simp [liftPt]
  have e2 : liftPt (β + τ' • v) = liftPt β + τ' • ((0 : ℝ), v) := by
    ext <;> simp [liftPt]
  have h1 := hval _ (lf_subset hL hα') hαG'
  have h2 := hval _ (lf_subset hL' hβ') hβG'
  rw [e1, map_sub, map_smul, hval0 α hαG, smul_eq_mul] at h1
  rw [e2, map_add, map_smul, hval0 β hβG, smul_eq_mul] at h2
  nlinarith

omit [FiniteDimensional ℝ V] hK hcv hP in
/-- Two rays from the common point of two line faces in one direction cannot both stay in the
faces. -/
theorem no_common_ray {L L' : Set V} (hL : IsLineFace K L) (hL' : IsLineFace K L') {p : V}
    (hint : L ∩ L' = {p}) {w : V} (hw : w ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haL : p + a • w ∈ L) (hbL : p + b • w ∈ L') : False := by
  have hpL : p ∈ L := (hint.symm ▸ mem_singleton p : p ∈ L ∩ L').1
  have hpL' : p ∈ L' := (hint.symm ▸ mem_singleton p : p ∈ L ∩ L').2
  set m := min a b
  have hm : 0 < m := lt_min ha hb
  have hmem : ∀ {F : Set V} {c : ℝ}, Convex ℝ F → p ∈ F → 0 < c → m ≤ c → p + c • w ∈ F →
      p + m • w ∈ F := by
    intro F c hF hpF hc hmc hcF
    have := hF.add_smul_mem hpF hcF (t := m / c) ⟨by positivity, (div_le_one hc).mpr hmc⟩
    rwa [smul_smul, div_mul_cancel₀ m hc.ne'] at this
  have h1 := hmem (lf_convex hL) hpL ha (min_le_left a b) haL
  have h2 := hmem (lf_convex hL') hpL' hb (min_le_right a b) hbL
  have : p + m • w ∈ L ∩ L' := ⟨h1, h2⟩
  rw [hint] at this
  have : m • w = 0 := by simpa using this
  exact smul_ne_zero hm.ne' hw this

/-- **Directions of line faces.** Two distinct line faces have no common nonzero direction. -/
theorem vectorSpan_inf_eq_bot {L L' : Set V} (hL : IsLineFace K L) (hL' : IsLineFace K L')
    (hne : L ≠ L') : vectorSpan ℝ L ⊓ vectorSpan ℝ L' = ⊥ := by
  have hA := hP.lineAxioms
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  by_contra hv0
  obtain ⟨hvL, hvL'⟩ := Submodule.mem_inf.mp hv
  obtain ⟨hint, -⟩ := meet_spec hA hL hL' hne
  set p := meet L L'
  obtain ⟨c, hc⟩ := (lf_nonempty hL).intrinsicInterior (lf_convex hL)
  obtain ⟨c', hc'⟩ := (lf_nonempty hL').intrinsicInterior (lf_convex hL')
  have hLc := lf_isCompact hL hK
  have hLc' := lf_isCompact hL' hK
  have hnv0 : -v ≠ 0 := neg_ne_zero.mpr hv0
  obtain ⟨t₁, ht₁, ha₁⟩ := exists_chord_end hLc hc hvL hv0
  obtain ⟨t₂, ht₂, ha₂⟩ := exists_chord_end hLc hc (neg_mem hvL) hnv0
  obtain ⟨s₁, hs₁, hb₁⟩ := exists_chord_end hLc' hc' hvL' hv0
  obtain ⟨s₂, hs₂, hb₂⟩ := exists_chord_end hLc' hc' (neg_mem hvL') hnv0
  rw [(lineFace_frontier hK hcv hP hL).1] at ha₁ ha₂
  rw [(lineFace_frontier hK hcv hP hL').1] at hb₁ hb₂
  have hcL : c ∈ L := intrinsicInterior_subset hc
  have hcL' : c' ∈ L' := intrinsicInterior_subset hc'
  -- the four chord ends
  set aP := c + t₁ • v
  set aM := c + t₂ • -v
  set bP := c' + s₁ • v
  set bM := c' + s₂ • -v
  have eaP : aP - t₁ • v = c := by simp [aP]
  have eaM : aM - t₂ • -v = c := by simp [aM]
  have ebP : bP + s₁ • -v = c' := by simp [bP]
  have ebM : bM + s₂ • v = c' := by simp [bM]
  have hane : aP ≠ aM := by
    intro h
    have : (t₁ + t₂) • v = 0 := by
      have := congrArg (fun x => x - c) h
      simp only [aP, aM, add_sub_cancel_left, smul_neg] at this
      rw [add_smul, this, neg_add_cancel]
    exact smul_ne_zero (by linarith) hv0 this
  have hbne : bP ≠ bM := by
    intro h
    have : (s₁ + s₂) • v = 0 := by
      have := congrArg (fun x => x - c') h
      simp only [bP, bM, add_sub_cancel_left, smul_neg] at this
      rw [add_smul, this, neg_add_cancel]
    exact smul_ne_zero (by linarith) hv0 this
  by_cases h1 : aP ≠ p ∧ bM ≠ p
  · exact no_cross hK hcv hP hL hL' hint hv0 ha₁ hb₂ h1.1 h1.2 ht₁ hs₂ (eaP ▸ hcL)
      (ebM ▸ hcL')
  by_cases h2 : aM ≠ p ∧ bP ≠ p
  · exact no_cross hK hcv hP hL hL' hint hnv0 ha₂ hb₁ h2.1 h2.2 ht₂ hs₁ (eaM ▸ hcL)
      (ebP ▸ hcL')
  rw [not_and_or, not_not, not_not] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hane (h1.trans h2.symm)
  · -- `c = p - t₁ v` and `c' = p - s₁ v`
    refine no_common_ray hL hL' hint hnv0 ht₁ hs₁ ?_ ?_
    · have : p + t₁ • -v = c := by rw [← h1, ← eaP, smul_neg, sub_eq_add_neg]
      rw [this]; exact hcL
    · have : p + s₁ • -v = c' := by rw [← h2, ebP]
      rw [this]; exact hcL'
  · -- `c = p + t₂ v` and `c' = p + s₂ v`
    refine no_common_ray hL hL' hint hv0 ht₂ hs₂ ?_ ?_
    · have : p + t₂ • v = c := by rw [← h2, ← eaM, smul_neg, sub_neg_eq_add]
      rw [this]; exact hcL
    · have : p + s₂ • v = c' := by rw [← h1, ebM]
      rw [this]; exact hcL'
  · exact hbne (h2.trans h1.symm)

end Plane

end ProjectiveFaces.Spans
