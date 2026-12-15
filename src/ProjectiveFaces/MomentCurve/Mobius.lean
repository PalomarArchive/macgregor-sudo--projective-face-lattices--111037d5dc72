module

public import ProjectiveFaces.MomentCurve.Band

/-!
# The trigonometric moment curve: the support family is an open Möbius band

The open Möbius band is the quotient of the strip `ℝ × (-1, 1)` by the glide reflection
`(s, u) ↦ (s + 1, -u)`. A point `(s, u)` of the strip gives the pair of angles
`a = π s - π (1 + u)/2`, `b = π s + π (1 + u)/2`, whose midpoint is `π s` and whose gap
`π (1 + u)` lies in `(0, 2π)`; the support functional through `γ(a)` and `γ(b)` is `Phi a b`.
Two points of the strip give the same functional exactly when they differ by a power of the
glide reflection, every member of the family arises, and the map is open because the smooth left
inverse of `Phi` built from the roots of `z² - σ₁ z + σ₂` recovers the two angles locally. So the
induced map from the Möbius band to the family is a homeomorphism. This is the paper's
identification of the family with the space of unordered pairs of distinct points of the circle,
an open Möbius band.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.MomentCurve

open ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.DiscProduct Set
open Complex Topology

attribute [local irreducible] Phi

/-- The open strip `ℝ × (-1, 1)`. -/
abbrev Strip := {p : ℝ × ℝ // p.2 ∈ Ioo (-1 : ℝ) 1}

/-- Two points of the strip differ by the `k`-th power of the glide reflection
`(s, u) ↦ (s + 1, -u)`. -/
def mobRel (p q : Strip) : Prop :=
  ∃ k : ℤ, q.1.1 = p.1.1 + k ∧ q.1.2 = if Even k then p.1.2 else -p.1.2

theorem mobRel_refl (p : Strip) : mobRel p p := ⟨0, by simp, by simp⟩

theorem mobRel_symm {p q : Strip} (h : mobRel p q) : mobRel q p := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨-k, by rw [h1]; push_cast; ring, ?_⟩
  by_cases hk : Even k
  · rw [ite_eq_left hk] at h2; rw [ite_eq_left hk.neg]; linarith
  · have hk' : ¬ Even (-k) := fun h => hk (by simpa using h.neg)
    rw [ite_eq_right hk] at h2; rw [ite_eq_right hk']; linarith

theorem mobRel_trans {p q r : Strip} (h : mobRel p q) (h' : mobRel q r) : mobRel p r := by
  obtain ⟨k, h1, h2⟩ := h
  obtain ⟨l, h3, h4⟩ := h'
  refine ⟨k + l, by rw [h3, h1]; push_cast; ring, ?_⟩
  by_cases hk : Even k <;> by_cases hl : Even l
  · rw [ite_eq_left hk] at h2; rw [ite_eq_left hl] at h4; rw [ite_eq_left (hk.add hl)]; linarith
  · have hl' := Int.not_even_iff_odd.1 hl
    have : ¬ Even (k + l) := Int.not_even_iff_odd.2 (hk.add_odd hl')
    rw [ite_eq_left hk] at h2; rw [ite_eq_right hl] at h4; rw [ite_eq_right this]; linarith
  · have hk' := Int.not_even_iff_odd.1 hk
    have : ¬ Even (k + l) := Int.not_even_iff_odd.2 (hk'.add_even hl)
    rw [ite_eq_right hk] at h2; rw [ite_eq_left hl] at h4; rw [ite_eq_right this]; linarith
  · have hk' := Int.not_even_iff_odd.1 hk
    have hl' := Int.not_even_iff_odd.1 hl
    rw [ite_eq_right hk] at h2; rw [ite_eq_right hl] at h4; rw [ite_eq_left (hk'.add_odd hl')]; linarith

/-- The glide equivalence on the strip. -/
def mobSetoid : Setoid Strip where
  r := mobRel
  iseqv := ⟨mobRel_refl, mobRel_symm, mobRel_trans⟩

/-- **The open Möbius band**: the strip `ℝ × (-1, 1)` modulo the glide reflection
`(s, u) ↦ (s + 1, -u)`, with the quotient topology. -/
abbrev Mobius := Quotient mobSetoid

/-- The first angle `π s - π (1 + u)/2`. -/
def arcA (p : ℝ × ℝ) : ℝ := Real.pi * p.1 - Real.pi * (1 + p.2) / 2

/-- The second angle `π s + π (1 + u)/2`. -/
def arcB (p : ℝ × ℝ) : ℝ := Real.pi * p.1 + Real.pi * (1 + p.2) / 2

/-- The support functional attached to a point of the strip. -/
def mobMap (p : Strip) : ℝ × U 4 := Phi (arcA p.1) (arcB p.1)

/-- `γ(a) = γ(b)` exactly when `b - a` is an integer multiple of `2π`. -/
theorem gam_eq_iff_int {a b : ℝ} : gam a = gam b ↔ ∃ k : ℤ, b = a + 2 * Real.pi * k := by
  rw [gam_eq_iff_exp, eq_comm, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp at h
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]; push_cast; ring

/-- An integer whose double has absolute value less than two is zero. -/
theorem int_eq_zero_of {j : ℤ} (h1 : (-2 : ℝ) < 2 * j) (h2 : (2 * j : ℝ) < 2) : j = 0 := by
  have a1 : (-1 : ℝ) < j := by linarith
  have a2 : (j : ℝ) < 1 := by linarith
  have b1 : (-1 : ℤ) < j := by exact_mod_cast a1
  have b2 : j < 1 := by exact_mod_cast a2
  omega

theorem arcB_sub_arcA (p : ℝ × ℝ) : arcB p - arcA p = Real.pi * (1 + p.2) := by
  simp only [arcA, arcB]; ring

theorem gam_arc_ne (p : Strip) : gam (arcA p.1) ≠ gam (arcB p.1) := by
  intro h
  obtain ⟨k, hk⟩ := gam_eq_iff_int.1 h
  have hd := arcB_sub_arcA p.1
  have hu := p.2
  have hπ := Real.pi_pos
  have e : (1 + p.1.2) = 2 * k := by
    have : Real.pi * (1 + p.1.2) = Real.pi * (2 * k) := by rw [← hd, hk]; ring
    exact mul_left_cancel₀ hπ.ne' this
  have b1 : (0 : ℝ) < k := by linarith [hu.1]
  have b2 : (k : ℝ) < 1 := by linarith [hu.2]
  have c1 : (0 : ℤ) < k := by exact_mod_cast b1
  have c2 : k < 1 := by exact_mod_cast b2
  omega

theorem mobMap_mem (p : Strip) : mobMap p ∈ supportFamily curveHull 0 := by
  rw [supportFamily_curve]; exact ⟨_, _, gam_arc_ne p, rfl⟩

/-- **Fibres of the parametrization**: two points of the strip give the same functional exactly
when they differ by a power of the glide reflection. -/
theorem mobMap_eq_iff {p q : Strip} : mobMap p = mobMap q ↔ mobRel p q := by
  have hπ := Real.pi_pos
  have hpu := p.2
  have hqu := q.2
  constructor
  · intro h
    rcases (Phi_eq_iff (gam_arc_ne p)).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨m, hm⟩ := gam_eq_iff_int.1 h1
      obtain ⟨n, hn⟩ := gam_eq_iff_int.1 h2
      simp only [arcA, arcB] at hm hn
      have hs : q.1.1 = p.1.1 + (m + n) := by
        have : Real.pi * (2 * q.1.1) = Real.pi * (2 * (p.1.1 + (m + n))) := by linarith
        linarith [mul_left_cancel₀ hπ.ne' this]
      have hdu : q.1.2 = p.1.2 + 2 * ((n : ℝ) - m) := by
        have : Real.pi * q.1.2 = Real.pi * (p.1.2 + 2 * ((n : ℝ) - m)) := by linarith
        exact mul_left_cancel₀ hπ.ne' this
      have hz : n - m = 0 := int_eq_zero_of (by push_cast; linarith [hpu.1, hpu.2, hqu.1, hqu.2])
        (by push_cast; linarith [hpu.1, hpu.2, hqu.1, hqu.2])
      have hnm : n = m := by omega
      subst hnm
      refine ⟨n + n, by rw [hs]; push_cast; ring, ?_⟩
      rw [ite_eq_left (Even.add_self n)]; rw [hdu]; ring
    · obtain ⟨m, hm⟩ := gam_eq_iff_int.1 h1
      obtain ⟨n, hn⟩ := gam_eq_iff_int.1 h2
      simp only [arcA, arcB] at hm hn
      have hs : q.1.1 = p.1.1 + (m + n) := by
        have : Real.pi * (2 * q.1.1) = Real.pi * (2 * (p.1.1 + (m + n))) := by linarith
        linarith [mul_left_cancel₀ hπ.ne' this]
      have hdu : q.1.2 = -p.1.2 + 2 * ((m : ℝ) - n - 1) := by
        have : Real.pi * q.1.2 = Real.pi * (-p.1.2 + 2 * ((m : ℝ) - n - 1)) := by linarith
        exact mul_left_cancel₀ hπ.ne' this
      have hz : m - n - 1 = 0 := int_eq_zero_of (by push_cast; linarith [hpu.1, hpu.2, hqu.1, hqu.2])
        (by push_cast; linarith [hpu.1, hpu.2, hqu.1, hqu.2])
      have hnm : m = n + 1 := by omega
      subst hnm
      refine ⟨n + 1 + n, by rw [hs]; push_cast; ring, ?_⟩
      have : ¬ Even (n + 1 + n) := by
        rw [Int.not_even_iff_odd]; exact ⟨n, by ring⟩
      rw [ite_eq_right this, hdu]; push_cast; ring
  · rintro ⟨k, h1, h2⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · have he : Even (2 * m) := even_two_mul m
      rw [ite_eq_left he] at h2
      refine Phi_congr (gam_eq_iff_int.2 ⟨m, ?_⟩) (gam_eq_iff_int.2 ⟨m, ?_⟩) <;>
        simp only [arcA, arcB, h1, h2] <;> push_cast <;> ring
    · have he : ¬ Even (2 * m + 1) := by rw [Int.not_even_iff_odd]; exact odd_two_mul_add_one m
      rw [ite_eq_right he] at h2
      show Phi (arcA p.1) (arcB p.1) = Phi (arcA q.1) (arcB q.1)
      rw [Phi_symm (arcA q.1)]
      refine Phi_congr (gam_eq_iff_int.2 ⟨m + 1, ?_⟩) (gam_eq_iff_int.2 ⟨m, ?_⟩) <;>
        simp only [arcA, arcB, h1, h2] <;> push_cast <;> ring

/-- Every member of the family comes from the strip. -/
theorem mobMap_surj {e : ℝ × U 4} (he : e ∈ supportFamily curveHull 0) :
    ∃ p : Strip, mobMap p = e := by
  rw [supportFamily_curve] at he
  obtain ⟨a, b, hab, rfl⟩ := he
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by linarith
  set d := toIocMod h2π 0 (b - a) with hd
  have hdmem := toIocMod_mem_Ioc h2π 0 (b - a)
  rw [zero_add] at hdmem
  obtain ⟨n, hn⟩ : ∃ n : ℤ, d = b - a - n * (2 * Real.pi) := by
    refine ⟨toIocDiv h2π 0 (b - a), ?_⟩
    rw [hd, toIocMod, zsmul_eq_mul]
  have hb' : gam (a + d) = gam b := gam_eq_iff_int.2 ⟨n, by rw [hn]; ring⟩
  have hd2 : d ≠ 2 * Real.pi := by
    intro h
    apply hab
    rw [← hb', h]; exact gam_eq_iff_int.2 ⟨1, by push_cast; ring⟩
  have hdlt : d < 2 * Real.pi := lt_of_le_of_ne hdmem.2 hd2
  refine ⟨⟨((a + (a + d)) / (2 * Real.pi), d / Real.pi - 1), ?_, ?_⟩, ?_⟩
  · show -1 < d / Real.pi - 1
    have : 0 < d / Real.pi := div_pos hdmem.1 hπ
    linarith
  · show d / Real.pi - 1 < 1
    have : d / Real.pi < 2 := by rw [div_lt_iff₀ hπ]; linarith
    linarith
  · show Phi (arcA _) (arcB _) = Phi a b
    refine Phi_congr (by congr 1; simp only [arcA]; field_simp; ring) ?_
    rw [← hb']; congr 1; simp only [arcB]; field_simp; ring

theorem continuous_mobMap : Continuous mobMap := by
  have hA : Continuous fun p : Strip => arcA p.1 := by unfold arcA; fun_prop
  have hB : Continuous fun p : Strip => arcB p.1 := by unfold arcB; fun_prop
  have hP : Continuous fun s : ℝ × ℝ => Phi s.1 s.2 :=
    contDiff_Phi.continuous
  have hAB : Continuous fun p : Strip => (arcA p.1, arcB p.1) := hA.prodMk hB
  exact Continuous.comp (g := fun s : ℝ × ℝ => Phi s.1 s.2) hP hAB

/-! ### Openness through the local left inverse -/

/-- The point of the strip with angles `(a, b)`. -/
def toStrip (ab : ℝ × ℝ) : ℝ × ℝ :=
  ((ab.1 + ab.2) / (2 * Real.pi), (ab.2 - ab.1) / Real.pi - 1)

theorem arc_toStrip (ab : ℝ × ℝ) : arcA (toStrip ab) = ab.1 ∧ arcB (toStrip ab) = ab.2 := by
  have hπ := Real.pi_pos.ne'
  constructor <;> simp only [arcA, arcB, toStrip] <;> field_simp <;> ring

theorem toStrip_arc (p : ℝ × ℝ) : toStrip (arcA p, arcB p) = p := by
  have hπ := Real.pi_pos.ne'
  ext <;> simp only [arcA, arcB, toStrip] <;> field_simp <;> ring

theorem toStrip_mem {ab : ℝ × ℝ} (h : ab.2 - ab.1 ∈ Ioo 0 (2 * Real.pi)) :
    (toStrip ab).2 ∈ Ioo (-1 : ℝ) 1 := by
  have hπ := Real.pi_pos
  simp only [toStrip]
  constructor
  · have : 0 < (ab.2 - ab.1) / Real.pi := div_pos h.1 hπ
    linarith
  · have : (ab.2 - ab.1) / Real.pi < 2 := by rw [div_lt_iff₀ hπ]; linarith [h.2]
    linarith

theorem continuous_toStrip : Continuous toStrip := by
  unfold toStrip
  show Continuous fun ab : ℝ × ℝ =>
    ((ab.1 + ab.2) / (2 * Real.pi), (ab.2 - ab.1) / Real.pi - 1)
  exact ((continuous_fst.add continuous_snd).div_const _).prodMk
    (((continuous_snd.sub continuous_fst).div_const _).sub continuous_const)

/-- **Local sections.** Near the image of a point of the strip there is a continuous map back
to the strip, sending that image to the point, whose composite with `mobMap` is the identity on
the family. -/
theorem local_section (p : Strip) :
    ∃ W : Set (ℝ × U 4), IsOpen W ∧ mobMap p ∈ W ∧ ∃ σ : ℝ × U 4 → ℝ × ℝ, ContinuousOn σ W ∧
      σ (mobMap p) = p.1 ∧ ∀ e ∈ supportFamily curveHull 0 ∩ W,
        ∃ h : (σ e).2 ∈ Ioo (-1 : ℝ) 1, mobMap ⟨σ e, h⟩ = e := by
  set a₀ := arcA p.1
  set b₀ := arcB p.1
  have hab₀ := gam_arc_ne p
  set δ := exp ((a₀ : ℂ) * I) - exp ((b₀ : ℂ) * I)
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 fun h => hab₀ (gam_eq_iff_exp.2 h)
  have hmem : (a₀, b₀) ∈ parV δ a₀ b₀ := by
    refine mem_parV.2 ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [div_self hδ0]; simp
  have hψc : ContinuousOn (psi δ a₀ b₀) (domPsi δ a₀ b₀) := (contDiffOn_psi δ a₀ b₀).continuousOn
  have hgap : ContinuousOn (fun e => (psi δ a₀ b₀ e).2 - (psi δ a₀ b₀ e).1) (domPsi δ a₀ b₀) :=
    (continuous_snd.comp_continuousOn hψc).sub (continuous_fst.comp_continuousOn hψc)
  set W := domPsi δ a₀ b₀ ∩ (fun e => (psi δ a₀ b₀ e).2 - (psi δ a₀ b₀ e).1) ⁻¹'
    Ioo 0 (2 * Real.pi)
  have hWo : IsOpen W := hgap.isOpen_inter_preimage (isOpen_domPsi δ a₀ b₀) isOpen_Ioo
  have hψ0 : psi δ a₀ b₀ (mobMap p) = (a₀, b₀) := left_parV hδ0 a₀ b₀ (a₀, b₀) hmem
  refine ⟨W, hWo, ⟨maps_parV hδ0 a₀ b₀ hmem, ?_⟩, fun e => toStrip (psi δ a₀ b₀ e),
    continuous_toStrip.comp_continuousOn (hψc.mono inter_subset_left), ?_, ?_⟩
  · show (psi δ a₀ b₀ (mobMap p)).2 - (psi δ a₀ b₀ (mobMap p)).1 ∈ Ioo 0 (2 * Real.pi)
    rw [hψ0]
    show arcB p.1 - arcA p.1 ∈ Ioo 0 (2 * Real.pi)
    rw [arcB_sub_arcA]
    have := p.2
    constructor <;> nlinarith [Real.pi_pos, this.1, this.2]
  · show toStrip (psi δ a₀ b₀ (mobMap p)) = p.1
    rw [hψ0]; exact toStrip_arc p.1
  · rintro e ⟨heE, heW, hgapW⟩
    refine ⟨toStrip_mem hgapW, ?_⟩
    have himg : e ∈ (fun s : ℝ × ℝ => Phi s.1 s.2) '' parV δ a₀ b₀ := by
      rw [← image_parV hδ0 a₀ b₀]; exact ⟨heE, heW⟩
    obtain ⟨s, hs, rfl⟩ := himg
    have hl := left_parV hδ0 a₀ b₀ s hs
    show Phi (arcA (toStrip _)) (arcB (toStrip _)) = Phi s.1 s.2
    rw [hl, (arc_toStrip s).1, (arc_toStrip s).2]

/-- The parametrization of the family by the strip, as a map into the family. -/
def mobMapE (p : Strip) : supportFamily curveHull 0 := ⟨mobMap p, mobMap_mem p⟩

theorem isOpenMap_mobMapE : IsOpenMap mobMapE := by
  intro V hV
  obtain ⟨V', hV'o, rfl⟩ := isOpen_induced_iff.1 hV
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨p, hpV, rfl⟩
  obtain ⟨W, hWo, hpW, σ, hσc, hσp, hsec⟩ := local_section p
  refine ⟨Subtype.val ⁻¹' (W ∩ σ ⁻¹' V'), ?_, ?_, ?_⟩
  · rintro z hz
    obtain ⟨hzW, hzV⟩ := hz
    obtain ⟨h, hm⟩ := hsec z ⟨z.2, hzW⟩
    exact ⟨⟨σ z, h⟩, hzV, Subtype.ext hm⟩
  · exact isOpen_induced (hσc.isOpen_inter_preimage hWo hV'o)
  · exact ⟨hpW, by show σ (mobMap p) ∈ V'; rw [hσp]; exact hpV⟩

/-- **Example 8.6, topology of the family.** The family of normalized supports of the convex
hull of the trigonometric moment curve is homeomorphic to the open Möbius band; the point
`(s, u)` of the strip goes to the support through `γ(π s ∓ π (1 + u)/2)`. -/
theorem supportFamily_mobius :
    ∃ Φ : Mobius ≃ₜ supportFamily curveHull 0,
      ∀ p : Strip, (Φ (Quotient.mk mobSetoid p) : ℝ × U 4) = Phi (arcA p.1) (arcB p.1) := by
  let F : Mobius → supportFamily curveHull 0 :=
    Quotient.lift mobMapE fun p q h => Subtype.ext (mobMap_eq_iff.2 h)
  have hinj : Function.Injective F := by
    intro x y hxy
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound (mobMap_eq_iff.1 (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective F := by
    rintro ⟨e, he⟩
    obtain ⟨p, hp⟩ := mobMap_surj he
    exact ⟨Quotient.mk _ p, Subtype.ext hp⟩
  have hcont : Continuous F :=
    Continuous.quotient_lift (continuous_mobMap.subtype_mk _) _
  have hopen : IsOpenMap F := by
    intro V hV
    have : F '' V = mobMapE '' (Quotient.mk mobSetoid ⁻¹' V) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        induction x using Quotient.inductionOn with
        | h p => exact ⟨p, hx, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨_, hp, rfl⟩
    rw [this]
    exact isOpenMap_mobMapE _ (hV.preimage continuous_quotient_mk')
  exact ⟨(Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen,
    fun p => rfl⟩

end ProjectiveFaces.MomentCurve
