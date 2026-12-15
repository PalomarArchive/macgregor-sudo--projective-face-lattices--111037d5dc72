module

public import ProjectiveFaces.SupportIncidence.Forward

/-!
# Normalized supports of a pyramid over a strictly convex body

Let `K = conv(B ∪ {a})` be a pyramid with apex `a ∉ aff B` over a strictly convex body `B`
(compact, convex, of positive dimension, relative boundary made of extreme points), with full
affine hull in `ℝ^N` and an interior point `c`. A member of the family `E` either vanishes on `B`
and is positive at `a` (there is exactly one such member), or vanishes at `a` and at exactly one
point `x` of `B`, a relative boundary point; then its zero set in `M = ext K` is `{a, x}`, and its
restriction to `B` is a supporting functional of `B` at `x`.

* `pyramid_shared`: condition (i) holds for every pyramid of this kind.
* `uniqueSupports_of_oneCommonZero`: condition (ii) forces a unique supporting hyperplane of `B`
  in `aff B` at each relative boundary point.
* `pyramid_oneCommonZero`: conversely, with unique supporting hyperplanes condition (ii) holds.
* `apex_isolated`: the apex is an isolated point of `M`.

This is the second paragraph of the proof of the paper's proposition on pairwise intersections of
zero sets.
-/

@[expose] public section

namespace ProjectiveFaces.SupportIncidence

open Set Module ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.SupportData
open ProjectiveFaces.Pyramid

variable {N : ℕ}

/-- `B` has a unique supporting hyperplane in its affine hull at each relative boundary point:
two affine functions that are nonnegative on `B`, vanish at the boundary point `x` and do not
vanish on all of `B` agree on `B` up to a positive factor. (An affine function on `aff B` is the
restriction of one on `ℝ^N`, and a hyperplane of `aff B` through `x` supporting `B` is the zero set
of such a function, determined by it up to a nonzero factor. Existence of a supporting hyperplane
at a relative boundary point is the supporting hyperplane theorem, so only uniqueness is
required.) -/
def UniqueSupports (B : Set (U N)) : Prop :=
  ∀ x ∈ intrinsicFrontier ℝ B, ∀ g g' : ℝ × U N,
    (∀ y ∈ B, 0 ≤ affEval g y) → affEval g x = 0 → (∃ y ∈ B, affEval g y ≠ 0) →
    (∀ y ∈ B, 0 ≤ affEval g' y) → affEval g' x = 0 → (∃ y ∈ B, affEval g' y ≠ 0) →
    ∃ t : ℝ, 0 < t ∧ ∀ y ∈ B, affEval g' y = t * affEval g y

theorem affEval_comb (e : ℝ × U N) (x y : U N) (θ : ℝ) :
    affEval e ((1 - θ) • x + θ • y) = (1 - θ) * affEval e x + θ * affEval e y := by
  rw [← affMap_apply, ← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap,
    AffineMap.lineMap_apply_module, affMap_apply, affMap_apply, smul_eq_mul, smul_eq_mul]

section Pyramid

variable {K B : Set (U N)} {a : U N} (hB : IsStrictBody B) (hP : IsPyramid K B a)
include hB hP

/-- An affine height function: zero on `B`, one at the apex. -/
theorem exists_height_coef : ∃ h : ℝ × U N, (∀ y ∈ B, affEval h y = 0) ∧ affEval h a = 1 := by
  obtain ⟨ℓ, c₀, hB', ha⟩ := exists_height hB.nonempty hP.1
  refine ⟨coefLin (-c₀) ℓ, fun y hy => ?_, ?_⟩
  · rw [affEval_coefLin, hB' y hy]; ring
  · rw [affEval_coefLin, ha]; ring

omit hB in
theorem nonneg_of_insert {e : ℝ × U N} (h : ∀ y ∈ insert a B, 0 ≤ affEval e y) :
    ∀ x ∈ K, 0 ≤ affEval e x := by
  rw [hP.2]
  exact fun x hx => convexHull_min (fun y hy => h y hy) (convex_nonneg e) hx

omit hB in
theorem zero_of_insert {e : ℝ × U N} (h : ∀ y ∈ insert a B, affEval e y = 0) :
    ∀ x ∈ K, affEval e x = 0 := by
  rw [hP.2]
  exact fun x hx => convexHull_min (fun y hy => h y hy) (convex_zero e) hx

omit hB in
theorem ext_subset_insert : K.extremePoints ℝ ⊆ insert a B := by
  rw [hP.2]; exact extremePoints_convexHull_subset

/-- The apex is an extreme point. -/
theorem apex_extreme : a ∈ K.extremePoints ℝ := by
  obtain ⟨h, hh0, hh1⟩ := exists_height_coef hB hP
  set g : ℝ × U N := ((1 : ℝ), (0 : U N)) - h
  have hg : ∀ x, affEval g x = 1 - affEval h x := fun x => by
    rw [affEval_sub_left]; simp [affEval]
  have hnn : ∀ x ∈ K, 0 ≤ affEval g x := nonneg_of_insert hP fun y hy => by
    rcases hy with rfl | hy
    · rw [hg, hh1]; norm_num
    · rw [hg, hh0 y hy]; norm_num
  obtain ⟨-, hF⟩ := zeroSet_face (by rw [hP.2]; exact convex_convexHull ℝ _) hnn
  have hFa : {x ∈ K | affEval g x = 0} = {a} := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      obtain ⟨θ, -, y, hy, rfl⟩ := (mem_pyramid_iff hB hP).1 hx
      rw [hg, affEval_comb, hh1, hh0 y hy] at hx0
      have hθ : θ = 0 := by linarith
      simp [hθ]
    · rintro rfl
      exact ⟨apex_mem hB hP, by rw [hg, hh1]; norm_num⟩
  rw [hFa] at hF
  exact isExtreme_singleton.1 hF

omit hB in
/-- Agreement of two normalized affine functions proportional on `B ∪ {a}`. -/
theorem agree (hfull : affineSpan ℝ K = ⊤) {c : U N} {e f : ℝ × U N} (he1 : affEval e c = 1)
    (hf1 : affEval f c = 1) {t : ℝ} (h : ∀ y ∈ insert a B, affEval f y = t * affEval e y) :
    f = e := by
  set g := f - t • e
  have hg : ∀ x, affEval g x = affEval f x - t * affEval e x := fun x => by
    rw [affEval_sub_left, affEval_smul_left]
  have hz : ∀ x ∈ K, affEval g x = 0 := zero_of_insert hP fun y hy => by
    rw [hg, h y hy]; ring
  have h0 : g = 0 := eq_zero_of_full hfull hz
  have hc : affEval g c = 0 := by rw [h0, affEval_zero]
  rw [hg, he1, hf1] at hc
  have ht : t = 1 := by linarith
  have h1 : f - (1 : ℝ) • e = 0 := by rw [← ht]; exact h0
  rw [one_smul] at h1
  exact sub_eq_zero.1 h1

/-- The two kinds of members of `E` for a pyramid. -/
theorem classify {c : U N} (hcK : c ∈ K) {e : ℝ × U N} (he : e ∈ supportFamily K c) :
    (0 < affEval e a ∧ ∀ y ∈ B, affEval e y = 0) ∨
      (affEval e a = 0 ∧ ∃ x ∈ B, x ∈ K.extremePoints ℝ ∧ x ∈ intrinsicFrontier ℝ B ∧
        ∀ y ∈ B, (affEval e y = 0 ↔ y = x)) := by
  obtain ⟨hnn, hc1, p, hp, q, hq, hpq, hp0, hq0⟩ := he
  have hnnB : ∀ y ∈ B, 0 ≤ affEval e y := fun y hy => hnn y (base_subset hB hP hy)
  rcases (hnn a (apex_mem hB hP)).lt_or_eq with hpos | h0
  · left
    have inB : ∀ z ∈ K.extremePoints ℝ, affEval e z = 0 → z ∈ B := fun z hz hz0 => by
      rcases ext_subset_insert hP hz with rfl | hzB
      · exact absurd hz0 hpos.ne'
      · exact hzB
    exact ⟨hpos, strict_zero_two hB hnnB (inB p hp hp0) (inB q hq hq0) hpq hp0 hq0⟩
  · right
    refine ⟨h0.symm, ?_⟩
    have hnot : ∃ y ∈ B, affEval e y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := zero_of_insert hP (e := e) (fun y hy => by
        rcases hy with rfl | hy
        · exact h0.symm
        · exact hcon y hy) c hcK
      rw [hc1] at this
      exact one_ne_zero this
    have fin : ∀ x ∈ K.extremePoints ℝ, x ≠ a → affEval e x = 0 →
        ∃ x ∈ B, x ∈ K.extremePoints ℝ ∧ x ∈ intrinsicFrontier ℝ B ∧
          ∀ y ∈ B, (affEval e y = 0 ↔ y = x) := by
      intro x hx hxa hx0
      have hxB : x ∈ B := (ext_subset_insert hP hx).resolve_left hxa
      obtain ⟨hfr, hun⟩ := strict_zero hB hnnB hxB hx0 hnot
      exact ⟨x, hxB, hx, hfr, fun y hy => ⟨hun y hy, fun h => h ▸ hx0⟩⟩
    by_cases hpa : p = a
    · exact fin q hq (fun h => hpq (hpa.trans h.symm)) hq0
    · exact fin p hp hpa hp0

/-- A support of `B` extended by zero at the apex and normalized at `c` lies in `E`. -/
theorem extend_support (hfull : affineSpan ℝ K = ⊤) {c : U N} (hc : c ∈ interior K)
    {φ : ℝ × U N} (hnnB : ∀ y ∈ B, 0 ≤ affEval φ y) {x : U N} (hxB : x ∈ B)
    (hxK : x ∈ K.extremePoints ℝ) (hx0 : affEval φ x = 0) (hne : ∃ y ∈ B, affEval φ y ≠ 0) :
    ∃ ε ∈ supportFamily K c, affEval ε a = 0 ∧
      ∃ s : ℝ, 0 < s ∧ ∀ y ∈ B, affEval ε y = s * affEval φ y := by
  obtain ⟨h, hh0, hh1⟩ := exists_height_coef hB hP
  set ψ := φ - affEval φ a • h
  have hψ : ∀ y, affEval ψ y = affEval φ y - affEval φ a * affEval h y := fun y => by
    rw [affEval_sub_left, affEval_smul_left]
  have hψB : ∀ y ∈ B, affEval ψ y = affEval φ y := fun y hy => by rw [hψ, hh0 y hy]; ring
  have hψa : affEval ψ a = 0 := by rw [hψ, hh1]; ring
  have hnn : ∀ x ∈ K, 0 ≤ affEval ψ x := nonneg_of_insert hP fun y hy => by
    rcases hy with rfl | hy
    · rw [hψa]
    · rw [hψB y hy]; exact hnnB y hy
  obtain ⟨y₀, hy₀, hy₀0⟩ := hne
  have hψne : ψ ≠ 0 := ne_zero_of_eval (x := y₀) (by rw [hψB y₀ hy₀]; exact hy₀0)
  obtain ⟨hpos, hS, hsame⟩ :=
    renormalize hfull hψne hnn ⟨x, base_subset hB hP hxB, by rw [hψB x hxB, hx0]⟩ hc
  have hax : a ≠ x := fun h => apex_not_mem hP (h ▸ hxB)
  refine ⟨renormAt c ψ, mem_family hS (apex_extreme hB hP) hxK hax ((hsame a).2 hψa)
    ((hsame x).2 (by rw [hψB x hxB, hx0])), (hsame a).2 hψa, (affEval ψ c)⁻¹,
    inv_pos.2 hpos, fun y hy => ?_⟩
  rw [affEval_renormAt, hψB y hy]

/-- A normalized support vanishing on the base. -/
theorem base_support (hfull : affineSpan ℝ K = ⊤) {c : U N} (hc : c ∈ interior K) :
    ∃ e, IsSupport K c e ∧ ∀ y ∈ B, affEval e y = 0 := by
  obtain ⟨h, hh0, hh1⟩ := exists_height_coef hB hP
  have hnn : ∀ x ∈ K, 0 ≤ affEval h x := nonneg_of_insert hP fun y hy => by
    rcases hy with rfl | hy
    · rw [hh1]; norm_num
    · rw [hh0 y hy]
  obtain ⟨b, hb⟩ := hB.nonempty
  obtain ⟨-, hS, hsame⟩ := renormalize hfull (ne_zero_of_eval (x := a) (by rw [hh1]; norm_num))
    hnn ⟨b, base_subset hB hP hb, hh0 b hb⟩ hc
  exact ⟨_, hS, fun y hy => (hsame y).2 (hh0 y hy)⟩

/-- The extreme points of `B` are the extreme points of `K` lying in `B`. -/
theorem ext_base : B.extremePoints ℝ = B ∩ K.extremePoints ℝ :=
  (base_isFace hB hP).1.2.extremePoints_eq

/-- Condition (i) holds for a pyramid over a strictly convex body. -/
theorem pyramid_shared (hfull : affineSpan ℝ K = ⊤) {c : U N} (hc : c ∈ interior K) :
    SharedZeros K c := by
  -- the apex together with an extreme point of the base
  have apexCase : ∀ q ∈ K.extremePoints ℝ, q ∈ B →
      ∃ e ∈ supportFamily K c, affEval e a = 0 ∧ affEval e q = 0 := by
    intro q hq hqB
    have hqB' : q ∈ B.extremePoints ℝ := by rw [ext_base hB hP]; exact ⟨hqB, hq⟩
    obtain ⟨g₀, hle, huniq⟩ := exposed_of_extreme hB hqB'
    obtain ⟨b, hb, hbq⟩ := exists_ne_of_one_le_finrank hB.2.2.1 hqB
    have hφ : ∀ y, affEval (coefLin (-g₀ q) g₀) y = g₀ y - g₀ q := fun y => by
      rw [affEval_coefLin]; ring
    obtain ⟨ε, hε, hεa, s, -, hs⟩ := extend_support hB hP hfull hc (φ := coefLin (-g₀ q) g₀)
      (fun y hy => by rw [hφ]; linarith [hle y hy]) hqB hq (by rw [hφ]; ring)
      ⟨b, hb, fun h => hbq (huniq b hb (by rw [hφ] at h; linarith))⟩
    exact ⟨ε, hε, hεa, by rw [hs q hqB, hφ]; ring⟩
  intro p hp q hq hpq
  rcases ext_subset_insert hP hp with rfl | hpB
  · rcases ext_subset_insert hP hq with rfl | hqB
    · exact absurd rfl hpq
    · exact apexCase q hq hqB
  · rcases ext_subset_insert hP hq with rfl | hqB
    · obtain ⟨e, he, h1, h2⟩ := apexCase p hp hpB
      exact ⟨e, he, h2, h1⟩
    · obtain ⟨e, he, hz⟩ := base_support hB hP hfull hc
      exact ⟨e, mem_family he hp hq hpq (hz p hpB) (hz q hqB), hz p hpB, hz q hqB⟩

/-- Condition (ii) forces a unique supporting hyperplane of the base at each boundary point. -/
theorem uniqueSupports_of_oneCommonZero (hfull : affineSpan ℝ K = ⊤) {c : U N}
    (hc : c ∈ interior K) (hii : OneCommonZero K c) : UniqueSupports B := by
  intro x hx g g' hg hgx hgne hg' hg'x hg'ne
  have hxB : x ∈ B := intrinsicFrontier_subset_of_closed hB.1.isClosed hx
  have hxK : x ∈ K.extremePoints ℝ := by
    have := hB.2.2.2 hx
    rw [ext_base hB hP] at this
    exact this.2
  obtain ⟨ε, hε, hεa, s, hs, hεB⟩ := extend_support hB hP hfull hc hg hxB hxK hgx hgne
  obtain ⟨ε', hε', hε'a, s', hs', hε'B⟩ := extend_support hB hP hfull hc hg' hxB hxK hg'x hg'ne
  by_cases hεε : ε = ε'
  · refine ⟨s / s', div_pos hs hs', fun y hy => ?_⟩
    have h1 := hεB y hy
    rw [hεε, hε'B y hy] at h1
    field_simp
    linarith
  · exfalso
    obtain ⟨z, -, huniq⟩ := hii ε hε ε' hε' hεε
    have ha := huniq a ⟨⟨apex_extreme hB hP, hεa⟩, ⟨apex_extreme hB hP, hε'a⟩⟩
    have hx' := huniq x ⟨⟨hxK, show affEval ε x = 0 by rw [hεB x hxB, hgx]; ring⟩,
      ⟨hxK, show affEval ε' x = 0 by rw [hε'B x hxB, hg'x]; ring⟩⟩
    exact apex_not_mem hP ((ha.trans hx'.symm) ▸ hxB)

omit hB in
/-- A member positive at the apex and a member vanishing at the apex share exactly one zero. -/
theorem common_mixed {e f : ℝ × U N} (hea : 0 < affEval e a)
    (heB : ∀ y ∈ B, affEval e y = 0) {x : U N} (hxB : x ∈ B) (hxK : x ∈ K.extremePoints ℝ)
    (hfx : ∀ y ∈ B, (affEval f y = 0 ↔ y = x)) :
    ∃! z, z ∈ zeros K e ∧ z ∈ zeros K f := by
  refine ⟨x, ⟨⟨hxK, heB x hxB⟩, ⟨hxK, (hfx x hxB).2 rfl⟩⟩, fun z ⟨hze, hzf⟩ => ?_⟩
  rcases ext_subset_insert hP hze.1 with rfl | hzB
  · exact absurd hze.2 hea.ne'
  · exact (hfx z hzB).1 hzf.2

/-- With unique supporting hyperplanes on the base, condition (ii) holds. -/
theorem pyramid_oneCommonZero (hfull : affineSpan ℝ K = ⊤) {c : U N} (hc : c ∈ interior K)
    (hU : UniqueSupports B) : OneCommonZero K c := by
  have hcK : c ∈ K := interior_subset hc
  intro e he f hf hef
  have he1 : affEval e c = 1 := he.2.1
  have hf1 : affEval f c = 1 := hf.2.1
  rcases classify hB hP hcK he with ⟨hea, heB⟩ | ⟨hea, x, hxB, hxK, hxF, hex⟩ <;>
    rcases classify hB hP hcK hf with ⟨hfa, hfB⟩ | ⟨hfa, x', hx'B, hx'K, hx'F, hfx⟩
  · exfalso
    refine hef (agree hP hfull hf1 he1 (t := affEval e a / affEval f a) fun y hy => ?_)
    rcases hy with rfl | hy
    · field_simp
    · rw [heB y hy, hfB y hy]; ring
  · exact common_mixed hP hea heB hx'B hx'K hfx
  · obtain ⟨z, hz, hu⟩ := common_mixed hP hfa hfB hxB hxK hex
    exact ⟨z, hz.symm, fun w hw => hu w hw.symm⟩
  · by_cases hxx : x = x'
    · subst hxx
      exfalso
      obtain ⟨b, hb, hbx⟩ := exists_ne_of_one_le_finrank hB.2.2.1 hxB
      have hnz : ∀ g : ℝ × U N, (∀ y ∈ B, (affEval g y = 0 ↔ y = x)) → ∃ y ∈ B, affEval g y ≠ 0 :=
        fun g hg => ⟨b, hb, fun h => hbx ((hg b hb).1 h)⟩
      obtain ⟨t, -, ht⟩ := hU x hxF e f (fun y hy => he.1 y (base_subset hB hP hy))
        ((hex x hxB).2 rfl) (hnz e hex) (fun y hy => hf.1 y (base_subset hB hP hy))
        ((hfx x hxB).2 rfl) (hnz f hfx)
      refine hef (agree hP hfull he1 hf1 (t := t) fun y hy => ?_).symm
      rcases hy with rfl | hy
      · rw [hea, hfa]; ring
      · exact ht y hy
    · refine ⟨a, ⟨⟨apex_extreme hB hP, hea⟩, ⟨apex_extreme hB hP, hfa⟩⟩, fun z ⟨hze, hzf⟩ => ?_⟩
      rcases ext_subset_insert hP hze.1 with rfl | hzB
      · rfl
      · exact absurd (((hex z hzB).1 hze.2).symm.trans ((hfx z hzB).1 hzf.2)) hxx

/-- The apex is an isolated point of the extreme points. -/
theorem apex_isolated : ∃ δ > 0, ∀ q ∈ K.extremePoints ℝ, q ≠ a → δ ≤ dist q a := by
  have hopen : IsOpen Bᶜ := hB.1.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen a (apex_not_mem hP)
  refine ⟨δ, hδ, fun q hq hqa => ?_⟩
  have hqB : q ∈ B := (ext_subset_insert hP hq).resolve_left hqa
  by_contra hlt
  push Not at hlt
  exact hball (Metric.mem_ball.2 hlt) hqB

end Pyramid

end ProjectiveFaces.SupportIncidence
