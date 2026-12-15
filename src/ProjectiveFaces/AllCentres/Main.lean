module

public import ProjectiveFaces.AllCentres.Transfer
public import ProjectiveFaces.Projection.Main
public import ProjectiveFaces.Regular.Main

/-!
# Every point is smooth on every line face (Proposition 3.5)

Let `K` be a compact convex set in a finite-dimensional real normed space whose faces form a
projective plane. Proposition 3.5 of the paper: every extreme point `y` of `K` is smooth on every
line face `B` through it (`smoothOnAllLines`).

Proof (as in the paper). Take a smooth point `x` of `B` (smooth points are dense on the relative
boundary, `ProjectiveFaces.Regular.contactDense`), and suppose `y ≠ x`. Choose regular centres `p`
off `B` and `q` off `B ∪ px ∪ py` (`ProjectiveFaces.Regular.regularDense_off`). Then `z = px ∩ qy`
is off `B` and distinct from both centres. Join `z` to a third extreme point `w` of `B` to get a
line face `B'` through `z` missing `p` and `q`. The perspectivity from `p` onto `B'` followed by
the perspectivity from `q` back onto `B` sends `x` to `z` to `y`; by Proposition 3.2
(`ProjectiveFaces.Projection.perspectivityLinear`) the composite lifts to a linear map carrying the
cone `C_B` onto itself, which matches supporting hyperplanes at the two rays
(`smoothAt_of_coneMap`).

Consequently every extreme point is a regular centre (`isRegularCentre_of_extreme`), and every
statement of Proposition 3.2 and Remark 3.3 holds at every extreme point: `allCentreProjection`
and the companions below, with the extreme point in place of the regular-centre hypothesis.
-/

@[expose] public section

namespace ProjectiveFaces.AllCentres

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.PlaneTopology (persp)
open ProjectiveFaces.Regular (IsRegularCentre SmoothAt IsSupportAt)
open ProjectiveFaces.Projection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- Some point of a line face is smooth on it. -/
theorem exists_smoothAt (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) {L : Set V}
    (hL : IsLineFace K L) : ∃ x, SmoothAt L x := by
  obtain ⟨a, ha, -⟩ := hP.lineAxioms.exists_two_of_isLineFace hK hcv hL
  have := (ProjectiveFaces.Regular.contactDense hK hcv hP hL).1 ha
  exact closure_nonempty_iff.1 ⟨a, this⟩

/-- A regular centre off finitely many given line faces exists. -/
theorem exists_regular_off (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) {n : ℕ}
    (Ls : Fin n → Set V) (hLs : ∀ i, IsLineFace K (Ls i)) :
    ∃ p, IsRegularCentre K p ∧ ∀ i, p ∉ Ls i := by
  obtain ⟨a, ha, -⟩ := hP.lineAxioms.two_points
  have := ProjectiveFaces.Regular.regularDense_off hK hcv hP Ls hLs ha
  exact closure_nonempty_iff.1 ⟨a, this⟩

/-- A point on a line face which is a meet: if two distinct line faces both contain `z`, then `z`
is their `meet`. -/
theorem meet_eq_of_mem (hP : PlaneFaces K) {L L' : Set V} (hL : IsLineFace K L)
    (hL' : IsLineFace K L') (hne : L ≠ L') {z : V} (hz : z ∈ L) (hz' : z ∈ L') :
    meet L L' = z := by
  have h := (meet_spec hP.lineAxioms hL hL' hne).1
  have : z ∈ L ∩ L' := ⟨hz, hz'⟩
  rw [h] at this
  exact this.symm

/-- **Proposition 3.5.** In a compact convex set whose faces form a projective plane, every point
(extreme point) is smooth on every line face through it: the line face has a unique supporting
hyperplane at that point in its affine hull. -/
theorem smoothOnAllLines (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) {B : Set V}
    (hB : IsLineFace K B) {y : V} (hy : y ∈ B ∩ K.extremePoints ℝ) : SmoothAt B y := by
  have hA := hP.lineAxioms
  obtain ⟨x, hxs⟩ := exists_smoothAt hK hcv hP hB
  by_cases hxy : x = y
  · exact hxy ▸ hxs
  have hx : x ∈ B ∩ K.extremePoints ℝ := ProjectiveFaces.Regular.smoothAt_subset hK hcv hP hB hxs
  -- the first centre `p`, off `B`
  obtain ⟨p, hpreg, hpoff⟩ := exists_regular_off hK hcv hP ![B] (fun i => by fin_cases i; exact hB)
  have hpB : p ∉ B := hpoff 0
  have hpext : p ∈ K.extremePoints ℝ := hpreg.1
  have hpx : p ≠ x := fun h => hpB (h ▸ hx.1)
  have hpy : p ≠ y := fun h => hpB (h ▸ hy.1)
  obtain ⟨hPX, hpPX, hxPX⟩ := join_spec hK hA hpext hx.2 hpx
  obtain ⟨hPY, hpPY, hyPY⟩ := join_spec hK hA hpext hy.2 hpy
  set PX : Set V := (join K p x : Set V) with hPXdef
  set PY : Set V := (join K p y : Set V) with hPYdef
  -- the second centre `q`, off `B ∪ px ∪ py`
  obtain ⟨q, hqreg, hqoff⟩ := exists_regular_off hK hcv hP ![B, PX, PY]
    (fun i => by fin_cases i <;> assumption)
  have hqB : q ∉ B := hqoff 0
  have hqPX : q ∉ PX := hqoff 1
  have hqPY : q ∉ PY := hqoff 2
  have hqext : q ∈ K.extremePoints ℝ := hqreg.1
  have hqy : q ≠ y := fun h => hqB (h ▸ hy.1)
  obtain ⟨hQY, hqQY, hyQY⟩ := join_spec hK hA hqext hy.2 hqy
  set QY : Set V := (join K q y : Set V) with hQYdef
  have hPXQY : PX ≠ QY := fun h => hqPX (h ▸ hqQY)
  obtain ⟨hzint, hzext⟩ := meet_spec hA hPX hQY hPXQY
  set z := meet PX QY with hzdef
  have hzPX : z ∈ PX := (hzint.symm ▸ mem_singleton z : z ∈ PX ∩ QY).1
  have hzQY : z ∈ QY := (hzint.symm ▸ mem_singleton z : z ∈ PX ∩ QY).2
  have hPXB : PX ≠ B := fun h => hpB (h ▸ hpPX)
  have hQYB : QY ≠ B := fun h => hqB (h ▸ hqQY)
  -- `z` is off `B` and distinct from both centres
  have hzB : z ∉ B := by
    intro hzB
    have e1 : z = x := by
      by_contra hne
      exact hPXB (hA.eq_of_mem hPX hB hne hzPX hzB hxPX hx.1)
    have e2 : z = y := by
      by_contra hne
      exact hQYB (hA.eq_of_mem hQY hB hne hzQY hzB hyQY hy.1)
    exact hxy (e1.symm.trans e2)
  have hzp : z ≠ p := by
    intro h
    have hpQY : p ∈ QY := h ▸ hzQY
    have : QY = PY := hA.eq_of_mem hQY hPY hpy hpQY hpPY hyQY hyPY
    exact hqPY (this ▸ hqQY)
  have hzq : z ≠ q := fun h => hqPX (h ▸ hzPX)
  -- a third extreme point `w` of `B`
  obtain ⟨w, hwB, hwext, hwx, hwy⟩ : ∃ w, w ∈ B ∧ w ∈ K.extremePoints ℝ ∧ w ≠ x ∧ w ≠ y := by
    obtain ⟨a, b, c, ha, hb, hc, haB, hbB, hcB, hab, hac, hbc⟩ := hP.2.2.2.1 B hB
    by_cases h1 : a ≠ x ∧ a ≠ y
    · exact ⟨a, haB, ha, h1.1, h1.2⟩
    by_cases h2 : b ≠ x ∧ b ≠ y
    · exact ⟨b, hbB, hb, h2.1, h2.2⟩
    refine ⟨c, hcB, hc, ?_, ?_⟩
    · rintro rfl
      rcases not_and_or.1 h1 with h1 | h1 <;> rcases not_and_or.1 h2 with h2 | h2 <;>
        push Not at h1 h2 <;> subst_vars <;> simp_all
    · rintro rfl
      rcases not_and_or.1 h1 with h1 | h1 <;> rcases not_and_or.1 h2 with h2 | h2 <;>
        push Not at h1 h2 <;> subst_vars <;> simp_all
  have hzw : z ≠ w := fun h => hzB (h ▸ hwB)
  obtain ⟨hB', hzB', hwB'⟩ := join_spec hK hA hzext hwext hzw
  set B' : Set V := (join K z w : Set V) with hB'def
  have hB'B : B' ≠ B := fun h => hzB (h ▸ hzB')
  have hpB' : p ∉ B' := by
    intro hpB'
    have : B' = PX := hA.eq_of_mem hB' hPX hzp.symm hpB' hpPX hzB' hzPX
    have hwB'2 : w ∈ B' := hwB'
    rw [this] at hwB'2
    exact hwx (by
      by_contra hne
      exact hPXB (hA.eq_of_mem hPX hB hne hwB'2 hwB hxPX hx.1))
  have hqB' : q ∉ B' := by
    intro hqB'
    have : B' = QY := hA.eq_of_mem hB' hQY hzq.symm hqB' hqQY hzB' hzQY
    have hwB'2 : w ∈ B' := hwB'
    rw [this] at hwB'2
    exact hwy (by
      by_contra hne
      exact hQYB (hA.eq_of_mem hQY hB hne hwB'2 hwB hyQY hy.1))
  -- the two perspectivities
  obtain ⟨h, hh⟩ := exists_exposingFamily (K := K) hcv
  obtain ⟨-, hAim, hAray, -⟩ := perspectivityLinear hK hcv hP hh hpreg hB hB' hpB hpB'
  obtain ⟨-, hA'im, hA'ray, -⟩ := perspectivityLinear hK hcv hP hh hqreg hB' hB hqB' hqB
  set A := projection K h p B'
  set A' := projection K h q B
  have hpersp1 : persp K p B' x = z := by
    show meet PX B' = z
    exact meet_eq_of_mem hP hPX hB' (fun e => hpB' (e ▸ hpPX)) hzPX hzB'
  have hQZ : (join K q z : Set V) = QY :=
    (eq_join hK hA hqext hzext hzq.symm hQY hqQY hzQY).symm
  have hpersp2 : persp K q B z = y := by
    show meet (join K q z : Set V) B = y
    rw [hQZ]
    exact meet_eq_of_mem hP hQY hB hQYB hyQY hy.1
  obtain ⟨t, -, ht⟩ := hAray x hx
  obtain ⟨t', -, ht'⟩ := hA'ray z ⟨hzB', hzext⟩
  rw [hpersp1] at ht
  rw [hpersp2] at ht'
  refine smoothAt_of_coneMap (lf_convex hB) hxs hy.1
    (ProjectiveFaces.Regular.exists_support_of_mem hK hcv hP hB hy) (A' ∘ₗ A) ?_ ?_ ?_
  · intro z hz
    have h1 : A z ∈ liftCone B' := by
      rw [← SetLike.mem_coe, ← hAim]; exact mem_image_of_mem _ hz
    show A' (A z) ∈ liftCone B
    rw [← SetLike.mem_coe, ← hA'im]; exact mem_image_of_mem _ h1
  · intro w hw
    rw [← SetLike.mem_coe, ← hA'im] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [← hAim] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact ⟨v, hv, rfl⟩
  · exact ⟨t * t', by simp [ht, ht', smul_smul]⟩

/-- Every extreme point lies on two distinct line faces. -/
theorem exists_two_lines (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) {p : V}
    (hp : p ∈ K.extremePoints ℝ) :
    ∃ L L', IsLineFace K L ∧ IsLineFace K L' ∧ L ≠ L' ∧ p ∈ L ∧ p ∈ L' := by
  have hA := hP.lineAxioms
  obtain ⟨L, hL, hpL⟩ := hA.exists_line_of_mem hp
  obtain ⟨L', hL', hpL', hne⟩ := hA.exists_other_line hK hcv hL hpL hp
  exact ⟨L, L', hL, hL', hne.symm, hpL, hpL'⟩

/-- **Every extreme point is a regular centre** (Proposition 3.5 with Lemma 3.4 removed): it is
smooth on two distinct line faces through it. -/
theorem isRegularCentre_of_extreme (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {p : V} (hp : p ∈ K.extremePoints ℝ) : IsRegularCentre K p := by
  obtain ⟨L, L', hL, hL', hne, hpL, hpL'⟩ := exists_two_lines hK hcv hP hp
  exact ⟨hp, L, L', hL, hL', hne, smoothOnAllLines hK hcv hP hL ⟨hpL, hp⟩,
    smoothOnAllLines hK hcv hP hL' ⟨hpL', hp⟩⟩

/-- The tangent span `T_p(L)` exists at every extreme point `p` of every line face `L` through it
(`ProjectiveFaces.Projection.IsTangentSpan`), and is the kernel in `E_L` of any lifted supporting
functional at `p`. -/
theorem tangentSpan_of_extreme (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {L : Set V} (hL : IsLineFace K L) {p : V} (hp : p ∈ L ∩ K.extremePoints ℝ)
    {f : V →ₗ[ℝ] ℝ} (hf : IsSupportAt L p f) : IsTangentSpan L p (tangentSpan L p f) :=
  isTangentSpan_tangentSpan (smoothOnAllLines hK hcv hP hL hp) hf

/-- **Proposition 3.2 at every centre.** For every extreme point `p` (no regularity assumption,
by Proposition 3.5): `W_p` is the sum `T_p(L) + T_p(L')` of the tangent spans of any two distinct
line faces through `p`, and has dimension `2d + 1` where `dim K = 3d + 2`. For every line face `B`
missing `p`, `E_B` and `W_p` are complementary in `E_K`, and every element of `C` is congruent
modulo `W_p` to an element of `C_B`. -/
theorem allCentreProjection (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {p : V}
    (hp : p ∈ K.extremePoints ℝ) :
    (∀ (L L' : Set V) (f f' : V →ₗ[ℝ] ℝ), IsLineFace K L → IsLineFace K L' → L ≠ L' →
      p ∈ L → p ∈ L' → IsSupportAt L p f → IsSupportAt L' p f' →
      centreSpace K h p = tangentSpan L p f ⊔ tangentSpan L' p f') ∧
    (∃ d : ℕ, 1 ≤ d ∧ finrank ℝ (vectorSpan ℝ K) = 3 * d + 2 ∧
      finrank ℝ (centreSpace K h p) = 2 * d + 1) ∧
    ∀ B, IsLineFace K B → p ∉ B →
      spanLift B ⊓ centreSpace K h p = ⊥ ∧ spanLift B ⊔ centreSpace K h p = spanLift K ∧
      ∀ z ∈ liftCone K, ∃ b ∈ liftCone B, z - b ∈ centreSpace K h p := by
  have hreg := isRegularCentre_of_extreme hK hcv hP hp
  obtain ⟨h1, h2, h3⟩ := projectFromRegular hK hcv hP hh hreg
  refine ⟨fun L L' f f' hL hL' hne hpL hpL' hf hf' => ?_, h2, h3⟩
  exact centreSpace_eq_tangentSpans hK hcv hP hh hL hL' hne
    (smoothOnAllLines hK hcv hP hL ⟨hpL, hp⟩) (smoothOnAllLines hK hcv hP hL' ⟨hpL', hp⟩) hf hf'

/-- **The projection from any extreme point** (Proposition 3.2 and Remark 3.3 at every centre).
For an extreme point `p` and a line face `B` missing it, `P = projection K h p B` maps `E_K` onto
`E_B` with `z - P z ∈ W_p`, fixes `E_B` pointwise, kills `W_p` and `(1, p)`, maps `C` onto `C_B`,
and is the unique linear map on `E_K` taking `C` into itself, killing `(1, p)` and fixing `E_B`
pointwise. An element of `C` projects into the ray of an extreme point `x ∈ B` exactly when it
lies in the cone over the line face `px`. -/
theorem allCentreProjection_spec (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {p : V}
    (hp : p ∈ K.extremePoints ℝ) {B : Set V} (hB : IsLineFace K B) (hpB : p ∉ B) :
    (∀ z ∈ spanLift K, projection K h p B z ∈ spanLift B ∧
      z - projection K h p B z ∈ centreSpace K h p) ∧
    (∀ b ∈ spanLift B, projection K h p B b = b) ∧
    (∀ w ∈ centreSpace K h p, projection K h p B w = 0) ∧
    projection K h p B (liftPt p) = 0 ∧
    projection K h p B '' (liftCone K : Set (ℝ × V)) = liftCone B ∧
    (∀ A : ℝ × V →ₗ[ℝ] ℝ × V, (∀ z ∈ liftCone K, A z ∈ liftCone K) → A (liftPt p) = 0 →
      (∀ b ∈ spanLift B, A b = b) → ∀ z ∈ spanLift K, A z = projection K h p B z) ∧
    (∀ x ∈ B ∩ K.extremePoints ℝ, ∀ z ∈ liftCone K,
      (∃ t : ℝ, 0 ≤ t ∧ projection K h p B z = t • liftPt x) ↔
        z ∈ liftCone (join K p x : Set V)) := by
  have hreg := isRegularCentre_of_extreme hK hcv hP hp
  obtain ⟨s1, s2, s3, s4, s5⟩ := projection_spec hK hcv hP hh hreg hB hpB
  exact ⟨s1, s2, s3, s4, s5, (uniquePositiveProjection hK hcv hP hh hreg hB hpB).2.2.2,
    fun x hx z hz => liftsRay hK hcv hP hh hreg hB hpB hx hz⟩

/-- **Perspectivities from any extreme point** (Proposition 3.2 at every centre). For an extreme
point `p` and line faces `B`, `B'` missing it, `A = projection K h p B'` is injective on `E_B`,
maps `C_B` onto `C_{B'}`, sends the ray of each extreme point `x ∈ B` to the ray of its
perspectivity image from `p` on `B'` (with a positive factor), and induces `b ↦ A b / η(A b)` of
`B` into `B'`. -/
theorem allCentrePerspectivity (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {p : V}
    (hp : p ∈ K.extremePoints ℝ) {B B' : Set V} (hB : IsLineFace K B) (hB' : IsLineFace K B')
    (hpB : p ∉ B) (hpB' : p ∉ B') :
    Set.InjOn (projection K h p B') (spanLift B) ∧
    projection K h p B' '' (liftCone B : Set (ℝ × V)) = liftCone B' ∧
    (∀ x ∈ B ∩ K.extremePoints ℝ, ∃ t : ℝ, 0 < t ∧
      projection K h p B' (liftPt x) = t • liftPt (persp K p B' x)) ∧
    ∀ b ∈ B, 0 < (projection K h p B' (liftPt b)).1 ∧
      (projection K h p B' (liftPt b)).1⁻¹ • (projection K h p B' (liftPt b)).2 ∈ B' :=
  perspectivityLinear hK hcv hP hh (isRegularCentre_of_extreme hK hcv hP hp) hB hB' hpB hpB'

/-- `W_p` does not depend on the choice of exposing functionals, at every extreme point. -/
theorem centreSpace_indep_of_extreme (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h h' : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) (hh' : IsExposingFamily K h')
    {p : V} (hp : p ∈ K.extremePoints ℝ) : centreSpace K h p = centreSpace K h' p :=
  centreSpace_indep hK hcv hP hh hh' (isRegularCentre_of_extreme hK hcv hP hp)

/-- The tangent span of every line face `L` through an extreme point `p` lies in `W_p`
(each `h_G`, `G ∋ p`, kills it). -/
theorem tangentSpan_le_centreSpace (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {L : Set V} (hL : IsLineFace K L)
    {p : V} (hp : p ∈ L ∩ K.extremePoints ℝ) {f : V →ₗ[ℝ] ℝ} (hf : IsSupportAt L p f) :
    tangentSpan L p f ≤ centreSpace K h p :=
  tangent_le_centreSpace hh hL (tangentSpan_of_extreme hK hcv hP hL hp hf)

end ProjectiveFaces.AllCentres
