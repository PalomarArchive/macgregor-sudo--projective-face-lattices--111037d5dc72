module

public import ProjectiveFaces.SupportIncidence.PyramidCase
public import ProjectiveFaces.SupportIncidence.Model
public import ProjectiveFaces.Plane

/-!
# Pairwise intersections of zero sets

The paper's proposition on pairwise intersections of zero sets (in the section of Theorem B). Let
`K ⊆ ℝ^N`, `N > 0`, be compact and convex with full affine hull, `M = ext K`, `c` an interior
point, and `E = supportFamily K c` the normalized supporting functionals with two or more distinct
zeros in `M`. Suppose

(i) any two distinct points of `M` are zeros of one member of `E` (`SharedZeros K c`), and
(ii) two distinct members of `E` have exactly one common zero in `M` (`OneCommonZero K c`).

Then `K` is affinely isomorphic to `S₃(D)`, `D = ℝ, ℂ, ℍ, 𝕆`, or a pyramid over a strictly convex
body `B` of positive dimension with a unique supporting hyperplane in `aff B` at each relative
boundary point; conversely all these bodies satisfy (i) and (ii) for every interior `c`
(`commonZeroIff`). When `M` has no isolated points, (i) and (ii) hold exactly for the models
(`commonZeroIff_noIsolated`), whose extreme points indeed have no isolated points
(`model_noIsolated`).

Ingredients: the pyramid proposition (`Pyramid.midpointMeetIff`), Theorem 4.7 (`Plane.planeState`),
the description of the supports of the models (`Reverse`, `ModelFaces.join`).
-/

@[expose] public section

namespace ProjectiveFaces.SupportIncidence

open Set Module ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.Pyramid

variable {N : ℕ}

/-- **Proposition (pairwise intersections of zero sets).** For a compact convex `K ⊆ ℝ^N`, `N > 0`,
with full affine hull and an interior point `c`: conditions (i) and (ii) on the normalized supporting
functionals hold exactly when `K` is affinely isomorphic to `S₃(D)` for `D = ℝ, ℂ, ℍ, 𝕆`
(`d = dim D`), or `K` is a pyramid `conv(B ∪ {a})`, `a ∉ aff B`, over a compact convex body `B` of
positive dimension whose relative boundary consists of extreme points and which has a unique
supporting hyperplane in `aff B` at each of them. -/
theorem commonZeroIff {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤) (hN : 0 < N) {c : U N} (hc : c ∈ interior K) :
    (SharedZeros K c ∧ OneCommonZero K c) ↔
      (∃ d, Allowed 3 d ∧ AffIsoOn K (St 3 d)) ∨
        ∃ B a, IsStrictBody B ∧ IsPyramid K B a ∧ UniqueSupports B := by
  have hcK : c ∈ K := interior_subset hc
  constructor
  · rintro ⟨hi, hii⟩
    have hdim := one_le_finrank_of_full hfull hN
    have ha := midpoints_of_shared hcv hcK hi
    have hb := maxFaces_meet hKc hcv hfull hN hc hi hii
    rcases (midpointMeetIff hKc hcv hdim).1 ⟨ha, hb⟩ with hPl | ⟨B, a, hB, hP⟩
    · obtain ⟨d, hd, hiso, -⟩ := Plane.planeState hKc hcv hPl
      exact Or.inl ⟨d, hd, hiso⟩
    · exact Or.inr ⟨B, a, hB, hP, uniqueSupports_of_oneCommonZero hB hP hfull hc hii⟩
  · rintro (⟨d, hd, hiso⟩ | ⟨B, a, hB, hP, hU⟩)
    · exact ⟨model_shared hd hfull hiso hc, model_oneCommonZero hd hfull hiso hc⟩
    · exact ⟨pyramid_shared hB hP hfull hc, pyramid_oneCommonZero hB hP hfull hc hU⟩

/-- **The proposition, last sentence.** When the extreme points have no isolated points,
conditions (i) and (ii) hold exactly for the affine copies of `S₃(D)`. -/
theorem commonZeroIff_noIsolated {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤) (hN : 0 < N) {c : U N} (hc : c ∈ interior K)
    (hM : NoIsolatedPoints (K.extremePoints ℝ)) :
    (SharedZeros K c ∧ OneCommonZero K c) ↔ ∃ d, Allowed 3 d ∧ AffIsoOn K (St 3 d) := by
  rw [commonZeroIff hKc hcv hfull hN hc]
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro ⟨B, a, hB, hP, -⟩
  obtain ⟨δ, hδ, hsep⟩ := apex_isolated hB hP
  obtain ⟨q, hq, hqa, hdist⟩ := hM a (apex_extreme hB hP) δ hδ
  exact absurd (hsep q hq hqa) (not_le.2 hdist)

end ProjectiveFaces.SupportIncidence
