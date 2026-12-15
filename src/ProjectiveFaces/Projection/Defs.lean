module

public import ProjectiveFaces.Spans
public import ProjectiveFaces.Faces.Exposed
public import ProjectiveFaces.Homogeneous.FaceIso

/-!
# Projection from a point: definitions

Setting of Section 3 of the paper. `K` is a compact convex set in a finite-dimensional real normed
space `V`, placed at height one in `ℝ × V` by `x ↦ (1, x)` (`liftPt`). Its lifted cone is
`C = liftCone K`, and for a set `S` the lifted span is `E_S = span (liftPt '' S)`. The paper's
ambient space is `E_K`; `ℝ × V` may be larger when `K` does not span `V`.

* `IsExposingFamily K h`: one exposing functional `h G` for every line face `G` (Lemma 2.1),
  nonnegative on `C` with `C ∩ ker (h G) = C_G`.
* `centreSpace K h p = E_K ∩ ⋂_{G ∋ p} ker (h G)`, the space `W_p` of the paper.
* `IsTangentSpan L p T`: `T` is the linear span in `ℝ × V` of the unique supporting hyperplane of
  `L` at `p` in the affine hull of `L`. It is phrased by the property that characterizes it: `T`
  is a hyperplane of `E_L` through `(1, p)`, killed by every linear functional that is nonnegative
  on the lift of `L` and vanishes at `(1, p)`.
* `IsTangentCentre K p`: `p` has tangent spans on two distinct line faces through it. A regular
  centre (smooth on two distinct line faces) is such a point (`isTangentCentre_of_regular`).
-/

@[expose] public section

namespace ProjectiveFaces.Projection

open Set Module
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.Homogeneous (liftPt liftCone)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The lifted span `E_S`: the linear span of `{(1, x) : x ∈ S}` in `ℝ × V`. -/
abbrev spanLift (S : Set V) : Submodule ℝ (ℝ × V) := Submodule.span ℝ (liftPt '' S)

/-- A choice of exposing functional for every line face (Lemma 2.1): `h G` is nonnegative on the
lifted cone of `K` and vanishes on it exactly along the lifted cone of `G`. -/
def IsExposingFamily (K : Set V) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ)) : Prop :=
  ∀ G, IsLineFace K G → (∀ z ∈ liftCone K, 0 ≤ h G z) ∧
    ∀ z : ℝ × V, (z ∈ liftCone K ∧ h G z = 0 ↔ z ∈ liftCone G)

/-- The space `W_p = ⋂_{G ∋ p} ker h_G` of the paper, inside the lifted span `E_K` of `K`. -/
def centreSpace (K : Set V) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ)) (p : V) : Submodule ℝ (ℝ × V) :=
  spanLift K ⊓ ⨅ (G : Set V) (_ : IsLineFace K G ∧ p ∈ G), LinearMap.ker (h G)

/-- `T` is the tangent span `T_p(L)`: the linear span in `ℝ × V` of the unique supporting
hyperplane of `L` at `p` in the affine hull of `L`. Concretely, `T` is a hyperplane of the lifted
span `E_L` containing `(1, p)`, and every linear functional that is nonnegative on the lift of `L`
and vanishes at `(1, p)` vanishes on `T`. (For `p` in the relative boundary of `L` such a `T`
exists exactly when the supporting hyperplane at `p` is unique, and is then its lifted span.) -/
def IsTangentSpan (L : Set V) (p : V) (T : Submodule ℝ (ℝ × V)) : Prop :=
  liftPt p ∈ T ∧ T ≤ spanLift L ∧ finrank ℝ T + 1 = finrank ℝ (spanLift L) ∧
    ∀ f : ℝ × V →ₗ[ℝ] ℝ, (∀ x ∈ L, 0 ≤ f (liftPt x)) → f (liftPt p) = 0 → ∀ t ∈ T, f t = 0

/-- A point with tangent spans `T`, `T'` on two distinct line faces through it; this is what the
projection theorem uses of a regular centre (see `isTangentCentre_of_regular`). -/
def IsTangentCentre (K : Set V) (p : V) : Prop :=
  ∃ L L' : Set V, ∃ T T' : Submodule ℝ (ℝ × V), IsLineFace K L ∧ IsLineFace K L' ∧ L ≠ L' ∧
    p ∈ L ∧ p ∈ L' ∧ IsTangentSpan L p T ∧ IsTangentSpan L' p T'

/-- Exposing families exist (Lemma 2.1 applied to every line face). -/
theorem exists_exposingFamily {K : Set V} (hcv : Convex ℝ K) :
    ∃ h : Set V → (ℝ × V →ₗ[ℝ] ℝ), IsExposingFamily K h := by
  classical
  have key : ∀ G : Set V, ∃ g : ℝ × V →ₗ[ℝ] ℝ, IsLineFace K G →
      (∀ z ∈ liftCone K, 0 ≤ g z) ∧ ∀ z : ℝ × V, (z ∈ liftCone K ∧ g z = 0 ↔ z ∈ liftCone G) := by
    intro G
    by_cases hG : IsLineFace K G
    · obtain ⟨g, -, h1, h2⟩ := ProjectiveFaces.Faces.exposeCoatom hcv hG.1.1 hG.1.2 hG.2.1
        hG.2.2.1 (fun H hHc hH hGH => hG.2.2.2 H ⟨hHc, hH⟩ hGH)
      exact ⟨g, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hG⟩
  choose h hh using key
  exact ⟨h, fun G hG => hh G hG⟩

end ProjectiveFaces.Projection
