module

public import ProjectiveFaces.Incidence.Plane
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth points of a convex set and regular centres

Let `L` be a convex set in a real normed space. A *supporting functional* of `L` at `p` is a
linear functional `f` with `f p ≤ f y` for every `y ∈ L` and with `f` nonconstant on `L`.
The level set `f y = f p` in the affine hull of `L` is a supporting hyperplane there.
Conversely, every supporting hyperplane at `p` in the affine hull arises in
this way, and two functionals give the same hyperplane exactly when their differences from the
value at `p` agree on `L` up to a positive factor.

The point `p` is *smooth on* `L` (`SmoothAt L p`) if `p ∈ L` and `L` has exactly one supporting
hyperplane at `p` in its affine hull: some supporting functional exists, and any two of them agree
on `L`, after subtracting their values at `p`, up to a positive factor.

For a set `K` whose faces form a projective plane, an extreme point `p` is a *regular centre*
(`IsRegularCentre K p`) if it is smooth on two distinct line faces of `K` (both then contain `p`).

The main statements (proved in the other files of this folder):

* `contactDense`: on every line face `L`, the smooth points are dense in the set of extreme points
  of `K` on `L` (contact points of largest inscribed balls);
* `regularDense`: regular centres are dense in the set of extreme points;
* `regularDense_off`: the same holds for regular centres lying off any finite family of line
  faces.

The density of regular centres is used, with a Baire category argument, by Labardini-Fragoso,
Neumann-Coto and Takane (D. Labardini-Fragoso, M. Neumann-Coto, M. Takane, *Cones and convex bodies
with modular face lattices*, Proc. Amer. Math. Soc. 140 (2012), 4337–4350). Smooth points of
convex bodies: R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Section 2.2.
-/

@[expose] public section

namespace ProjectiveFaces.Regular

open Set
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `f` is a supporting functional of `L` at `p`: `f` attains its minimum over `L` at `p` and is
not constant on `L`. -/
def IsSupportAt (L : Set V) (p : V) (f : V →ₗ[ℝ] ℝ) : Prop :=
  (∀ y ∈ L, f p ≤ f y) ∧ ∃ y ∈ L, f p < f y

/-- `p` is a smooth point of `L`: `p ∈ L`, and `L` has a unique supporting hyperplane at `p` in its
affine hull, i.e. a supporting functional exists and any two agree on `L`, after subtracting their
values at `p`, up to a positive factor. -/
def SmoothAt (L : Set V) (p : V) : Prop :=
  p ∈ L ∧ (∃ f, IsSupportAt L p f) ∧
    ∀ f g, IsSupportAt L p f → IsSupportAt L p g →
      ∃ c : ℝ, 0 < c ∧ ∀ y ∈ L, g y - g p = c * (f y - f p)

/-- A regular centre of `K`: an extreme point of `K` that is smooth on two distinct line faces of
`K`. -/
def IsRegularCentre (K : Set V) (p : V) : Prop :=
  p ∈ K.extremePoints ℝ ∧ ∃ L L', IsLineFace K L ∧ IsLineFace K L' ∧ L ≠ L' ∧
    SmoothAt L p ∧ SmoothAt L' p

end ProjectiveFaces.Regular
