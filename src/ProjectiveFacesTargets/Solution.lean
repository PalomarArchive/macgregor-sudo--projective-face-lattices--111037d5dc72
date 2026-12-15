module

public import ProjectiveFaces.Canonical
public import ProjectiveFaces.Global.Main
public import ProjectiveFaces.Global.Consequences
public import ProjectiveFaces.Supports.Main
public import ProjectiveFaces.Pencil.Point
public import ProjectiveFaces.Rigidity.Main
public import ProjectiveFaces.Corollary.Main

/-!
# Faces of convex sets, extreme points and supporting hyperplanes: proofs

Proofs of the statements of `ProjectiveFacesTargets.Challenge`. The definitions used in the
statements are those of `ProjectiveFaces.Canonical`, which carry the same names and the same text as
the definitions of the statement file. Each theorem below repeats the docstring and statement of the
statement file exactly; only the proof differs.
-/

@[expose] public section

namespace ProjectiveFacesTargets

open Topology
open scoped ContDiff

/-- **Theorem A.** Under the incidence hypothesis a compact convex body `K` is affinely isomorphic
to `S_{r+1}(D)` for some allowed `D`. For that same `D`, `dim K = r + d r (r + 1)/2` (written
without division as `2 dim K = 2r + d r (r + 1)`) and the relative boundary of the face
corresponding to each line is homeomorphic to the `d`-sphere. The theorem asserts existence
without prescribing the action on faces. -/
theorem projectiveFaces {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) {P : Type} (ℒ : Set (Set P)) (hP : IsProjectiveSpace ℒ) (r : ℕ)
    (hr : 2 ≤ r) (hdim : HasProjDim ℒ r) (h : Flat ℒ ≃o Face K) :
    ∃ d : ℕ, Allowed (r + 1) d ∧ AffIsoOn K (St (r + 1) d) ∧
      2 * adim K = 2 * r + d * r * (r + 1) ∧
      ∀ L : Flat ℒ, L.1 ∈ ℒ →
        Nonempty (intrinsicFrontier ℝ (h L).1 ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  ProjectiveFaces.Global.projectiveFaces K hne hK hcv ℒ hP r hr hdim h

/-- **Theorem B.** For any nonempty compact convex `K`, its face lattice is modular if and only if
`K` is a free join of a nonempty finite family of nonempty faces of the following kinds. Each is a
point, a compact convex body of dimension at least two whose relative boundary consists of extreme
points, or an affine copy of `Sₙ(D)` with `n ≥ 3` and `D` allowed at that order.

Here meet is intersection and join is the least containing face. Modularity requires
`F ∨ (G ∧ H) = (F ∨ G) ∧ H` whenever `F ⊆ H`. A free join requires that `K` be the convex hull of
the union and that the spans of the faces lifted by `x ↦ (1, x)` form a direct sum equal to the
span of lifted `K`. One factor is allowed. -/
theorem modularIffFreeJoin {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) :
    FaceModular K ↔ ∃ (m : ℕ) (F : Fin m → Set (U N)), 0 < m ∧
      (∀ i, IsFace K (F i) ∧ (F i).Nonempty ∧ FactorKind (F i)) ∧ FreeJoin K F :=
  ProjectiveFaces.Global.modularIffFreeJoin K hne hK hcv

/-- **Proposition 9.1.** Under the same incidence hypothesis as Theorem A, a nonempty closed convex
`K` is affinely isomorphic to `S_{r+1}(D) × ℝ^ℓ` for an allowed `D`. The exponent `ℓ` is the
dimension of the space of vectors `v` with `x + t v ∈ K` for every `x ∈ K` and every real `t`. It
may be zero. -/
theorem closedProjective {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsClosed K)
    (hcv : Convex ℝ K) {P : Type} (ℒ : Set (Set P)) (hP : IsProjectiveSpace ℒ) (r : ℕ)
    (hr : 2 ≤ r) (hdim : HasProjDim ℒ r) (h : Flat ℒ ≃o Face K) :
    ∃ d : ℕ, Allowed (r + 1) d ∧
      AffIsoOn K (St (r + 1) d ×ˢ
        (Set.univ : Set (U (Module.finrank ℝ (Submodule.span ℝ (lineality K)))))) :=
  ProjectiveFaces.Global.closedProjective K hne hK hcv ℒ hP r hr hdim h

/-- **Theorem 6.1.** For any relative interior point `c` take the full set `E` of affine
functions on the affine hull that are nonnegative on `K`, have value one at `c` and vanish on at
least two distinct members of `M`. Suppose `M` is compact, connected, `C²` and of positive
dimension `m`. Suppose `E` is a compact `C¹` submanifold of the affine function space with all
components of the same dimension `e`. Assume there is a neighbourhood of the diagonal in `M × M`
in which each pair of distinct points has some member of `E` vanishing at both. Then `K` is
affinely isomorphic to `S₃(D)` for some `D`, with `dim M = dim E = 2d`.

Conversely, for each `S₃(D)` and every relative interior `c`, `M` and `E` are smooth, compact and
connected of dimension `2d`, and for every distinct pair in `M` some member of `E` vanishes at both
points. The converse is stated for every affine copy `K` of `S₃(D)` whose affine hull is all of
`ℝ^N`. -/
theorem nearbySupports :
    (∀ (N : ℕ) (K : Set (U N)) (c : U N) (m e : ℕ),
      K.Nonempty → IsCompact K → Convex ℝ K → affineSpan ℝ K = ⊤ → c ∈ interior K →
      IsCompact (Set.extremePoints ℝ K) → IsConnected (Set.extremePoints ℝ K) →
      Embedded 2 (Set.extremePoints ℝ K) m → 0 < m →
      (∃ O : Set (U N × U N), IsOpen O ∧ (∀ p ∈ Set.extremePoints ℝ K, (p, p) ∈ O) ∧
        ∀ p ∈ Set.extremePoints ℝ K, ∀ q ∈ Set.extremePoints ℝ K, (p, q) ∈ O → p ≠ q →
          ∃ ε ∈ supportFamily K c, affEval ε p = 0 ∧ affEval ε q = 0) →
      IsCompact (supportFamily K c) → Embedded 1 (supportFamily K c) e →
      ∃ d : ℕ, Allowed 3 d ∧ AffIsoOn K (St 3 d) ∧ m = 2 * d ∧ e = 2 * d) ∧
    (∀ (d : ℕ), Allowed 3 d → ∀ (N : ℕ) (K : Set (U N)), affineSpan ℝ K = ⊤ →
      AffIsoOn K (St 3 d) → ∀ c ∈ interior K,
        IsCompact (Set.extremePoints ℝ K) ∧ IsConnected (Set.extremePoints ℝ K) ∧
        Embedded ∞ (Set.extremePoints ℝ K) (2 * d) ∧
        IsCompact (supportFamily K c) ∧ IsConnected (supportFamily K c) ∧
        Embedded ∞ (supportFamily K c) (2 * d) ∧
        ∀ p ∈ Set.extremePoints ℝ K, ∀ q ∈ Set.extremePoints ℝ K, p ≠ q →
          ∃ ε ∈ supportFamily K c, affEval ε p = 0 ∧ affEval ε q = 0) :=
  ProjectiveFaces.Supports.nearbySupports

/-- **Proposition 6.3.** Require `M` to be `C²` only near `p ∈ M`. Split the ambient space as
`T ⊕ H`, where `T` is the tangent space at `p` and `m = dim T ≥ 1`: in the coordinates of the
local graph, `T = ℝ^m` and `H = ℝ^b`, and near `p` the manifold is the graph `p + s + f(s)`, where
`f` takes values in `H` and `f(0) = f'(0) = 0`. Write `B = f''(0)`, `W` for the real span of all
`B(u, v)` (`firstNormal f`), and `L` for the image of `e ↦ e ∘ B` on the full real dual of `H`
(`pencilMat f`). These are the Hessians on `M` of affine functions critical at `p`. Subtracting
the value at `p` identifies those functions, modulo constants, with the full dual of `H`. There is
no support restriction.

Suppose all nonzero singular positive semidefinite forms in `L` have kernel dimension `k` (i), and
the union of their kernels is `T` (ii). Then `m = 2k`, `k` belongs to `{1, 2, 4, 8}`, and
`dim W = dim L = k + 2`. For `d = k` there are real linear isomorphisms `σ : T ≃ D²` and
`W ≃ Herm₂(D)` (the latter given by its inverse `χ`) taking `½ B(s, s)` to `J(s)`. Moreover
`N ≥ 3k + 2`, with equality if and only if `e ↦ e ∘ B` is injective (iii). In the equality case
`W = H` and in those coordinates `f(s) = J(s) + o(|s|²)` as `s` tends to zero. -/
theorem pencilAtPoint {N m b : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (p : U N)
    (hp : p ∈ Set.extremePoints ℝ K) (f : U m → U b)
    (hf : GraphAt 2 (Set.extremePoints ℝ K) p m b f) (hm : 1 ≤ m) (k : ℕ)
    (hi : CondI f k) (hii : CondII f) :
    (m = 2 * k ∧ (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) ∧
      Module.finrank ℝ (firstNormal f) = k + 2 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat f))) = k + 2) ∧
    (3 * k + 2 ≤ N ∧ (N = 3 * k + 2 ↔ CondIII f)) ∧
    ∃ (σ : U m →ₗ[ℝ] (Fin 2 → Coef)) (χ : Mat 2 →ₗ[ℝ] U b),
      Function.Injective σ ∧ Set.range σ = Col 2 k ∧ Set.InjOn χ (Herm 2 k) ∧
      χ '' Herm 2 k = firstNormal f ∧
      (∀ s, χ (Jmap (σ s)) = (1 / 2 : ℝ) • secondDeriv f s s) ∧
      (CondIII f → firstNormal f = ⊤ ∧
        (fun s => f s - χ (Jmap (σ s))) =o[𝓝 0] fun s => ‖s‖ ^ 2) :=
  ProjectiveFaces.Pencil.pencilAtPoint K hne hK hcv hfull p hp f hf hm k hi hii

/-- **Theorem 7.1.** Let `M` be compact, connected and `C²`. Fix `D` complex, quaternionic or
octonionic (`d = 2, 4, 8`). The second fundamental form `II` at `p` is the second derivative of a
local parametrization modulo `T`, with inputs identified with tangent vectors; in a local graph it
is `f''(0)`. Its values span the first normal space. Suppose at each `p` there exist real linear
coordinates identifying `T` with `D²` and the first normal space with `Herm₂(D)` so that
`II(s, s) = J(s)` (`SecondFormType`). No full normal span is assumed. Then `N = 3d + 2`, `M` is
projectively equivalent to the trace-one idempotents of `Herm₃(D)`, and `K` is affinely isomorphic
to `S₃(D)`.

An idempotent is a matrix `P` satisfying `P² = P`. Projective equivalence means that a real linear
isomorphism of the spans of the lifts `(1, x)` carries the lines through the lifted extreme points
onto those through the idempotents. Halving the normal coordinate map from Proposition 6.3 gives
the convention here. -/
theorem secondForm {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 8)
    (m : ℕ) (hMc : IsCompact (Set.extremePoints ℝ K))
    (hMconn : IsConnected (Set.extremePoints ℝ K)) (hM : Embedded 2 (Set.extremePoints ℝ K) m)
    (htype : ∀ p ∈ Set.extremePoints ℝ K, SecondFormType (Set.extremePoints ℝ K) p d) :
    N = 3 * d + 2 ∧ ProjEquiv (Set.extremePoints ℝ K) (Idem 3 d) ∧ AffIsoOn K (St 3 d) :=
  ProjectiveFaces.Rigidity.secondForm K hne hK hcv hfull d hd m hMc hMconn hM htype

/-- **Corollary 7.2.** Let `M` be compact, connected and `C²` of dimension `m` greater than two.
Suppose the two kernel conditions (i) and (ii) of Proposition 6.3 hold at each point, in some
local graph and with `k` allowed to vary. Then the map `e ↦ e ∘ B` from the full dual of `H` to
`L` is injective at each point, in every local graph, and there is a single `D` as in Theorem 7.1
with `d = m/2` for which all three conclusions of that theorem hold. -/
theorem pencilEverywhere {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (m : ℕ) (hm : 2 < m)
    (hMc : IsCompact (Set.extremePoints ℝ K)) (hMconn : IsConnected (Set.extremePoints ℝ K))
    (hM : Embedded 2 (Set.extremePoints ℝ K) m)
    (hpencil : ∀ p ∈ Set.extremePoints ℝ K, ∃ (b : ℕ) (f : U m → U b),
      GraphAt 2 (Set.extremePoints ℝ K) p m b f ∧ ∃ k : ℕ, CondI f k ∧ CondII f) :
    (∀ p ∈ Set.extremePoints ℝ K, ∀ (m' b : ℕ) (f : U m' → U b),
      GraphAt 2 (Set.extremePoints ℝ K) p m' b f → CondIII f) ∧
    ∃ d : ℕ, (d = 2 ∨ d = 4 ∨ d = 8) ∧ m = 2 * d ∧ N = 3 * d + 2 ∧
      ProjEquiv (Set.extremePoints ℝ K) (Idem 3 d) ∧ AffIsoOn K (St 3 d) :=
  ProjectiveFaces.Corollary.pencilEverywhere K hne hK hcv hfull m hm hMc hMconn hM hpencil

end ProjectiveFacesTargets
