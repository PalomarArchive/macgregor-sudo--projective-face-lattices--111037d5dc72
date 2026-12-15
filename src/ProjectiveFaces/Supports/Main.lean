module

public import ProjectiveFaces.Forward
public import ProjectiveFaces.Reverse

/-!
# Supporting hyperplanes through nearby extreme points (Theorem 6.1)

Both directions of Theorem 6.1. The forward direction is `Forward.supportRecognition`; the converse
for the models `S₃(D)` is `Reverse.modelSupports`. The statement below is that of
`ProjectiveFacesTargets.nearbySupports`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Supports

open ProjectiveFacesTargets
open _root_.Topology
open scoped ContDiff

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
  ⟨Forward.supportRecognition, Reverse.modelSupports⟩

end ProjectiveFaces.Supports
