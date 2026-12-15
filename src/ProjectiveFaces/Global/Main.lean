module

public import ProjectiveFaces.Comparison.Main

/-!
# Theorem A

The statement is that of `ProjectiveFacesTargets.projectiveFaces`. It is Theorem 5.2 (with
Theorem 4.7 for `r = 2`) as proved in `ProjectiveFaces.Higher.higherState`: the body is affinely
isomorphic to `St_{r+1}(D)`, its dimension is `r + d r (r + 1) / 2`, and the relative boundary of
the face of each line is a sphere of dimension `d`.
-/

@[expose] public section

namespace ProjectiveFaces.Global

open ProjectiveFacesTargets

/-- **Theorem A.** If the faces of a nonempty compact convex `K ⊆ ℝ^N` form the flats of a
projective space of dimension `r ≥ 2`, then `K` is affinely isomorphic to `S_{r+1}(D)` for an
allowed `D` of real dimension `d`, `2 dim K = 2r + d r (r + 1)`, and the relative boundary of the
face of every line is homeomorphic to the sphere `S^d`. -/
theorem projectiveFaces {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) {P : Type} (ℒ : Set (Set P)) (hP : IsProjectiveSpace ℒ) (r : ℕ)
    (hr : 2 ≤ r) (hdim : HasProjDim ℒ r) (h : Flat ℒ ≃o Face K) :
    ∃ d : ℕ, Allowed (r + 1) d ∧ AffIsoOn K (St (r + 1) d) ∧
      2 * adim K = 2 * r + d * r * (r + 1) ∧
      ∀ L : Flat ℒ, L.1 ∈ ℒ →
        Nonempty (intrinsicFrontier ℝ (h L).1 ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have _ := hne
  exact ProjectiveFaces.Higher.higherState K hK hcv ℒ hP r hr hdim h

end ProjectiveFaces.Global
