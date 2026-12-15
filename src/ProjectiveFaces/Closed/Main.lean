module

public import ProjectiveFaces.Closed.Compact

/-!
# Closed convex sets with projective face lattice (Proposition 9.1)

`closedProjective_of_projectiveFaces` derives Proposition 9.1 from Theorem A, taken as an explicit
hypothesis `hA` whose type is the statement of Theorem A (`ProjectiveFacesTargets.projectiveFaces`):
a nonempty closed convex set `K ⊆ ℝ^N` whose face lattice is isomorphic to the lattice of flats of
a projective space of projective dimension `r ≥ 2` (at least three points on each line) is
affinely isomorphic to `S_{r+1}(D) × ℝ^ℓ`, with `D` allowed and `ℓ` the dimension of the lineality
space.

Proof: split off the lineality space (`linealitySplit`); the section `K₀` is closed, convex,
line-free and has the same face lattice, so it is compact (`isCompact_of_flatIso`); Theorem A
gives `K₀ ≅ S_{r+1}(D)`, and `K ≅ K₀ × ℝ^ℓ ≅ S_{r+1}(D) × ℝ^ℓ`.
-/

@[expose] public section

namespace ProjectiveFaces.Closed

open Set Module ProjectiveFacesTargets

/-- **Proposition 9.1 from Theorem A.** Assume Theorem A (`hA`, the statement of
`ProjectiveFacesTargets.projectiveFaces`). Under the same incidence hypothesis, a nonempty closed
convex `K ⊆ ℝ^N` is affinely isomorphic to `S_{r+1}(D) × ℝ^ℓ` for an allowed `D`, where `ℓ` is the
dimension of the span of the lineality space `{v | ∀ x ∈ K, ∀ t, x + t v ∈ K}` (which equals the
lineality space itself, `span_lineality_eq`). The exponent `ℓ` may be zero. -/
theorem closedProjective_of_projectiveFaces
    (hA : ∀ {N : ℕ} (K : Set (U N)), K.Nonempty → IsCompact K → Convex ℝ K →
      ∀ {P : Type} (ℒ : Set (Set P)), IsProjectiveSpace ℒ → ∀ (r : ℕ), 2 ≤ r →
      HasProjDim ℒ r → ∀ (h : Flat ℒ ≃o Face K),
      ∃ d : ℕ, Allowed (r + 1) d ∧ AffIsoOn K (St (r + 1) d) ∧
        2 * adim K = 2 * r + d * r * (r + 1) ∧
        ∀ L : Flat ℒ, L.1 ∈ ℒ →
          Nonempty (intrinsicFrontier ℝ (h L).1 ≃ₜ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsClosed K)
    (hcv : Convex ℝ K) {P : Type} (ℒ : Set (Set P)) (hP : IsProjectiveSpace ℒ) (r : ℕ)
    (hr : 2 ≤ r) (hdim : HasProjDim ℒ r) (h : Flat ℒ ≃o Face K) :
    ∃ d : ℕ, Allowed (r + 1) d ∧
      AffIsoOn K (St (r + 1) d ×ˢ
        (Set.univ : Set (U (Module.finrank ℝ (Submodule.span ℝ (lineality K)))))) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℝ (lineality K))
  obtain ⟨-, hK₀c, hK₀cv, hK₀ne, hK₀l, hiso, e, -⟩ := linealitySplit hne hK hcv W hW
  have hcomp : IsCompact (K ∩ (W : Set (U N))) :=
    isCompact_of_flatIso hK₀c hK₀cv hK₀l hP hr hdim (h.trans e)
  obtain ⟨d, hd, hAff, -, -⟩ := hA (K ∩ (W : Set (U N))) hK₀ne hcomp hK₀cv ℒ hP r hr hdim
    (h.trans e)
  exact ⟨d, hd, AffIsoOn.trans hiso (AffIsoOn.prod_univ hAff)⟩

end ProjectiveFaces.Closed
