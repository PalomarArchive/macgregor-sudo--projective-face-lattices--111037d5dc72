module

public import ProjectiveFaces.Global.Main
public import ProjectiveFaces.Closed
public import ProjectiveFaces.Modular
public import ProjectiveFaces.ModelFacesN

/-!
# Theorem A discharges the hypotheses of Proposition 9.1 and Theorem B

`ProjectiveFaces.Global.projectiveFaces` is exactly the hypothesis `hA` of
`ProjectiveFaces.Closed.closedProjective_of_projectiveFaces` and of
`ProjectiveFaces.Modular.modularIffFreeJoin_of'`; with the models `modelHyp4` this gives the
theorems `closedProjective` and `modularIffFreeJoin`, with the statements of
`ProjectiveFacesTargets`. Non-vacuity of Theorem A on a model of `St₄(ℝ)` is checked as well.
-/

@[expose] public section

namespace ProjectiveFaces.Global

open ProjectiveFacesTargets

/-- **Proposition 9.1.** Under the same incidence hypothesis as Theorem A, a nonempty closed convex
`K` is affinely isomorphic to `S_{r+1}(D) × ℝ^ℓ` for an allowed `D`, `ℓ` the dimension of the
lineality space. -/
theorem closedProjective {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsClosed K)
    (hcv : Convex ℝ K) {P : Type} (ℒ : Set (Set P)) (hP : IsProjectiveSpace ℒ) (r : ℕ)
    (hr : 2 ≤ r) (hdim : HasProjDim ℒ r) (h : Flat ℒ ≃o Face K) :
    ∃ d : ℕ, Allowed (r + 1) d ∧
      AffIsoOn K (St (r + 1) d ×ˢ
        (Set.univ : Set (U (Module.finrank ℝ (Submodule.span ℝ (lineality K)))))) := by
  exact ProjectiveFaces.Closed.closedProjective_of_projectiveFaces
    ProjectiveFaces.Global.projectiveFaces K hne hK hcv ℒ hP r hr hdim h

/-- **Theorem B.** The face lattice of a nonempty compact convex `K` is modular if and only if `K`
is a free join of a nonempty finite family of nonempty faces, each a point, a compact convex body
of dimension at least two whose relative boundary consists of extreme points, or an affine copy of
`Sₙ(D)` with `n ≥ 3` and `D` allowed at that order. -/
theorem modularIffFreeJoin {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) :
    FaceModular K ↔ ∃ (m : ℕ) (F : Fin m → Set (U N)), 0 < m ∧
      (∀ i, IsFace K (F i) ∧ (F i).Nonempty ∧ FactorKind (F i)) ∧ FreeJoin K F := by
  exact ProjectiveFaces.Modular.modularIffFreeJoin_of' ProjectiveFaces.Global.projectiveFaces
    ProjectiveFaces.ModelFacesN.modelHyp4 K hne hK hcv

/-- Non-vacuity of Theorem A: its hypotheses hold for a model of `St₄(ℝ)` with `r = 3`. -/
example : ∃ (M : ℕ) (L : Set (U M)) (P : Type) (ℒ : Set (Set P)), L.Nonempty ∧ IsCompact L ∧
    Convex ℝ L ∧ IsProjectiveSpace ℒ ∧ 2 ≤ 3 ∧ HasProjDim ℒ 3 ∧
      Nonempty (Flat ℒ ≃o Face L) := by
  obtain ⟨M, L, h1, h2, h3, -, P, ℒ, hP, hd, he⟩ :=
    ProjectiveFaces.ModelFacesN.modelFlatsAll (n := 4) (d := 1) (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  exact ⟨M, L, P, ℒ, h1, h2, h3, hP, by norm_num, hd, he⟩

end ProjectiveFaces.Global
