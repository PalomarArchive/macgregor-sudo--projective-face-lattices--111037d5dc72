module

public import ProjectiveFaces.Modular.Main
public import ProjectiveFaces.ModelFaces

/-!
# Theorem B with the order-three models discharged

The model hypothesis of `modularIffFreeJoin_of` at order three is `ModelFaces.modelFlats`
(the faces of `S₃(D)`, `D = ℝ, ℂ, ℍ, 𝕆`, form a projective plane). `modularIffFreeJoin_of'`
therefore needs the model hypothesis only for orders `n ≥ 4`, where `D = ℝ, ℂ, ℍ`.
-/

@[expose] public section

namespace ProjectiveFaces.Modular

open ProjectiveFacesTargets

/-- The model hypothesis for all orders `n ≥ 3` follows from the hypothesis for `n ≥ 4`, the
order-three case being `ModelFaces.modelFlats`. -/
theorem modelHyp_of_four
    (hModel4 : ∀ n d : ℕ, 4 ≤ n → Allowed n d →
      ∃ (M : ℕ) (L : Set (U M)), L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧ AffIsoOn L (St n d) ∧
        ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ (n - 1) ∧
          Nonempty (Flat ℒ ≃o Face L)) :
    ∀ n d : ℕ, 3 ≤ n → Allowed n d →
      ∃ (M : ℕ) (L : Set (U M)), L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧ AffIsoOn L (St n d) ∧
        ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ (n - 1) ∧
          Nonempty (Flat ℒ ≃o Face L) := by
  intro n d hn hd
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl : n = 3 := by omega
    exact ModelFaces.modelFlats hd
  · exact hModel4 n d h hd

/-- **Theorem B** (`ProjectiveFacesTargets.modularIffFreeJoin`), assuming Theorem A (`hA`) and,
for orders `n ≥ 4` only, that each model `Sₙ(D)` has an affine copy in some `ℝ^M` whose face
lattice is the lattice of flats of a projective space of dimension `n - 1` (`hModel4`). -/
theorem modularIffFreeJoin_of'
    (hA : ∀ {N : ℕ} (K : Set (U N)), K.Nonempty → IsCompact K → Convex ℝ K →
      ∀ {P : Type} (ℒ : Set (Set P)), IsProjectiveSpace ℒ → ∀ (r : ℕ), 2 ≤ r →
      HasProjDim ℒ r → ∀ (h : Flat ℒ ≃o Face K),
      ∃ d : ℕ, Allowed (r + 1) d ∧ AffIsoOn K (St (r + 1) d) ∧
        2 * adim K = 2 * r + d * r * (r + 1) ∧
        ∀ L : Flat ℒ, L.1 ∈ ℒ →
          Nonempty (intrinsicFrontier ℝ (h L).1 ≃ₜ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (hModel4 : ∀ n d : ℕ, 4 ≤ n → Allowed n d →
      ∃ (M : ℕ) (L : Set (U M)), L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧ AffIsoOn L (St n d) ∧
        ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ (n - 1) ∧
          Nonempty (Flat ℒ ≃o Face L))
    {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) :
    FaceModular K ↔ ∃ (m : ℕ) (F : Fin m → Set (U N)), 0 < m ∧
      (∀ i, IsFace K (F i) ∧ (F i).Nonempty ∧ FactorKind (F i)) ∧ FreeJoin K F :=
  modularIffFreeJoin_of hA (modelHyp_of_four hModel4) K hne hK hcv

end ProjectiveFaces.Modular
