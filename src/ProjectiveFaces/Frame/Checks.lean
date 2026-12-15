module

public import ProjectiveFaces.Frame.Main
public import ProjectiveFaces.ModelFacesN

/-!
# Checks for the frame decomposition

Non-vacuity: the hypotheses of `uniqueHyperplaneSupport` and `frameDecomp` are jointly satisfied
by the model body `S₄(ℝ)` (a projective space of dimension three), with a frame and vertex
coordinates. Junk values: the dimension hypothesis `2 ≤ r` excludes the cases where the hyperplane
faces are points (r = 1) or empty (r = 0); `n = r + 1` is an equality of natural numbers without
subtraction; `IsExposing` excludes the zero functional on a proper face (`exposing_ne_zero`).
-/

@[expose] public section

namespace ProjectiveFaces.Frame.Checks

open Set Module ProjectiveFacesTargets ProjectiveFaces.Incidence
open ProjectiveFaces.Frame

/-- The hypotheses of the frame decomposition hold for a model body of projective dimension 3. -/
theorem hyps_satisfiable :
    ∃ (M : ℕ) (L : Set (U M)) (P : Type) (ℒ : Set (Set P)) (hf : Flat ℒ ≃o Face L)
      (p : Fin 4 → P) (e : Fin 4 → U M) (a : Fin 4 → (ℝ × U M →ₗ[ℝ] ℝ)),
      IsCompact L ∧ Convex ℝ L ∧ IsProjectiveSpace ℒ ∧ HasProjDim ℒ 3 ∧ IsFrame hf p e ∧
        IsVertexCoords hf p e a := by
  obtain ⟨M, L, -, hKc, hcv, -, P, ℒ, hP, hd, ⟨hf⟩⟩ :=
    ProjectiveFaces.ModelFacesN.modelFlatsAll (n := 4) (d := 1) (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  obtain ⟨p, e, hF⟩ := exists_isFrame hP hKc hd hf
  obtain ⟨a, ha⟩ := exists_vertexCoords hP hcv hd (by norm_num) rfl hF
  exact ⟨M, L, P, ℒ, hf, p, e, a, hKc, hcv, hP, hd, hF, ha⟩

/-- Applying the decomposition to the witness: some common side dimension `d ≥ 1` with
`dim E_K = 4 + 6 d`. -/
example : ∃ (M : ℕ) (L : Set (U M)) (d : ℕ), 1 ≤ d ∧
    finrank ℝ (vectorSpan ℝ L) + 1 = 4 + d * Nat.choose 4 2 := by
  obtain ⟨M, L, -, hKc, hcv, -, P, ℒ, hP, hd, ⟨hf⟩⟩ :=
    ProjectiveFaces.ModelFacesN.modelFlatsAll (n := 4) (d := 1) (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  obtain ⟨p, e, hF⟩ := exists_isFrame hP hKc hd hf
  obtain ⟨a, ha⟩ := exists_vertexCoords hP hcv hd (by norm_num) rfl hF
  obtain ⟨-, -, -, -, d, hd1, -, -, -, h⟩ :=
    frameDecomp hP hKc hcv hd (by norm_num) rfl hF ha
  exact ⟨M, L, d, hd1, h⟩

/-- Lemma 5.1 applies to the witness: the hyperplane face opposite a frame vertex. -/
example : ∃ (M : ℕ) (_L : Set (U M)) (c : ℝ), 0 < c := by
  obtain ⟨M, L, -, hKc, hcv, -, P, ℒ, hP, hd, ⟨hf⟩⟩ :=
    ProjectiveFaces.ModelFacesN.modelFlatsAll (n := 4) (d := 1) (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  obtain ⟨p, e, hF⟩ := exists_isFrame hP hKc hd hf
  obtain ⟨a, ha⟩ := exists_vertexCoords hP hcv hd (by norm_num) rfl hF
  obtain ⟨c, hc, -⟩ := uniqueHyperplaneSupport hP hKc hcv hd (by norm_num) hf
    (isCoatom_opp hP hd rfl hF 0) (ha 0).1 (ha 0).1
  exact ⟨M, L, c, hc⟩

/-- An exposing functional of a face other than `K` is not zero. -/
theorem exposing_ne_zero {N : ℕ} {K F : Set (U N)} {x : U N} (hx : x ∈ K) (hxF : x ∉ F)
    (hF : Convex ℝ F) {g : ℝ × U N →ₗ[ℝ] ℝ} (hg : IsExposing K F g) : g ≠ 0 := by
  rintro rfl
  have := hg.pos hF hx hxF
  simp at this

end ProjectiveFaces.Frame.Checks
