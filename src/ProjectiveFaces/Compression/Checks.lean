module

public import ProjectiveFaces.Compression.Main
public import ProjectiveFaces.Frame.Checks

/-!
# Checks for the deletion maps

Non-vacuity: on the model body of projective dimension 3 with a frame `e₀, …, e₃` and vertex
coordinates, `projectExtreme` applies with `I = {0, 1}` to the vertex `e₀` (which is not in
`T = F_{{2,3}}`), and `keepSlots_discard` applies to `e₂`. Junk values: `keepSlots ∅` and the
case `|I| ≤ 1` are not excluded by the definition, but `projectExtreme` requires `2 ≤ |I|`; for
`I = univ` the statement holds with `T = ⊥` and `q = x`.
-/

@[expose] public section

namespace ProjectiveFaces.Compression.Checks

open Set Module ProjectiveFacesTargets ProjectiveFaces.Incidence ProjectiveFaces.Homogeneous
open ProjectiveFaces.Frame ProjectiveFaces.Compression

example : ∃ (M : ℕ) (L : Set (U M)) (q : U M) (c : ℝ), q ∈ L ∧ 0 < c := by
  obtain ⟨M, L, -, hKc, hcv, -, P, ℒ, hP, hd, ⟨hf⟩⟩ :=
    ProjectiveFaces.ModelFacesN.modelFlatsAll (n := 4) (d := 1) (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  obtain ⟨p, e, hF⟩ := exists_isFrame hP hKc hd hf
  obtain ⟨a, ha⟩ := exists_vertexCoords hP hcv hd (by norm_num) rfl hF
  have hb : ¬ pt ℒ (p 0) ≤ cflatP ℒ p ({0, 1} : Finset (Fin 4))ᶜ := by
    rw [pt_le_cflatP_iff hF]; simp
  obtain ⟨q, hq, c, hc, -⟩ := projectExtreme hP hKc hcv hd (by norm_num) rfl hF ha {0, 1}
    (by decide) (hF.vertex 0) hb
  refine ⟨M, L, q, c, face_subset hf _ (by rw [hq]; rfl), hc⟩

example : ∃ (M : ℕ) (_L : Set (U M)), True := by
  obtain ⟨M, L, -, hKc, hcv, -, P, ℒ, hP, hd, ⟨hf⟩⟩ :=
    ProjectiveFaces.ModelFacesN.modelFlatsAll (n := 4) (d := 1) (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  obtain ⟨p, e, hF⟩ := exists_isFrame hP hKc hd hf
  obtain ⟨a, ha⟩ := exists_vertexCoords hP hcv hd (by norm_num) rfl hF
  have hb : pt ℒ (p 2) ≤ cflatP ℒ p ({0, 1} : Finset (Fin 4))ᶜ := by
    rw [pt_le_cflatP_iff hF]; decide
  have := keepSlots_discard hP hKc hcv hd (by norm_num) rfl hF ha {0, 1} (hF.vertex 2) hb
  exact ⟨M, L, trivial⟩

end ProjectiveFaces.Compression.Checks
