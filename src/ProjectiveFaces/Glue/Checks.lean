module

public import ProjectiveFaces.Glue.Extend
public import ProjectiveFaces.ModelFacesN

/-!
# The pivot identity, and checks for the gluing step

`forceAssoc`: the pivot identity `|α|² (βγ) = (βᾱ)(αγ)` on all of `coef d` rules out the octonions
(the last step of the proof of Theorem 5.2). The examples check that the hypotheses of the main
statements of this module are jointly satisfiable, on the real state body `St₄(ℝ)` for the
geometric ones, and record the behaviour of the definitions at degenerate values.

Reference: J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. 39 (2002), §2.2.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Glue

open Set Module
open ProjectiveFacesTargets (U Flat Face Coef Mat cmul cconj coef Idem Allowed IsProjectiveSpace
  HasProjDim)
open ProjectiveFaces.Homogeneous ProjectiveFaces.Incidence ProjectiveFaces.Frame
  ProjectiveFaces.Compression ProjectiveFaces.Minors ProjectiveFaces.Herm ProjectiveFaces.Scalar

/-- **The octonions fail the pivot identity** (proof of Theorem 5.2): if
`|α|² (βγ) = (βᾱ)(αγ)` for all `α, β, γ ∈ coef d`, then `d ≠ 8`. -/
theorem forceAssoc {d : ℕ}
    (h : ∀ α ∈ coef d, ∀ β ∈ coef d, ∀ γ ∈ coef d,
      csq α • cmul β γ = cmul (cmul β (cconj α)) (cmul α γ)) : d ≠ 8 := by
  rintro rfl
  obtain ⟨α, β, γ, hne⟩ := octWitness
  exact hne (h α (mem_coef_eight α) β (mem_coef_eight β) γ (mem_coef_eight γ))

/-- Non-vacuity of `forceAssoc`: the pivot identity holds over the quaternions. -/
example : ∀ α ∈ coef 4, ∀ β ∈ coef 4, ∀ γ ∈ coef 4,
    csq α • cmul β γ = cmul (cmul β (cconj α)) (cmul α γ) := by
  intro α hα β hβ γ hγ
  have hs := subalgebra (d := 4) (by norm_num)
  have hc : cconj α ∈ coef 4 := hs.2.2.2 α hα
  rw [cmul_assoc_four hβ hc (hs.2.2.1 α hα γ hγ), ← cmul_assoc_four hc hα hγ,
    (cmul_cconj_self α).2, cmul_smul_left, cmul_one_left, cmul_smul_right]

/-- Junk check: the octonions are not allowed in order four, so `extendFrame` never returns them. -/
example : ¬ Allowed 4 8 := by
  rintro (⟨-, h | h | h⟩ | ⟨h, -⟩) <;> omega

/-- Junk check: no frame index lies below `0`. -/
example (n : ℕ) : Gs n 0 = ∅ := by ext i; simp [mem_Gs]

/-- The standing hypotheses `Ctx` are satisfiable: on a model of `St₄(ℝ)` (projective dimension
three) a frame and vertex coordinates exist. -/
theorem ctx_satisfiable : ∃ (M : ℕ) (L : Set (U M)) (P : Type) (ℒ : Set (Set P))
    (hf : Flat ℒ ≃o Face L) (p : Fin 4 → P) (e : Fin 4 → U M)
    (a : Fin 4 → (ℝ × U M →ₗ[ℝ] ℝ)), Ctx hf 3 p e a := by
  have hA : Allowed 4 1 := Or.inl ⟨by norm_num, Or.inl rfl⟩
  obtain ⟨M, L, -, hLc, hLv, -, P, ℒ, hP, hd, ⟨hf⟩⟩ := ProjectiveFaces.ModelFacesN.modelFlatsAll hA
  obtain ⟨p, e, hF⟩ := exists_isFrame hP hLc hd hf
  obtain ⟨a, ha⟩ := exists_vertexCoords hP hLv hd (by norm_num) rfl hF
  exact ⟨M, L, P, ℒ, hf, p, e, a, ⟨hP, hLc, hLv, hd, by norm_num, rfl, hF, ha⟩⟩

/-- Non-vacuity of `lastColumnFree`: its hypotheses hold with `ω = 1`, `J = {0}` and `u = 0`. -/
example : ∃ (M : ℕ) (L : Set (U M)) (P : Type) (ℒ : Set (Set P))
    (hf : Flat ℒ ≃o Face L) (p : Fin 4 → P) (e : Fin 4 → U M)
    (a : Fin 4 → (ℝ × U M →ₗ[ℝ] ℝ)), Ctx hf 3 p e a ∧
      ∀ s ∈ ({0} : Finset (Fin 4)), s < 1 := by
  obtain ⟨M, L, P, ℒ, hf, p, e, a, C⟩ := ctx_satisfiable
  exact ⟨M, L, P, ℒ, hf, p, e, a, C, by decide⟩

/-- Non-vacuity of `extendFrame`: on the model, the first three frame indices are glued
(`glued_three`), which is the hypothesis of `extendFrame` with `m = 3 < 4`. -/
example : ∃ (M : ℕ) (L : Set (U M)) (P : Type) (ℒ : Set (Set P))
    (hf : Flat ℒ ≃o Face L) (p : Fin 4 → P) (e : Fin 4 → U M)
    (a : Fin 4 → (ℝ × U M →ₗ[ℝ] ℝ)) (C : Ctx hf 3 p e a) (d : ℕ)
    (y : Gauge hf p a (Nat.le_of_succ_le (le_refl 4))), Allowed 3 d ∧
      Glued C (Nat.le_of_succ_le (le_refl 4)) d y := by
  obtain ⟨M, L, P, ℒ, hf, p, e, a, C⟩ := ctx_satisfiable
  obtain ⟨d, y, hA, hG⟩ := glued_three C (Nat.le_of_succ_le (le_refl 4))
  exact ⟨M, L, P, ℒ, hf, p, e, a, C, d, y, hA, hG⟩

/-- Non-vacuity of `overlap`: three copies of `ℝ = coef 1` with `B_{st}(x, x') = x x̄'` satisfy
its hypotheses. -/
example : ∃ (Q : ∀ _ : Fin 3, QuadraticForm ℝ (coefSub 1))
    (B : ∀ _ _ : Fin 3, coefSub 1 →ₗ[ℝ] coefSub 1 →ₗ[ℝ] Coef),
    (∀ s, finrank ℝ (coefSub 1) = 1 ∧ (Q s).PosDef) ∧ (∀ s t x x', B s t x x' ∈ coef 1) ∧
    ∀ u : Fin 3 → coefSub 1,
      MinorEqs (mkMat (fun s => Q s (u s)) (fun s t => B s t (u s) (u t))) := by
  have hs := subalgebra (d := 1) (by norm_num)
  let ι := (coefSub 1).subtype
  refine ⟨fun _ => csqForm ι, fun _ _ => cmulL.compl₁₂ ι (cconjL ∘ₗ ι),
    fun _ => ⟨hs.1, csqForm_posDef (Submodule.injective_subtype _)⟩,
    fun _ _ x x' => hs.2.2.1 _ x.2 _ (hs.2.2.2 _ x'.2), fun u => ?_⟩
  have heq : mkMat (fun s => csqForm ι (u s))
      (fun s t => cmulL.compl₁₂ ι (cconjL ∘ₗ ι) (u s) (u t)) = dyad fun s => (u s : Coef) := by
    funext s t
    rcases lt_trichotomy s t with h | rfl | h
    · rw [mkMat_lt _ _ h]; rfl
    · rw [mkMat_diag, dyad_diag]; rfl
    · rw [mkMat_gt _ _ h]
      simp [dyad, cconj_cmul, cconj_cconj, cconjL]; rfl
  rw [heq]
  exact ⟨dyad_minors_one _, dyad_minors_two_assoc fun i => coef_mono (by norm_num) (u i).2⟩

end ProjectiveFaces.Glue
