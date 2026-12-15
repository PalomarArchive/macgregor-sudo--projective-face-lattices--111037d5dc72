module

public import ProjectiveFaces.Incidence.ThickRank
public import ProjectiveFaces.Incidence.FaceLattice
public import ProjectiveFaces.Incidence.Subspace

/-!
# Satisfiability and boundary checks for the incidence statements

* The projective line with three points (`line3`) is a projective space of dimension one.
* The Fano plane (`fano`) is a projective space of dimension two, so the hypotheses of the plane
  statements (a flat of height three) can hold.
* Boundary cases: the empty set has no projective plane of faces; the flat spanned by a point and
  itself is that point; `rank` of the bottom is zero.
-/

@[expose] public section

namespace ProjectiveFaces.Incidence.Checks

open Set Order ProjectiveFacesTargets ProjectiveFaces.Incidence

/-! ### A projective line with three points -/

/-- The projective line with three points: one line, everything. -/
def line3 : Set (Set (Fin 3)) := {univ}

theorem line3_isProjectiveSpace : IsProjectiveSpace line3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b _
    refine ⟨univ, ⟨rfl, mem_univ a, mem_univ b⟩, ?_⟩
    rintro L ⟨hL, -, -⟩; exact hL
  · rintro L rfl
    exact ⟨0, 1, 2, mem_univ _, mem_univ _, mem_univ _, by decide, by decide, by decide⟩
  · intro a b c e hab hac hae hbc hbe hce
    exfalso
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> simp_all

theorem line3_hasProjDim : HasProjDim line3 1 := by
  rw [hasProjDim_iff_height]
  have hmem : (univ : Set (Fin 3)) ∈ line3 := mem_singleton _
  have : (⊤ : Flat line3) = lineFlat line3_isProjectiveSpace hmem :=
    Subtype.ext (by simp [lineFlat])
  rw [this, height_lineFlat]; rfl

/-- The rank formula, frame and basis statements have satisfiable hypotheses. -/
example : ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ 1 ∧
    ∃ p q : P, p ≠ q :=
  ⟨Fin 3, line3, line3_isProjectiveSpace, line3_hasProjDim, 0, 1, by decide⟩

/-! ### The Fano plane -/

/-- The seven lines of the Fano plane on the points `0, …, 6`. -/
def fanoLine : Fin 7 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}]

/-- The Fano plane. -/
def fano : Set (Set (Fin 7)) := {L | ∃ i, L = ↑(fanoLine i)}

theorem fano_meet : ∀ L₁ ∈ fano, ∀ L₂ ∈ fano, (L₁ ∩ L₂).Nonempty := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have : ∀ i j : Fin 7, ∃ x, x ∈ fanoLine i ∧ x ∈ fanoLine j := by decide
  obtain ⟨x, hi, hj⟩ := this i j
  exact ⟨x, Finset.mem_coe.2 hi, Finset.mem_coe.2 hj⟩

theorem fano_isProjectiveSpace : IsProjectiveSpace fano := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have hex : ∀ a b : Fin 7, a ≠ b → ∃ i, a ∈ fanoLine i ∧ b ∈ fanoLine i := by decide
    have huniq : ∀ a b : Fin 7, a ≠ b → ∀ i j, a ∈ fanoLine i → b ∈ fanoLine i →
        a ∈ fanoLine j → b ∈ fanoLine j → fanoLine i = fanoLine j := by decide
    obtain ⟨i, hai, hbi⟩ := hex a b hab
    refine ⟨↑(fanoLine i), ⟨⟨i, rfl⟩, hai, hbi⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, haj, hbj⟩
    rw [huniq a b hab j i haj hbj hai hbi]
  · rintro _ ⟨i, rfl⟩
    have : ∀ i : Fin 7, ∃ a b c, a ∈ fanoLine i ∧ b ∈ fanoLine i ∧ c ∈ fanoLine i ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide
    obtain ⟨a, b, c, ha, hb, hc, h1, h2, h3⟩ := this i
    exact ⟨a, b, c, ha, hb, hc, h1, h2, h3⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L₃ hL₃ L₄ hL₄ _ _ _ _
    exact fano_meet L₃ hL₃ L₄ hL₄

theorem fano_hasProjDim : HasProjDim fano 2 := by
  refine hasProjDim_two_of_meet fano_isProjectiveSpace fano_meet (L₀ := ↑(fanoLine 0)) ⟨0, rfl⟩ ?_
  intro h
  have : (3 : Fin 7) ∈ (↑(fanoLine 0) : Set (Fin 7)) := h ▸ mem_univ _
  exact absurd this (by decide)

/-- The plane statements have satisfiable hypotheses: the whole Fano plane is a flat of height
three in a projective space. -/
example : height (⊤ : Flat fano) = 3 := by
  rw [hasProjDim_iff_height.1 fano_hasProjDim]; rfl

/-- In the Fano plane two distinct lines meet in exactly one point (an instance of
`lines_meet_in_plane`). -/
example : ∃ S S' : Flat fano, rank S = 2 ∧ rank S' = 2 ∧ S ≠ S' := by
  have hQ : height (⊤ : Flat fano) = 3 := by rw [hasProjDim_iff_height.1 fano_hasProjDim]; rfl
  obtain ⟨S, S', -, -, h1, h2, h3⟩ := exists_two_lines_in_plane fano_isProjectiveSpace hQ
  exact ⟨S, S', h1, h2, h3⟩

/-! ### Boundary checks -/

/-- The empty set does not have a projective plane of faces. -/
example : ¬ PlaneFaces (∅ : Set (U 1)) := by
  rintro ⟨-, -, -, -, L, -, ⟨⟨-, hL⟩, ⟨x, hx⟩, -⟩, -, -⟩
  exact hL.subset hx

/-- A single point does not have a projective plane of faces (no line face has three points). -/
example : ¬ PlaneFaces ({0} : Set (U 1)) := by
  rintro ⟨-, -, -, h4, L, -, hL, -, -⟩
  obtain ⟨a, b, -, -, -, -, haL, hbL, -, hab, -, -⟩ := h4 L hL
  exact hab ((hL.1.2.subset haL).trans (hL.1.2.subset hbL).symm)

/-- The flat spanned by a point and itself is that point. -/
example {P : Type} (ℒ : Set (Set P)) (a : P) : pj ℒ a a = {a} := pj_self a

/-- The rank of the empty flat is zero. -/
example {P : Type} (ℒ : Set (Set P)) : rank (⊥ : Flat ℒ) = 0 := rank_bot

end ProjectiveFaces.Incidence.Checks
