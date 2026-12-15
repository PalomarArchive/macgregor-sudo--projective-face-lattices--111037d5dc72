module

public import ProjectiveFaces.ExposedFacesExample.Points
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.RelSeries

/-!
# The exposed faces of the example form a modular lattice; all faces do not

For the body `K = {ρ ≤ 2, max(0, ρ - 1)² ≤ z ≤ 2 - ρ²/4}` with bottom disc `D = {ρ ≤ 1, z = 0}`:

* `exposed_cases`: the exposed faces of `K` are `∅`, `K`, `D` and the singletons of the extreme
  points outside `D`;
* `ExposedFace`: the exposed faces ordered by inclusion. Every strict inclusion starts at `∅` or
  ends at `K`, so the order is a lattice (`ExposedFace.instLattice`, built by `lengthTwoLattice`;
  its meet is intersection, `ExposedFace.coe_inf`), it is modular (`exposed_modular`), and its
  strict chains have length at most two, with a chain `∅ ⊂ D ⊂ K` of length two
  (`exposed_length_le`, `exposed_length_eq`);
* in the lattice of all faces (`ProjectiveFaces.Faces.Face K`, lattice structure from
  `ProjectiveFaces.FreeJoin`), with the rim point `p = (1, 0, 0)` and the top point
  `t = (0, 0, 2)`: no proper face contains both, so `p ∨ t = K`, while `t ∧ D = ∅`; hence
  `(p ∨ t) ∧ D = D ≠ p = p ∨ (t ∧ D)` although `p ≤ D`, and the face lattice is not modular
  (`faces_not_modular`).

The bundled statement is `exposedOnly`.
-/

@[expose] public section

open Set

namespace ProjectiveFaces.ExposedFacesExample

/-! ### Bounded orders of length two -/

section LengthTwo

variable {α : Type*} [PartialOrder α]

open Classical in
/-- A partial order with a least element `bot` and a greatest element `top` in which every strict
inequality `a < b` has `a = bot` or `b = top` is a lattice: the join of incomparable elements is
`top` and their meet is `bot`. The order of the lattice is the given order. -/
@[instance_reducible]
noncomputable def lengthTwoLattice (bot top : α) (hbot : ∀ a, bot ≤ a) (htop : ∀ a, a ≤ top)
    (h : ∀ a b : α, a < b → a = bot ∨ b = top) : Lattice α :=
  { ‹PartialOrder α› with
    sup := fun a b => if a ≤ b then b else if b ≤ a then a else top
    le_sup_left := fun a b => by
      split_ifs with h1 h2
      · exact h1
      · exact le_rfl
      · exact htop a
    le_sup_right := fun a b => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact h2
      · exact htop b
    sup_le := fun a b c hac hbc => by
      split_ifs with h1 h2
      · exact hbc
      · exact hac
      · rcases eq_or_lt_of_le hac with e | lt
        · subst e; exact absurd hbc h2
        · rcases h a c lt with e | e
          · exact absurd (e ▸ hbot b) h1
          · exact e ▸ le_rfl
    inf := fun a b => if a ≤ b then a else if b ≤ a then b else bot
    inf_le_left := fun a b => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact h2
      · exact hbot a
    inf_le_right := fun a b => by
      split_ifs with h1 h2
      · exact h1
      · exact le_rfl
      · exact hbot b
    le_inf := fun a b c hab hac => by
      split_ifs with h1 h2
      · exact hab
      · exact hac
      · rcases eq_or_lt_of_le hab with e | lt
        · subst e; exact absurd hac h1
        · rcases h a b lt with e | e
          · exact e ▸ hbot a
          · exact absurd (e ▸ htop c) h2 }

/-- The lattice `lengthTwoLattice` is modular. -/
theorem lengthTwo_modular (bot top : α) (hbot : ∀ a, bot ≤ a) (htop : ∀ a, a ≤ top)
    (h : ∀ a b : α, a < b → a = bot ∨ b = top) :
    @IsModularLattice α (lengthTwoLattice bot top hbot htop h) := by
  let _ := lengthTwoLattice bot top hbot htop h
  refine ⟨fun {x} y {z} hxz => ?_⟩
  rcases eq_or_lt_of_le hxz with e | lt
  · subst e; exact inf_le_right.trans le_sup_left
  · rcases h x z lt with e | e
    · subst e
      rw [sup_eq_right.2 (hbot y)]
      exact le_sup_right
    · subst e
      rw [inf_eq_left.2 (htop _), inf_eq_left.2 (htop y)]

/-- In such an order every strict chain has length at most two. -/
theorem lengthTwo_length_le (bot top : α) (hbot : ∀ a, bot ≤ a) (htop : ∀ a, a ≤ top)
    (h : ∀ a b : α, a < b → a = bot ∨ b = top) (s : LTSeries α) : s.length ≤ 2 := by
  by_contra hs
  push Not at hs
  have h01 : s ⟨0, by omega⟩ < s ⟨1, by omega⟩ := s.strictMono (by simp [Fin.lt_def])
  have h12 : s ⟨1, by omega⟩ < s ⟨2, by omega⟩ := s.strictMono (by simp [Fin.lt_def])
  have h23 : s ⟨2, by omega⟩ < s ⟨3, by omega⟩ := s.strictMono (by simp [Fin.lt_def])
  rcases h _ _ h12 with e | e
  · rw [e] at h01; exact absurd (hbot _) (not_le_of_gt h01)
  · rw [e] at h23; exact absurd (htop _) (not_le_of_gt h23)

end LengthTwo

/-! ### Exposed faces -/

/-- The exposed faces of `K` are `∅`, `K`, the disc `D` and the singletons of the extreme points
of `K` outside `D`. (Mathlib's `IsExposed` counts `∅` and `K` as exposed.) -/
theorem exposed_cases {B : Set R3} :
    IsExposed ℝ Kex B ↔
      B = ∅ ∨ B = Kex ∨ B = disc ∨ ∃ p ∈ Kex.extremePoints ℝ, p ∉ disc ∧ B = {p} := by
  constructor
  · intro hB
    rcases face_cases (hB.convex kex_convex) hB.isExtreme with h | h | h | ⟨p, hp, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ⟨p, hp, fun hpD => ?_, rfl⟩))
      rcases hpD.1.lt_or_eq with h1 | h1
      · exact not_extreme_of_disc_lt hpD h1 hp
      · exact rim_not_exposed hpD h1 (mem_exposedPoints_iff_exposed_singleton.2 hB)
  · rintro (rfl | rfl | rfl | ⟨p, hp, hpD, rfl⟩)
    · exact isExposed_empty
    · exact IsExposed.refl _
    · exact disc_isExposed
    · exact mem_exposedPoints_iff_exposed_singleton.1 (exposed_of_extreme_not_disc hp hpD)

/-- The exposed faces of `K`, ordered by inclusion. -/
def ExposedFace : Type := {B : Set R3 // IsExposed ℝ Kex B}

namespace ExposedFace

instance : PartialOrder ExposedFace := Subtype.partialOrder _

instance : CoeOut ExposedFace (Set R3) := ⟨Subtype.val⟩

theorem le_iff {a b : ExposedFace} : a ≤ b ↔ (a : Set R3) ⊆ b := Iff.rfl

/-- The empty exposed face. -/
def bot : ExposedFace := ⟨∅, isExposed_empty⟩

/-- The exposed face `K`. -/
def top : ExposedFace := ⟨Kex, IsExposed.refl _⟩

/-- The disc as an exposed face. -/
def discE : ExposedFace := ⟨disc, disc_isExposed⟩

theorem bot_le' (a : ExposedFace) : bot ≤ a := empty_subset _

theorem le_top' (a : ExposedFace) : a ≤ top := a.2.subset

theorem ext' {a b : ExposedFace} (h : (a : Set R3) = b) : a = b := Subtype.ext h

theorem two_mem_disc : ∃ x ∈ disc, ∃ y ∈ disc, x ≠ y :=
  ⟨_, zero_mem_disc, _, rimPt_mem_disc, by simp [rimPt]⟩

/-- Every strict inclusion of exposed faces starts at `∅` or ends at `K`. -/
theorem lt_cases (a b : ExposedFace) (hab : a < b) : a = bot ∨ b = top := by
  obtain ⟨hle, hnle⟩ := lt_iff_le_not_ge.1 hab
  rw [le_iff] at hle hnle
  rcases exposed_cases.1 a.2 with ha | ha | ha | ⟨p, -, hpD, ha⟩
  · exact Or.inl (ext' ha)
  · exact absurd (by rw [ha]; exact b.2.subset) hnle
  · rcases exposed_cases.1 b.2 with hb | hb | hb | ⟨q, -, -, hb⟩
    · exact absurd (by rw [hb]; exact empty_subset _) hnle
    · exact Or.inr (ext' hb)
    · exact absurd (by rw [ha, hb]) hnle
    · obtain ⟨x, hx, y, hy, hxy⟩ := two_mem_disc
      rw [ha, hb] at hle
      exact absurd ((hle hx).trans (hle hy).symm) hxy
  · rcases exposed_cases.1 b.2 with hb | hb | hb | ⟨q, -, -, hb⟩
    · exact absurd (by rw [hb]; exact empty_subset _) hnle
    · exact Or.inr (ext' hb)
    · rw [ha, hb] at hle
      exact absurd (hle rfl) hpD
    · rw [ha, hb] at hle hnle
      exact absurd (by rw [singleton_subset_iff.1 hle]) hnle

/-- The exposed faces of `K` form a lattice under inclusion. -/
noncomputable instance instLattice : Lattice ExposedFace :=
  lengthTwoLattice bot top bot_le' le_top' lt_cases

open Classical in
/-- The meet of two exposed faces is their intersection. -/
theorem coe_inf (a b : ExposedFace) : ((a ⊓ b : ExposedFace) : Set R3) = (a : Set R3) ∩ b := by
  by_cases h1 : a ≤ b
  · rw [inf_eq_left.2 h1]; exact (inter_eq_left.2 h1).symm
  by_cases h2 : b ≤ a
  · rw [inf_eq_right.2 h2]; exact (inter_eq_right.2 h2).symm
  have hbot : a ⊓ b = bot := by
    show (if a ≤ b then a else if b ≤ a then b else bot) = bot
    simp only [h1, h2, ↓reduceIte]
  rw [hbot]
  show (∅ : Set R3) = _
  rw [le_iff] at h1 h2
  symm
  rcases exposed_cases.1 a.2 with ha | ha | ha | ⟨p, -, hpD, ha⟩
  · rw [ha, empty_inter]
  · exact absurd (by rw [ha]; exact b.2.subset) h2
  · rcases exposed_cases.1 b.2 with hb | hb | hb | ⟨q, -, hqD, hb⟩
    · rw [hb, inter_empty]
    · exact absurd (by rw [hb]; exact a.2.subset) h1
    · exact absurd (by rw [ha, hb]) h1
    · rw [ha, hb]
      exact eq_empty_iff_forall_notMem.2 fun x hx => hqD (by rw [← mem_singleton_iff.1 hx.2]; exact hx.1)
  · rcases exposed_cases.1 b.2 with hb | hb | hb | ⟨q, -, hqD, hb⟩
    · rw [hb, inter_empty]
    · exact absurd (by rw [hb]; exact a.2.subset) h1
    · rw [ha, hb]
      exact eq_empty_iff_forall_notMem.2 fun x hx => hpD (by rw [← mem_singleton_iff.1 hx.1]; exact hx.2)
    · rw [ha, hb]
      refine eq_empty_iff_forall_notMem.2 fun x hx => h1 ?_
      rw [ha, hb, singleton_subset_iff, mem_singleton_iff, ← mem_singleton_iff.1 hx.1,
        ← mem_singleton_iff.1 hx.2]

end ExposedFace

open ExposedFace in
/-- The lattice of exposed faces of `K` is modular. -/
theorem exposed_modular : IsModularLattice ExposedFace :=
  lengthTwo_modular bot top bot_le' le_top' lt_cases

open ExposedFace in
/-- Every strict chain of exposed faces of `K` has length at most two. -/
theorem exposed_length_le (s : LTSeries ExposedFace) : s.length ≤ 2 :=
  lengthTwo_length_le bot top bot_le' le_top' lt_cases s

open ExposedFace in
/-- The chain `∅ ⊂ D ⊂ K` of exposed faces has length two. -/
theorem exposed_length_eq : ∃ s : LTSeries ExposedFace, s.length = 2 := by
  have h1 : bot < discE := lt_iff_le_not_ge.2 ⟨empty_subset _, fun h =>
    (h zero_mem_disc : _ ∈ (∅ : Set R3))⟩
  have h2 : discE < top := lt_iff_le_not_ge.2 ⟨disc_subset, fun h =>
    topPt_not_mem_disc (h topPt_mem)⟩
  refine ⟨⟨2, ![bot, discE, top], fun i => ?_⟩, rfl⟩
  fin_cases i
  · exact h1
  · exact h2

/-! ### All faces -/

instance kexFact : Fact (Convex ℝ Kex) := ⟨kex_convex⟩

open ProjectiveFaces.Faces (Face)
open ProjectiveFaces.FreeJoin (faceJoin)

/-- The face `{(1, 0, 0)}` (a rim point of the disc). -/
def rimFace : Face Kex := ⟨{rimPt}, convex_singleton _, isExtreme_singleton.2 rimPt_extreme⟩

/-- The face `{(0, 0, 2)}` (the top point). -/
def topFace : Face Kex := ⟨{topPt}, convex_singleton _, isExtreme_singleton.2 topPt_extreme⟩

/-- The disc as a face. -/
def discFace : Face Kex := ⟨disc, disc_convex, disc_isExtreme⟩

/-- No proper face contains both the rim point and the top point: their join is `K`. -/
theorem faceJoin_rim_top : faceJoin Kex {rimPt} {topPt} = Kex := by
  have hS : ({rimPt} ∪ {topPt} : Set R3) ⊆ Kex := by
    rintro _ (rfl | rfl)
    · exact disc_subset rimPt_mem_disc
    · exact topPt_mem
  have hsub := FreeJoin.subset_faceHull hS
  obtain ⟨hc, he⟩ := FreeJoin.faceHull_face kex_convex ({rimPt} ∪ {topPt})
  have hr : rimPt ∈ faceJoin Kex {rimPt} {topPt} := hsub (Or.inl rfl)
  have ht : topPt ∈ faceJoin Kex {rimPt} {topPt} := hsub (Or.inr rfl)
  rcases face_cases hc he with h | h | h | ⟨p, -, h⟩
  · unfold faceJoin at hr; rw [h] at hr; exact absurd hr (notMem_empty _)
  · exact h
  · unfold faceJoin at ht; rw [h] at ht; exact absurd ht topPt_not_mem_disc
  · unfold faceJoin at hr ht; rw [h] at hr ht
    have : rimPt = topPt := (mem_singleton_iff.1 hr).trans (mem_singleton_iff.1 ht).symm
    simp [rimPt, topPt] at this

theorem top_inter_disc : ({topPt} : Set R3) ∩ disc = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hx => topPt_not_mem_disc (mem_singleton_iff.1 hx.1 ▸ hx.2)

theorem rimFace_le_discFace : rimFace ≤ discFace :=
  singleton_subset_iff.2 rimPt_mem_disc

theorem rimFace_sup_topFace : rimFace ⊔ topFace = ⊤ := by
  apply Subtype.ext
  rw [FreeJoin.coe_sup, FreeJoin.coe_top]
  exact faceJoin_rim_top

theorem topFace_inf_discFace : topFace ⊓ discFace = ⊥ := by
  apply Subtype.ext
  rw [FreeJoin.coe_inf, FreeJoin.coe_bot]
  exact top_inter_disc

/-- The modular law fails at the rim point `p`, the top point `t` and the disc `D`:
`(p ∨ t) ∧ D = D` while `p ∨ (t ∧ D) = p`. -/
theorem modular_law_fails :
    (rimFace ⊔ topFace) ⊓ discFace ≠ rimFace ⊔ (topFace ⊓ discFace) := by
  rw [rimFace_sup_topFace, topFace_inf_discFace, top_inf_eq, sup_bot_eq]
  intro h
  have : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ ((rimFace : Face Kex) : Set R3) := by
    rw [← h]; exact zero_mem_disc
  simp [rimFace, rimPt] at this

/-- The lattice of all faces of `K` is not modular. -/
theorem faces_not_modular : ¬ IsModularLattice (Face Kex) := by
  intro hmod
  have h := hmod.sup_inf_le_assoc_of_le topFace rimFace_le_discFace
  exact modular_law_fails (le_antisymm h (by
    rw [rimFace_sup_topFace, topFace_inf_discFace, top_inf_eq, sup_bot_eq]
    exact rimFace_le_discFace))

/-- **The restriction to all faces matters** (example after the modular classification).
The body `K = {ρ ≤ 2, max(0, ρ - 1)² ≤ z ≤ 2 - ρ²/4}` in `ℝ³`, `ρ = √(x² + y²)`, is compact and
convex with nonempty interior. Its bottom disc `D = {ρ ≤ 1, z = 0}` is exposed by `z`; every
boundary point outside `D` is an exposed point; the exposed faces are `∅`, `K`, `D` and the
exposed points outside `D`, and ordered by inclusion they form a modular lattice of length two.
A rim point `p` of `D` is extreme but not exposed. The nonempty proper faces are the extreme
points and `D`. With `t = (0, 0, 2)`: `p ∨ t = K` and `t ∧ D = ∅`, so
`(p ∨ t) ∧ D = D ≠ p = p ∨ (t ∧ D)` although `p ≤ D`, and the lattice of all faces is not
modular. -/
theorem exposedOnly :
    IsCompact Kex ∧ Convex ℝ Kex ∧ (interior Kex).Nonempty ∧
    IsExposed ℝ Kex disc ∧
    (∀ p ∈ frontier Kex, p ∉ disc → p ∈ Kex.exposedPoints ℝ) ∧
    (∀ B : Set R3, IsExposed ℝ Kex B ↔
      B = ∅ ∨ B = Kex ∨ B = disc ∨ ∃ p ∈ Kex.extremePoints ℝ, p ∉ disc ∧ B = {p}) ∧
    (∀ a b : ExposedFace, a ≤ b ↔ (a : Set R3) ⊆ b) ∧
    (∀ a b : ExposedFace, ((a ⊓ b : ExposedFace) : Set R3) = (a : Set R3) ∩ b) ∧
    IsModularLattice ExposedFace ∧
    (∀ s : LTSeries ExposedFace, s.length ≤ 2) ∧ (∃ s : LTSeries ExposedFace, s.length = 2) ∧
    (∀ p ∈ disc, rho p = 1 → p ∈ Kex.extremePoints ℝ ∧ p ∉ Kex.exposedPoints ℝ) ∧
    (∀ F : Set R3, Convex ℝ F → IsExtreme ℝ Kex F →
      F = ∅ ∨ F = Kex ∨ F = disc ∨ ∃ p ∈ Kex.extremePoints ℝ, F = {p}) ∧
    rimPt ∈ disc ∧ topPt ∈ Kex.extremePoints ℝ ∧
    faceJoin Kex {rimPt} {topPt} = Kex ∧ ({topPt} : Set R3) ∩ disc = ∅ ∧
    rimFace ≤ discFace ∧
    (rimFace ⊔ topFace) ⊓ discFace ≠ rimFace ⊔ (topFace ⊓ discFace) ∧
    ¬ IsModularLattice (Face Kex) :=
  ⟨kex_isCompact, kex_convex, kex_interior_nonempty, disc_isExposed,
    fun _ hp hd => frontier_exposed hp hd, fun _ => exposed_cases,
    fun _ _ => ExposedFace.le_iff, ExposedFace.coe_inf, exposed_modular, exposed_length_le,
    exposed_length_eq, fun _ hp h1 => ⟨rim_extreme hp h1, rim_not_exposed hp h1⟩,
    fun _ hFc hF => face_cases hFc hF, rimPt_mem_disc, topPt_extreme, faceJoin_rim_top,
    top_inter_disc, rimFace_le_discFace, modular_law_fails, faces_not_modular⟩

end ProjectiveFaces.ExposedFacesExample
