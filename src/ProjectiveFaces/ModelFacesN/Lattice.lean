module

public import ProjectiveFaces.Modular.Geometry
public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The subspace lattice of `Dⁿ` is a projective geometry

For a division ring `D` and `n ≥ 1`, the lattice of (left) subspaces of `Dⁿ` is complete,
modular and atomistic, the height of the whole space is `n`, and two distinct one-dimensional
subspaces `D u`, `D v` have a third one, `D (u + v)`, below their join. By the correspondence
between irreducible modular atomistic lattices of finite height and projective geometries
(`ProjectiveFaces.Modular.projective_of_irreducible`; G. Birkhoff, *Lattice Theory*, revised
edition, 1948, Chapter VIII), the subspace lattice is the lattice of flats of a projective space
of projective dimension `n - 1` (`subspaceProjective`).
-/

@[expose] public section

namespace ProjectiveFaces.ModelFacesN

open Order ProjectiveFacesTargets ProjectiveFaces.Split ProjectiveFaces.Modular

variable {D : Type} [DivisionRing D] {V : Type} [AddCommGroup V] [Module D V]

/-- An atom of the subspace lattice is the span of a nonzero vector. -/
theorem exists_span_of_isAtom {a : Submodule D V} (ha : IsAtom a) :
    ∃ u : V, u ≠ 0 ∧ a = D ∙ u := by
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff a).1 ha.1
  refine ⟨u, hu0, ?_⟩
  have hle : (D ∙ u) ≤ a := (Submodule.span_singleton_le_iff_mem u a).2 hu
  rcases ha.le_iff.1 hle with h | h
  · exact absurd ((Submodule.span_singleton_eq_bot).1 h) hu0
  · exact h.symm

/-- The span of a nonzero vector is an atom of the subspace lattice. -/
theorem isAtom_span {u : V} (hu : u ≠ 0) : IsAtom (D ∙ u) := by
  refine ⟨fun h => hu ((Submodule.span_singleton_eq_bot).1 h), fun b hb => ?_⟩
  by_contra hne
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff b).1 hne
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hb.le hw)
  have hc : c ≠ 0 := by rintro rfl; simp at hw0
  have : u ∈ b := by
    have := b.smul_mem c⁻¹ hw
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  exact hb.not_ge ((Submodule.span_singleton_le_iff_mem u b).2 this)

/-- Two distinct atoms of the subspace lattice have a third atom below their join. -/
theorem atomRel_submodule (a b : Submodule D V) (ha : IsAtom a) (hb : IsAtom b) :
    atomRel a b := by
  by_cases hab : a = b
  · exact Or.inl hab
  right
  obtain ⟨u, hu, rfl⟩ := exists_span_of_isAtom ha
  obtain ⟨v, hv, rfl⟩ := exists_span_of_isAtom hb
  have huv : u + v ≠ 0 := by
    intro h
    apply hab
    rw [add_eq_zero_iff_eq_neg] at h
    rw [h, ← Set.neg_singleton, Submodule.span_neg]
  have hne : ∀ w : V, w ≠ 0 → ∀ x : V, (D ∙ w) = (D ∙ (w + x)) → (D ∙ x) ≤ (D ∙ w) := by
    intro w _ x h
    have hx : w + x ∈ D ∙ w := h ▸ Submodule.mem_span_singleton_self _
    have : x ∈ D ∙ w := by
      have := (D ∙ w).sub_mem hx (Submodule.mem_span_singleton_self w)
      simpa using this
    exact (Submodule.span_singleton_le_iff_mem x _).2 this
  refine ⟨D ∙ (u + v), isAtom_span huv, ?_, ?_, ?_⟩
  · intro h
    exact hab ((isAtom_span hu).le_iff.1 (hne u hu v h.symm) |>.resolve_left
      (isAtom_span hv).1).symm
  · intro h
    rw [add_comm] at h
    exact hab ((isAtom_span hv).le_iff.1 (hne v hv u h.symm) |>.resolve_left
      (isAtom_span hu).1)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self u)
      (Submodule.mem_span_singleton_self v)

/-- The height of the whole space `Dⁿ` in its subspace lattice is `n`. -/
theorem height_top_submodule (n : ℕ) :
    height (⊤ : Submodule D (Fin n → D)) = n := by
  rw [← Module.length_eq_height, Module.length_eq_finrank, Module.finrank_fin_fun]

/-- **The subspaces of `Dⁿ` form a projective geometry of dimension `n - 1`.** For a division
ring `D` and `n ≥ 1` there is a projective space (points: the one-dimensional subspaces) of
projective dimension `n - 1` whose lattice of flats is order-isomorphic to the lattice of
subspaces of `Dⁿ`. Every line has at least three points. (Birkhoff, *Lattice Theory*, 1948,
Chapter VIII.) -/
theorem subspaceProjective {n : ℕ} (hn : 1 ≤ n) :
    ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ (n - 1) ∧
      Nonempty (Flat ℒ ≃o Submodule D (Fin n → D)) := by
  have hr : height (⊤ : Submodule D (Fin n → D)) = ((n - 1 : ℕ) : ℕ∞) + 1 := by
    rw [height_top_submodule]; norm_cast; omega
  exact ⟨_, _, projective_of_irreducible hr atomRel_submodule⟩

end ProjectiveFaces.ModelFacesN
