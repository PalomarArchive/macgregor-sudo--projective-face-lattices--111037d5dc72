module

public import ProjectiveFaces.Incidence.Flats

/-!
# Two incidence facts about lines in a projective space

For a projective space with points `P` and lines `ℒ`:

* `not_univ_subset_line`: in projective dimension at least two, no line contains every point;
* `line_ne_joinSet`: if a flat `S` has two distinct points and a point `q` lies outside `S` (or
  `S` is everything), then no line through `q` and a point of `S` is the join of `S` and `q`;
* `exists_mem_line_inter_hyperplane`: inside a flat `T`, every line meets every maximal proper
  subflat containing a point.

The last fact is the projective dimension formula for a line and a hyperplane; see O. Veblen and
J. W. Young, *Projective geometry*, vol. I, Ginn 1910, Chapter I, Theorems 9–12.
-/

@[expose] public section

namespace ProjectiveFaces.Closed

open Set ProjectiveFacesTargets ProjectiveFaces.Incidence

variable {P : Type} {ℒ : Set (Set P)}

/-- In a projective space of projective dimension at least two, no line contains all points. -/
theorem not_univ_subset_line {r : ℕ} (hr : 2 ≤ r)
    (hdim : HasProjDim ℒ r) {L : Set P} (hL : L ∈ ℒ) : ¬ (univ ⊆ L) := by
  intro hU
  obtain ⟨c, hcf, hc⟩ := hdim.1
  have h01 : c ⟨0, by omega⟩ ⊂ c ⟨1, by omega⟩ := hc (Fin.mk_lt_mk.2 (by omega))
  have h12 : c ⟨1, by omega⟩ ⊂ c ⟨2, by omega⟩ := hc (Fin.mk_lt_mk.2 (by omega))
  have h23 : c ⟨2, by omega⟩ ⊂ c ⟨3, by omega⟩ := hc (Fin.mk_lt_mk.2 (by omega))
  obtain ⟨x, hx1, -⟩ := exists_of_ssubset h01
  obtain ⟨y, hy2, hy1⟩ := exists_of_ssubset h12
  have hxy : x ≠ y := fun h => hy1 (h ▸ hx1)
  have hL2 : L ⊆ c ⟨2, by omega⟩ := hcf _ x (h12.1 hx1) y hy2 hxy L hL (hU trivial) (hU trivial)
  obtain ⟨z, -, hz2⟩ := exists_of_ssubset h23
  exact hz2 (hL2 (hU trivial))

/-- The join of a flat `S` with two distinct points and a point `q` is not a line through `q`
and a point `p` of `S`, provided `q ∉ S` or `S` is the whole space (projective dimension at
least two). The join of `S` and `q` is `joinSet ℒ S {q}`, the union of the lines from `q` to the
points of `S`. -/
theorem line_ne_joinSet (hP : IsProjectiveSpace ℒ) {r : ℕ} (hr : 2 ≤ r) (hdim : HasProjDim ℒ r)
    {S : Set P} (hS : IsFlat ℒ S) {a b : P} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) {q p : P}
    (hqS : q ∉ S ∨ S = univ) (hpq : q ≠ p) :
    pj ℒ q p ≠ joinSet ℒ S {q} := by
  intro heq
  have hmem : ∀ x ∈ S, x ∈ pj ℒ q p := fun x hx => heq ▸ ⟨x, hx, q, rfl, mem_pj_left⟩
  have hL : pj ℒ q p ∈ ℒ := pj_mem hP hpq
  rcases hqS with hq | hU
  · apply hq
    have hab' : pj ℒ a b = pj ℒ q p := pj_eq_line hP hab hL (hmem a ha) (hmem b hb)
    exact pj_subset hS ha hb (hab' ▸ mem_pj_left)
  · exact not_univ_subset_line hr hdim hL fun x _ => hmem x (hU ▸ trivial)

/-- **A line meets a hyperplane.** Let `R ⊆ T` be flats with `R` nonempty, such that every flat
`J` with `R ⊆ J ⊆ T` is `R` or `T`. Then the line through two distinct points `a, b` of `T` meets
`R`. -/
theorem exists_mem_line_inter_hyperplane (hP : IsProjectiveSpace ℒ) {R T : Set P}
    (hR : IsFlat ℒ R) (hT : IsFlat ℒ T) (hRT : R ⊆ T) (hRne : R.Nonempty)
    (hmax : ∀ J : Set P, IsFlat ℒ J → R ⊆ J → J ⊆ T → J = R ∨ J = T) {a b : P} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≠ b) : ∃ c ∈ pj ℒ a b, c ∈ R := by
  by_cases haR : a ∈ R
  · exact ⟨a, mem_pj_left, haR⟩
  have hJ : IsFlat ℒ (joinSet ℒ R {a}) := isFlat_joinSet hP hR (Incidence.isFlat_singleton a)
  have hRJ : R ⊆ joinSet ℒ R {a} := fun x hx => ⟨x, hx, a, rfl, mem_pj_left⟩
  have hJT : joinSet ℒ R {a} ⊆ T := joinSet_subset hT hRT (singleton_subset_iff.2 ha)
  obtain ⟨x₀, hx₀⟩ := hRne
  have haJ : a ∈ joinSet ℒ R {a} := ⟨x₀, hx₀, a, rfl, mem_pj_right hP⟩
  rcases hmax _ hJ hRJ hJT with hJR | hJT'
  · exact absurd (hJR ▸ haJ) haR
  have hbJ : b ∈ joinSet ℒ R {a} := hJT' ▸ hb
  obtain ⟨c, hc, a', ha', hbc⟩ := hbJ
  rw [mem_singleton_iff] at ha'
  subst ha'
  by_cases hbc' : b = c
  · exact ⟨c, hbc' ▸ mem_pj_right hP, hc⟩
  · -- `b` lies on the line `ca`, so the line `ab` is the line `ac`
    rw [pj_comm hP] at hbc
    have h := pj_eq_of_mem hP hbc (Ne.symm hab)
    exact ⟨c, by rw [h]; exact mem_pj_right hP, hc⟩

end ProjectiveFaces.Closed
