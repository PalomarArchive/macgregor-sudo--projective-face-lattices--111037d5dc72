module

public import ProjectiveFaces.Canonical.Local
public import Mathlib.Algebra.Order.Star.Real

/-!
# Checks of the definitions of `ProjectiveFaces.Canonical`

Small facts showing that the definitions of `ProjectiveFaces.Canonical` mean what their
documentation says, together with the checks of degenerate values (empty sets, dimension zero, sizes
outside the allowed list).
-/

@[expose] public section
noncomputable section
namespace ProjectiveFacesTargets

/-! ### Affine dimension -/

/-- The empty set has affine dimension zero (a junk value; every statement assumes nonempty). -/
theorem adim_empty (N : ℕ) : adim (∅ : Set (U N)) = 0 := by
  simp [adim, vectorSpan_empty]

/-- A point has affine dimension zero. -/
theorem adim_singleton {N : ℕ} (x : U N) : adim ({x} : Set (U N)) = 0 := by
  simp [adim, vectorSpan_singleton]

/-- The whole space `ℝ^N` has affine dimension `N`. -/
theorem adim_univ (N : ℕ) : adim (Set.univ : Set (U N)) = N := by
  have : vectorSpan ℝ (Set.univ : Set (U N)) = ⊤ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_univ (0 : U N))]
    refine eq_top_iff.2 fun v _ => Submodule.subset_span ⟨v, Set.mem_univ _, by simp⟩
  rw [adim, this, finrank_top]
  simp

/-! ### Faces -/

theorem isFace_empty {N : ℕ} (K : Set (U N)) : IsFace K ∅ :=
  ⟨convex_empty, Set.empty_subset _, fun _ _ _ _ _ hx _ => hx.elim⟩

theorem isFace_self {N : ℕ} {K : Set (U N)} (hK : Convex ℝ K) : IsFace K K :=
  ⟨hK, IsExtreme.refl ℝ K⟩

/-- Every face of a segment is empty, an endpoint, or the whole segment. -/
theorem isFace_segment_cases {N : ℕ} {a b : U N} {F : Set (U N)}
    (hF : IsFace (segment ℝ a b) F) :
    F = ∅ ∨ F = {a} ∨ F = {b} ∨ F = segment ℝ a b := by
  obtain ⟨hconv, hsub, hext⟩ := hF
  -- if `F` contains both endpoints it is the whole segment
  have both : a ∈ F → b ∈ F → F = segment ℝ a b := fun ha hb =>
    le_antisymm hsub (hconv.segment_subset ha hb)
  -- a point of the open segment forces both endpoints
  have opn : ∀ z ∈ F, z ∈ openSegment ℝ a b → F = segment ℝ a b := fun z hz hzo =>
    both (hext (left_mem_segment ℝ a b) (right_mem_segment ℝ a b) hz hzo)
      (hext (right_mem_segment ℝ a b) (left_mem_segment ℝ a b) hz
        (openSegment_symm ℝ a b ▸ hzo))
  have ends : ∀ z ∈ F, z ∉ openSegment ℝ a b → z = a ∨ z = b := by
    intro z hz hzo
    have := hsub hz
    rw [← insert_endpoints_openSegment] at this
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hzo
  rcases F.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  by_cases hxo : x ∈ openSegment ℝ a b
  · exact Or.inr (Or.inr (Or.inr (opn x hx hxo)))
  by_cases hsing : F = {x}
  · rcases ends x hx hxo with rfl | rfl
    · exact Or.inr (Or.inl hsing)
    · exact Or.inr (Or.inr (Or.inl hsing))
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ F, y ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hsing (Set.eq_singleton_iff_unique_mem.2 ⟨hx, hcon⟩)
  by_cases hyo : y ∈ openSegment ℝ a b
  · exact Or.inr (Or.inr (Or.inr (opn y hy hyo)))
  right; right; right
  rcases ends x hx hxo with rfl | rfl <;> rcases ends y hy hyo with rfl | rfl
  · exact absurd rfl hyx
  · exact both hx hy
  · exact both hy hx
  · exact absurd rfl hyx

/-- An endpoint of a segment with distinct ends is a face. -/
theorem isFace_segment_left {N : ℕ} {a b : U N} (hab : a ≠ b) :
    IsFace (segment ℝ a b) {a} := by
  refine ⟨convex_singleton a, Set.singleton_subset_iff.2 (left_mem_segment ℝ a b), ?_⟩
  rintro x₁ hx₁ x₂ hx₂ z rfl hz
  rw [segment_eq_image'] at hx₁ hx₂
  obtain ⟨s, ⟨hs0, -⟩, rfl⟩ := hx₁
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hx₂
  obtain ⟨μ, ν, hμ, hν, hμν, hz⟩ := hz
  have hba : b - z ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  -- `μ s + ν t = 0` with all terms nonnegative and `μ, ν > 0`
  have key : (μ * s + ν * t) • (b - z) = 0 := by
    have : μ • (z + s • (b - z)) + ν • (z + t • (b - z)) = z := hz
    rw [smul_add, smul_add, smul_smul, smul_smul] at this
    have h2 : (μ + ν) • z = z := by rw [hμν, one_smul]
    rw [add_smul]
    rw [add_smul] at h2
    linear_combination (norm := module) this - h2
  rcases smul_eq_zero.1 key with h | h
  · have hs : s = 0 := by nlinarith [mul_nonneg hμ.le hs0, mul_nonneg hν.le ht0]
    have ht : t = 0 := by nlinarith [mul_nonneg hμ.le hs0, mul_nonneg hν.le ht0]
    subst hs ht
    simp
  · exact absurd h hba

/-- The face lattice of a segment with distinct ends has exactly the four members
`∅`, `{a}`, `{b}` and the segment. -/
theorem isFace_segment_iff {N : ℕ} {a b : U N} (hab : a ≠ b) (F : Set (U N)) :
    IsFace (segment ℝ a b) F ↔ F = ∅ ∨ F = {a} ∨ F = {b} ∨ F = segment ℝ a b := by
  refine ⟨isFace_segment_cases, ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact isFace_empty _
  · exact isFace_segment_left hab
  · rw [segment_symm]; exact isFace_segment_left (Ne.symm hab)
  · exact isFace_self (convex_segment a b)

/-- The four faces of a segment are distinct. -/
theorem segment_faces_distinct {N : ℕ} {a b : U N} (hab : a ≠ b) :
    (∅ : Set (U N)) ≠ {a} ∧ (∅ : Set (U N)) ≠ {b} ∧ (∅ : Set (U N)) ≠ segment ℝ a b ∧
    ({a} : Set (U N)) ≠ {b} ∧ ({a} : Set (U N)) ≠ segment ℝ a b ∧
    ({b} : Set (U N)) ≠ segment ℝ a b := by
  refine ⟨(Set.singleton_nonempty a).ne_empty.symm, (Set.singleton_nonempty b).ne_empty.symm,
    (Set.nonempty_of_mem (left_mem_segment ℝ a b)).ne_empty.symm, ?_, ?_, ?_⟩
  · simpa using hab
  · intro h
    have : b ∈ ({a} : Set (U N)) := h ▸ right_mem_segment ℝ a b
    exact hab (Set.mem_singleton_iff.1 this).symm
  · intro h
    have : a ∈ ({b} : Set (U N)) := h ▸ left_mem_segment ℝ a b
    exact hab (Set.mem_singleton_iff.1 this)

/-! ### Coefficients and models -/

/-- On quaternions (second component zero) the product is the quaternion product. -/
theorem cmul_quaternion (a c : Quaternion ℝ) : cmul (a, 0) (c, 0) = (a * c, 0) := by
  simp [cmul]

theorem cconj_cconj (x : Coef) : cconj (cconj x) = x := by
  simp [cconj]

/-- All coefficients have dimension at most eight. -/
theorem coef_eight : coef 8 = Set.univ := by
  ext x
  simp only [coef, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro i hi
  exact absurd i.isLt (by omega)

example : Allowed 3 8 := Or.inr ⟨rfl, rfl⟩
example : Allowed 5 4 := Or.inl ⟨by norm_num, by norm_num⟩
/-- No octonionic model of order four. -/
example : ¬ Allowed 4 8 := by simp [Allowed]
/-- No model of order zero. -/
example : ¬ Allowed 0 1 := by simp [Allowed]
/-- Only the sizes `1, 2, 4, 8` occur. -/
example : ¬ Allowed 3 3 := by simp [Allowed]

/-- The unit coefficient. -/
def cone : Coef := (1, 0)

/-- `S₁(ℝ)` is a single point: the matrix `(1)`. -/
theorem St_one_one : St 1 1 = {fun _ _ => cone} := by
  ext A
  simp only [St, PosCone, Herm, htr, coef, Set.mem_ofPred_eq, Fin.sum_univ_one]
  constructor
  · rintro ⟨⟨⟨hc, -⟩, -⟩, htr1⟩
    have h := hc 0 0
    funext i j
    fin_cases i; fin_cases j
    simp only [cone]
    have h1 := h 1 (by simp); have h2 := h 2 (by simp); have h3 := h 3 (by simp)
    have h4 := h 4 (by simp); have h5 := h 5 (by simp); have h6 := h 6 (by simp)
    have h7 := h 7 (by simp)
    simp [coord] at h1 h2 h3 h4 h5 h6 h7
    refine Prod.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Quaternion.ext _ _ ?_ ?_ ?_ ?_) <;>
      simp_all
  · rintro rfl
    refine ⟨⟨⟨fun i j k hk => ?_, fun i j => ?_⟩, ?_⟩, by simp [cone]⟩
    · fin_cases k <;> simp_all [coord, cone]
    · fin_cases i; fin_cases j; ext <;> simp [cone, cconj]
    · simp only [show (1 : ℕ) ≠ 8 by norm_num, ite_false]
      intro ξ hξ
      have h := hξ 0
      simp only [quadForm, Fin.sum_univ_one, cmul, cconj, cone]
      have h1 := h 1 (by simp); have h2 := h 2 (by simp); have h3 := h 3 (by simp)
      have h4 := h 4 (by simp); have h5 := h 5 (by simp); have h6 := h 6 (by simp)
      have h7 := h 7 (by simp)
      simp [coord] at h1 h2 h3 h4 h5 h6 h7
      simp [h1, h2, h3, h4, h5, h6, h7]
      nlinarith [sq_nonneg (ξ 0).1.re]

/-- The real symmetric matrix unit `E₁₁` is a trace-one idempotent of order three. -/
theorem E11_mem_Idem : (fun i j : Fin 3 => if i = 0 ∧ j = 0 then cone else 0) ∈ Idem 3 1 := by
  refine ⟨⟨fun i j k hk => ?_, fun i j => ?_⟩, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [coord, cone]
  · fin_cases i <;> fin_cases j <;> simp [cone, cconj] <;> rfl
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [jprod, mmul, cmul, cone, Fin.sum_univ_three]
    rw [← add_smul]; norm_num
  · simp [htr, cone, Fin.sum_univ_three]

/-! ### Incidence -/

theorem isFlat_empty {P : Type} (ℒ : Set (Set P)) : IsFlat ℒ ∅ := by
  intro a ha; exact ha.elim

theorem isFlat_univ {P : Type} (ℒ : Set (Set P)) : IsFlat ℒ Set.univ := by
  intro _ _ _ _ _ _ _ _ _ x _; trivial

theorem isFlat_singleton {P : Type} (ℒ : Set (Set P)) (a : P) : IsFlat ℒ {a} := by
  intro x hx y hy hxy
  rw [Set.mem_singleton_iff] at hx hy
  exact absurd (hx.trans hy.symm) hxy

/-- The lineality set of the whole space is everything. -/
theorem lineality_univ (N : ℕ) : lineality (Set.univ : Set (U N)) = Set.univ := by
  ext v; simp [lineality]

/-- The lineality set of a point is the zero vector. -/
theorem lineality_singleton {N : ℕ} (x : U N) : lineality ({x} : Set (U N)) = {0} := by
  ext v
  simp only [lineality, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
  constructor
  · intro h
    have := h 1
    simpa using this
  · rintro rfl t; simp

/-- A point is the free join of the one-element family consisting of itself, and is a factor
of the first kind; this witnesses the right side of the modularity criterion. -/
theorem freeJoin_point {N : ℕ} (x : U N) :
    FreeJoin ({x} : Set (U N)) (fun _ : Fin 1 => {x}) ∧ FactorKind ({x} : Set (U N)) := by
  refine ⟨⟨?_, iSupIndep_subsingleton _, ?_⟩, Or.inl ⟨x, rfl⟩⟩
  · simp [convexHull_singleton]
  · simp

/-! ### Local definitions -/

/-- `J(1, 0)` is the matrix unit `E₁₁`. -/
theorem Jmap_e1 : Jmap ![cone, 0] = fun i j => if i = 0 ∧ j = 0 then cone else 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [Jmap, cmul, cconj, cone]

/-- The matrix `diag(1, 0)` is nonzero, positive semidefinite and singular. -/
theorem singularPSD_diag : SingularPSD (Matrix.diagonal ![(1 : ℝ), 0]) := by
  refine ⟨?_, Matrix.PosSemidef.diagonal ?_, (![0, 1] : U 2), ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · intro i; fin_cases i <;> simp
  · intro h; have := congrFun h 1; simp at this
  · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Condition (ii) fails in dimension zero, since there is no nonzero `0 × 0` matrix. This is
why the pointwise statements assume `m ≥ 1`. -/
theorem not_condII_zero {b : ℕ} (f : U 0 → U b) : ¬ CondII f := by
  intro h
  obtain ⟨Q, -, hQ, -⟩ := h 0
  exact hQ.1 (Subsingleton.elim _ _)

/-- An evaluation example: the affine function `1 - x₀` on `ℝ¹`. -/
example : affEval ((1 : ℝ), (fun _ => -1 : U 1)) (fun _ => 1) = 0 := by
  simp [affEval]

end ProjectiveFacesTargets
