module

public import ProjectiveFaces.SupportIncidence.Main

/-!
# Checks for the proposition on pairwise intersections of zero sets

* Non-vacuity: an affine copy of `S₃(ℝ)` with full affine hull in some `ℝ^N` is compact, convex,
  has an interior point and `N > 0`, so all hypotheses of `commonZeroIff` and
  `commonZeroIff_noIsolated` hold simultaneously, and both sides of the equivalences are true
  (`model_instance`, `model_conditions`).
* Junk check (dimension zero): in `ℝ⁰` the whole space is compact, convex, has full affine hull
  and an interior point, and satisfies (i) and (ii) vacuously, yet it is neither a model nor a
  pyramid (`dim_zero_conditions`, `dim_zero_not_rhs`); so the hypothesis `0 < N` cannot be
  dropped.
-/

@[expose] public section

namespace ProjectiveFaces.SupportIncidence.Checks

open Set Module ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.Pyramid
  ProjectiveFaces.SupportIncidence ProjectiveFaces.Spectral ProjectiveFaces.ModelFaces

theorem affIso_trans {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] {A : Set E} {B : Set F} {C : Set G} (h₁ : AffIsoOn A B)
    (h₂ : AffIsoOn B C) : AffIsoOn A C := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h₁
  obtain ⟨f', g', hf', hg', hgf', hfg'⟩ := h₂
  refine ⟨f'.comp f, g.comp g', hf'.comp hf, hg.comp hg', fun x hx => ?_, fun y hy => ?_⟩
  · simp only [AffineMap.coe_comp, Function.comp_apply]
    rw [hgf' _ (hf hx), hgf x hx]
  · simp only [AffineMap.coe_comp, Function.comp_apply]
    rw [hfg _ (hg' hy), hfg' y hy]

/-- An affine copy of `S₃(ℝ)` satisfying every hypothesis of `commonZeroIff`. -/
theorem model_instance :
    ∃ (N : ℕ) (K : Set (U N)) (c : U N), IsCompact K ∧ Convex ℝ K ∧ affineSpan ℝ K = ⊤ ∧
      0 < N ∧ c ∈ interior K ∧ AffIsoOn K (St 3 1) := by
  obtain ⟨N₀, K₀, hne, hc₀, hcv₀, hiso₀, -⟩ := modelFlats_st31
  obtain ⟨N, K, φ, rfl, hfull, hiso⟩ := Reverse.exists_fullHull hne
  have hKc : IsCompact (φ '' K₀) := hc₀.image (AffineMap.continuous_of_finiteDimensional φ)
  have hcv : Convex ℝ (φ '' K₀) := hcv₀.affine_image φ
  obtain ⟨c, hc⟩ := (Convex.interior_nonempty_iff_affineSpan_eq_top hcv).2 hfull
  have hiso' := affIso_trans hiso hiso₀
  have hA : Allowed 3 1 := Or.inl ⟨by norm_num, Or.inl rfl⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      subst h0
      obtain ⟨p, hp⟩ := hKc.extremePoints_nonempty (hne.image φ)
      obtain ⟨q, -, hqp, -⟩ := model_noIsolated hA hfull hiso' p hp 1 one_pos
      exact hqp (Subsingleton.elim q p)
    · exact h0
  exact ⟨N, _, c, hKc, hcv, hfull, hN, hc, hiso'⟩

/-- On that instance both sides of `commonZeroIff` and of `commonZeroIff_noIsolated` hold. -/
theorem model_conditions :
    ∃ (N : ℕ) (K : Set (U N)) (c : U N), IsCompact K ∧ Convex ℝ K ∧ affineSpan ℝ K = ⊤ ∧
      0 < N ∧ c ∈ interior K ∧ NoIsolatedPoints (K.extremePoints ℝ) ∧
      SharedZeros K c ∧ OneCommonZero K c := by
  obtain ⟨N, K, c, hKc, hcv, hfull, hN, hc, hiso⟩ := model_instance
  have hA : Allowed 3 1 := Or.inl ⟨by norm_num, Or.inl rfl⟩
  have hM := model_noIsolated hA hfull hiso
  exact ⟨N, K, c, hKc, hcv, hfull, hN, hc, hM,
    (commonZeroIff_noIsolated hKc hcv hfull hN hc hM).2 ⟨1, hA, hiso⟩⟩

example : ∃ (N : ℕ) (K : Set (U N)) (c : U N), IsCompact K ∧ Convex ℝ K ∧
    affineSpan ℝ K = ⊤ ∧ 0 < N ∧ c ∈ interior K ∧
    ((SharedZeros K c ∧ OneCommonZero K c) ∧
      ((∃ d, Allowed 3 d ∧ AffIsoOn K (St 3 d)) ∨
        ∃ B a, IsStrictBody B ∧ IsPyramid K B a ∧ UniqueSupports B)) := by
  obtain ⟨N, K, c, hKc, hcv, hfull, hN, hc, hiso⟩ := model_instance
  have hA : Allowed 3 1 := Or.inl ⟨by norm_num, Or.inl rfl⟩
  have hr : (∃ d, Allowed 3 d ∧ AffIsoOn K (St 3 d)) ∨
      ∃ B a, IsStrictBody B ∧ IsPyramid K B a ∧ UniqueSupports B := Or.inl ⟨1, hA, hiso⟩
  exact ⟨N, K, c, hKc, hcv, hfull, hN, hc, (commonZeroIff hKc hcv hfull hN hc).2 hr, hr⟩

/-- In dimension zero the whole space satisfies the hypotheses other than `0 < N`. -/
theorem dim_zero_hyps :
    IsCompact (univ : Set (U 0)) ∧ Convex ℝ (univ : Set (U 0)) ∧
      affineSpan ℝ (univ : Set (U 0)) = ⊤ ∧ (0 : U 0) ∈ interior (univ : Set (U 0)) :=
  ⟨isCompact_univ, convex_univ, AffineSubspace.span_univ ℝ _ _, by simp⟩

/-- In dimension zero (i) and (ii) hold vacuously. -/
theorem dim_zero_conditions :
    SharedZeros (univ : Set (U 0)) 0 ∧ OneCommonZero (univ : Set (U 0)) 0 := by
  have hfam : supportFamily (univ : Set (U 0)) 0 = ∅ := by
    ext e
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨-, -, p, -, q, -, hpq, -⟩
    exact hpq (Subsingleton.elim p q)
  refine ⟨fun p _ q _ hpq => absurd (Subsingleton.elim p q) hpq, fun e he => ?_⟩
  rw [hfam] at he
  exact he.elim

/-- In dimension zero the whole space is neither a model nor a pyramid. -/
theorem dim_zero_not_rhs :
    ¬ ((∃ d, Allowed 3 d ∧ AffIsoOn (univ : Set (U 0)) (St 3 d)) ∨
      ∃ B a, IsStrictBody B ∧ IsPyramid (univ : Set (U 0)) B a ∧ UniqueSupports B) := by
  rintro (⟨d, hd, f, g, -, hg, -, hfg⟩ | ⟨B, a, hB, -, -⟩)
  · have pkg := allowedPackage hd
    have hE : diagUnit 3 0 ∈ Idem 3 d :=
      (diagFrame (ProjectiveFaces.Minors.one_le_of_allowed hd)).1 0
    obtain ⟨P, hP, Q, hQ, hPQ, -, -⟩ := Reverse.two_zeros hd hE
    apply hPQ
    rw [← hfg P (pkg.idem_subset_st hP), ← hfg Q (pkg.idem_subset_st hQ),
      Subsingleton.elim (g P) (g Q)]
  · have h1 := hB.2.2.1
    have h2 := Submodule.finrank_le (vectorSpan ℝ B)
    rw [Module.finrank_fin_fun] at h2
    exact absurd (le_trans h1 h2) (by norm_num)

end ProjectiveFaces.SupportIncidence.Checks
