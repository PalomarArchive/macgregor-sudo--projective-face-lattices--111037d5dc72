module

public import ProjectiveFaces.Supports.Main
public import ProjectiveFaces.Spectral.Main

/-!
# Checks for Theorem 6.1

Non-vacuity: for every allowed `d` the hypotheses of the forward direction hold jointly for an
affine copy of `S₃(D)` with full affine hull, and the forward direction then returns the same
`d`. The converse clause is non-vacuous by `Reverse.model_exists`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Supports

open Set ProjectiveFacesTargets
open scoped ContDiff

/-- An affine copy of a nonempty compact convex set in a finite-dimensional space is nonempty,
compact and convex. -/
theorem affIso_body {N d : ℕ} (h : Allowed 3 d) {K : Set (U N)} (hiso : AffIsoOn K (St 3 d))
    (hKne : K.Nonempty) : K.Nonempty ∧ IsCompact K ∧ Convex ℝ K := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := hiso
  obtain ⟨-, -, -, -, ⟨hSc, hScv, -⟩, -⟩ := Spectral.coneByIdempotents h
  have hK : K = g '' St 3 d := by
    ext x
    refine ⟨fun hx => ⟨f x, hf hx, hgf x hx⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩; exact hg hy
  rw [hK] at hKne ⊢
  exact ⟨hKne, hSc.image (AffineMap.continuous_linear_iff.1 (LinearMap.continuous_of_finiteDimensional g.linear)),
    hScv.affine_image g⟩

/-- Lower the smoothness class of an embedded submanifold. -/
theorem embedded_mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {j j' : WithTop ℕ∞}
    {M : Set X} {m : ℕ} (h : Embedded j M m) (hj : j' ≤ j) : Embedded j' M m :=
  fun p hp => by
    obtain ⟨b, f, hf⟩ := h p hp
    exact ⟨b, f, Graph.GraphAt.mono hf hj⟩

/-- **Non-vacuity of the forward direction.** For each allowed `d`, some body satisfies all
hypotheses of the forward direction of Theorem 6.1 with `m = e = 2d`, and the theorem returns
`d` itself. -/
theorem forward_nonvacuous {d : ℕ} (h : Allowed 3 d) :
    ∃ (N : ℕ) (K : Set (U N)) (c : U N),
      K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ affineSpan ℝ K = ⊤ ∧ c ∈ interior K ∧
      IsCompact (Set.extremePoints ℝ K) ∧ IsConnected (Set.extremePoints ℝ K) ∧
      Embedded 2 (Set.extremePoints ℝ K) (2 * d) ∧ 0 < 2 * d ∧
      (∃ O : Set (U N × U N), IsOpen O ∧ (∀ p ∈ Set.extremePoints ℝ K, (p, p) ∈ O) ∧
        ∀ p ∈ Set.extremePoints ℝ K, ∀ q ∈ Set.extremePoints ℝ K, (p, q) ∈ O → p ≠ q →
          ∃ ε ∈ supportFamily K c, affEval ε p = 0 ∧ affEval ε q = 0) ∧
      IsCompact (supportFamily K c) ∧ Embedded 1 (supportFamily K c) (2 * d) := by
  obtain ⟨N, K, hfull, hiso, c, hc⟩ := Reverse.model_exists h
  obtain ⟨hMc, hMconn, hMe, hEc, -, hEe, hpairs⟩ := Reverse.modelSupports d h N K hfull hiso c hc
  have hKne : K.Nonempty := ⟨c, interior_subset hc⟩
  obtain ⟨-, hKc, hcv⟩ := affIso_body h hiso hKne
  have hd : 0 < d := by unfold Allowed at h; omega
  refine ⟨N, K, c, hKne, hKc, hcv, hfull, hc, hMc, hMconn, embedded_mono hMe ?_, by omega,
    ⟨univ, isOpen_univ, fun _ _ => trivial, fun p hp q hq _ hpq => hpairs p hp q hq hpq⟩,
    hEc, embedded_mono hEe ?_⟩
  · have : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    exact this
  · have : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    exact this

/-- The forward direction applied to the model returns the same `d`. -/
example {d : ℕ} (h : Allowed 3 d) :
    ∃ (N : ℕ) (K : Set (U N)) (d' : ℕ), Allowed 3 d' ∧ AffIsoOn K (St 3 d') ∧ d' = d := by
  obtain ⟨N, K, c, hne, hKc, hcv, hfull, hc, hMc, hMconn, hM, hm, ha, hEc, hE⟩ :=
    forward_nonvacuous h
  obtain ⟨d', hd', hiso', hmd, -⟩ :=
    nearbySupports.1 N K c (2 * d) (2 * d) hne hKc hcv hfull hc hMc hMconn hM hm ha hEc hE
  exact ⟨N, K, d', hd', hiso', by omega⟩

/-- The converse clause is non-vacuous. -/
example : ∃ (N : ℕ) (K : Set (U N)) (c : U N), affineSpan ℝ K = ⊤ ∧ AffIsoOn K (St 3 1) ∧
    c ∈ interior K := by
  obtain ⟨N, K, hfull, hiso, c, hc⟩ := Reverse.model_exists (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  exact ⟨N, K, c, hfull, hiso, hc⟩

end ProjectiveFaces.Supports
