module

public import ProjectiveFaces.Minors.Main

/-!
# Checks for the minor identities

Non-vacuity of the hypotheses of the main statements (an allowed model and a nonzero
Hermitian matrix, a trace-one idempotent), and the boundary cases: the zero matrix lies in
`R_n(D)` and satisfies the identities, a negative multiple of a trace-one idempotent satisfies them
without being positive, and the identity matrix of order three does not satisfy them.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Minors.Checks

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors

theorem allowed31 : Allowed 3 1 := Or.inl ⟨by norm_num, Or.inl rfl⟩

theorem allowed38 : Allowed 3 8 := Or.inr ⟨rfl, rfl⟩

theorem e00_idem (h : Allowed n d) : diagUnit n ⟨0, pos_of_allowed h⟩ ∈ Idem n d :=
  (diagFrame (one_le_of_allowed h)).1 _

theorem e00_ne_zero (h : Allowed n d) : diagUnit n ⟨0, pos_of_allowed h⟩ ≠ 0 := by
  intro h0
  have := congrFun (congrFun h0 ⟨0, pos_of_allowed h⟩) ⟨0, pos_of_allowed h⟩
  simp [diagUnit] at this

/-- The hypotheses of `minorIff` are jointly satisfiable, in every allowed model. -/
example (h : Allowed n d) :
    diagUnit n ⟨0, pos_of_allowed h⟩ ∈ rankOne n d ∧
      MinorEqs (diagUnit n ⟨0, pos_of_allowed h⟩) := by
  have hP := e00_idem h
  have hr : diagUnit n ⟨0, pos_of_allowed h⟩ ∈ rankOne n d := ⟨1, _, hP, (one_smul _ _).symm⟩
  exact ⟨hr, (minorIff h hP.1 (e00_ne_zero h)).1 hr⟩

/-- The zero matrix is in `R_n(D)` (junk-free boundary case of `minorIff_all`). -/
example (h : Allowed n d) : (0 : Mat n) ∈ rankOne n d :=
  (minorIff_all h (hermSub n d).zero_mem).2 minors_zero

/-- A negative multiple of a trace-one idempotent satisfies the minor identities but is not
positive: the signed rank-one set is larger than the rank-one cone. -/
example : (-1 : ℝ) • diagUnit 3 0 ∈ rankOne 3 1 ∧ (-1 : ℝ) • diagUnit 3 0 ∉ PosCone 3 1 := by
  refine ⟨⟨-1, _, e00_idem allowed31, rfl⟩, fun hpos => ?_⟩
  have := (tracePos allowed31 hpos).1
  have h1 : htr (diagUnit 3 0) = 1 := (diagFrame (n := 3) (d := 1) le_rfl).1 0 |>.2.2
  rw [htr_smul, h1] at this
  norm_num at this

/-- The identity matrix of order three is not of rank one. -/
example : hone 3 ∉ rankOne 3 1 := by
  intro hr
  have hm := (minorIff_all allowed31 ((diagFrame (d := 1) (n := 3) le_rfl).2.2 ▸
    (hermSub 3 1).sum_mem fun i _ => ((diagFrame (d := 1) (n := 3) le_rfl).1 i).1)).1 hr
  have := hm.1 0 1
  simp [hone, csq, cip_eq] at this

/-- A pivot dyad over `𝕆`: the column `(1, 1, 0)` gives a trace-one idempotent of `Herm 3 8`. -/
example : (htr (dyad ![cone, cone, 0]))⁻¹ • dyad ![cone, cone, 0] ∈ Idem 3 8 :=
  (pivotDyad allowed38 _).2 ⟨![cone, cone, 0], 0, fun _ => mem_coef_eight _, rfl, rfl⟩

/-- `idempotentExtreme` applies to the octonionic model. -/
example : Set.extremePoints ℝ (St 3 8) = Idem 3 8 :=
  (idempotentExtreme allowed38 (e00_idem allowed38)).2.2.2

example : IsCompact (Idem 3 8) := (rankConeClosed allowed38).2.2

end ProjectiveFaces.Minors.Checks
