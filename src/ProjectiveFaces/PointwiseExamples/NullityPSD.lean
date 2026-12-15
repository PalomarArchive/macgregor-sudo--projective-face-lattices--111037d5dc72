module

public import ProjectiveFaces.PointwiseExamples.NullityChart
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Example 8.3: the body is `St₄(ℝ)`

The convex hull of the `vvᵀ`, `|v| = 1`, is the set of positive semidefinite symmetric matrices
of trace one (spectral theorem), in the coordinates of `symOfCoord`.
-/

@[expose] public section

noncomputable section

open ProjectiveFacesTargets
open scoped Matrix

namespace ProjectiveFaces.PointwiseExamples

theorem symOfCoord_rankOne {v : U 4} (hv : v ∈ unitSphere 4) :
    symOfCoord (rankOneMap v) = Matrix.vecMulVec v v := by
  simp only [unitSphere, Set.mem_ofPred_eq, Fin.sum_univ_four] at hv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symOfCoord, rankOneMap, Matrix.vecMulVec] <;>
    nlinarith

theorem convex_psd : Convex ℝ {x : U 9 | (symOfCoord x).PosSemidef} := by
  intro x hx y hy a b ha hb hab
  have e : symOfCoord (a • x + b • y) = a • symOfCoord x + b • symOfCoord y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symOfCoord] <;>
      first | linear_combination (-1 : ℝ) * hab | ring
  show (symOfCoord (a • x + b • y)).PosSemidef
  rw [e]
  exact (hx.smul ha).add (hy.smul hb)

/-- The coordinates of `x` are entries of `symOfCoord x`. -/
theorem coord_entry (x : U 9) : x = ![symOfCoord x 0 1, symOfCoord x 0 2, symOfCoord x 0 3,
    symOfCoord x 1 1, symOfCoord x 1 2, symOfCoord x 1 3, symOfCoord x 2 2, symOfCoord x 2 3,
    symOfCoord x 3 3] := by
  funext i; fin_cases i <;> rfl

/-- **`St₄(ℝ)`.** The body of Example 8.3 is the set of points whose symmetric matrix of trace
one is positive semidefinite. -/
theorem nullityBody_eq_psd : nullityBody = {x | (symOfCoord x).PosSemidef} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ convex_psd
    rintro _ ⟨v, hv, rfl⟩
    show (symOfCoord (rankOneMap v)).PosSemidef
    rw [symOfCoord_rankOne hv]
    simpa using Matrix.posSemidef_vecMulVec_self_star v
  · intro x hx
    set X := symOfCoord x
    have hX : X.IsHermitian := hx.1
    set Um : Matrix (Fin 4) (Fin 4) ℝ := (hX.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
    set ev := hX.eigenvalues
    have hent : ∀ i j, X i j = ∑ k, ev k * (Um i k * Um j k) := by
      intro i j
      conv_lhs => rw [hX.spectral_theorem]
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply, Um, ev]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hcol : ∀ k, ∑ i, Um i k ^ 2 = 1 := by
      intro k
      have h := Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
      have := congrFun (congrFun h k) k
      simpa [Matrix.mul_apply, sq, Um] using this
    have htr : ∑ k, ev k = 1 := by
      have := hX.trace_eq_sum_eigenvalues
      have h1 : X.trace = 1 := by
        simp [X, symOfCoord, Matrix.trace, Fin.sum_univ_four]; ring
      rw [h1] at this
      simpa [ev] using this.symm
    have hmem : ∀ k, rankOneMap (fun i => Um i k) ∈ rankOneMap '' unitSphere 4 :=
      fun k => ⟨_, by simpa [unitSphere] using hcol k, rfl⟩
    have hsum : x = ∑ k, ev k • rankOneMap (fun i => Um i k) := by
      rw [coord_entry x]
      funext a
      fin_cases a <;> simp [Finset.sum_apply, rankOneMap, sq] <;>
        first | exact hent _ _ | exact (hent _ _).trans (Finset.sum_congr rfl fun k _ => by ring)
    rw [hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => hx.eigenvalues_nonneg k)
      (by simpa using htr) fun k _ => subset_convexHull ℝ _ (hmem k)

end ProjectiveFaces.PointwiseExamples
