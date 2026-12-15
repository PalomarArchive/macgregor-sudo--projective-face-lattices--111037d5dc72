module

public import ProjectiveFaces.Rigidity.Main
public import ProjectiveFaces.Symbol.Examples

/-!
# Checks for Theorem 7.1

* Non-vacuity of the model-type hypothesis used by `nullForm` and `patchCover`: the complex model
  `B(x, y) = J(x, y)` on `ℂ²` has model type `ℂ`, and `nullForm` yields its quadric.
* Junk value (dimension zero): in `ℝ⁰` the one-point set has no second fundamental form of type
  `ℂ`, so the dimension count `N = 3d + 2` of `secondForm` is never obtained from a degenerate
  chart.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Rigidity

open ProjectiveFacesTargets ProjectiveFaces.Symbol ProjectiveFaces.SpinBasic ProjectiveFaces.Symbol.Examples

/-- Non-vacuity: the complex model has a nondegenerate quadric through its diagonal values. -/
example : ∃ Q : Herm2 ℂ →L[ℝ] Herm2 ℂ →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧
    (∀ x, (∀ y, Q x y = 0) → x = 0) ∧ ∀ v : ℂ × ℂ, Q (modelB v v) (modelB v v) = 0 :=
  nullForm modelB_isModelType

/-- Junk check in dimension zero: the type hypothesis of `secondForm` fails at the one-point set. -/
example : ¬ SecondFormType ({0} : Set (U 0)) 0 2 := by
  rintro ⟨m, b, f, ⟨A, -, -, -⟩, σ, χ, hσ, hσr, -⟩
  have hm : m = 0 := by
    have := A.toLinearEquiv.finrank_eq
    simp at this
    omega
  subst hm
  have hc : (fun _ : Fin 2 => ((1 : Quaternion ℝ), (0 : Quaternion ℝ))) ∈ Col 2 2 := by
    intro i j hj
    fin_cases j <;> simp_all [coord]
  rw [← hσr] at hc
  obtain ⟨s, hs⟩ := hc
  have hs0 : s = 0 := Subsingleton.elim _ _
  subst hs0
  have h1 := congrFun hs 0
  rw [map_zero] at h1
  have h2 := congrArg (fun z : Coef => z.1.re) h1
  simp at h2

end ProjectiveFaces.Rigidity
