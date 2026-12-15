module

public import ProjectiveFaces.JoinODE.Linear
public import ProjectiveFaces.JoinODE.Geodesic

/-!
# Non-vacuity checks for the main statements

Each example instantiates every hypothesis of an main statement with a concrete witness.
-/

@[expose] public section

open Set Filter Topology

namespace ProjectiveFaces.JoinODE

/-- `smallEndpoints` applies to the zero connection on the real line, with `k = ∞`. -/
example : ∃ U' : Set ℝ, IsOpen U' ∧ (0 : ℝ) ∈ U' ∧ U' ⊆ univ ∧
    ∀ a ∈ U', ∀ b ∈ U', ∃ γ v : ℝ → ℝ,
      γ 0 = a ∧ γ 1 = b ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ univ ∩ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (v t) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt v ((fun _ => (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (γ t) (v t) (v t)) (Icc 0 1) t) ∧
      (a = b → ∀ t ∈ Icc (0 : ℝ) 1, γ t = a ∧ v t = 0) ∧
      (a ≠ b → v 0 ≠ 0) :=
  smallEndpoints isOpen_univ (k := ⊤) le_top contDiffOn_const (mem_univ 0) univ_mem

/-- `smallEndpoints` with the nonzero quadratic term `Γ(x)(u, w) = u w` on `ℝ` (equation
`γ'' = γ'²`), with `k = 1`, near the point `p = 1` and inside `(0, 2)`. -/
example : True := by
  have := smallEndpoints (E := ℝ) (U := univ) isOpen_univ (k := 1) le_rfl
    (Γ := fun _ => ContinuousLinearMap.mul ℝ ℝ) contDiffOn_const (mem_univ (1 : ℝ))
    (V := Ioo 0 2) (Ioo_mem_nhds (by norm_num) (by norm_num))
  trivial

/-- `mem_of_linear_ode` applies to the system `x' = x` on `ℝ²` and the invariant line `ℝ e₁`. -/
example : True := by
  have := mem_of_linear_ode (E := ℝ × ℝ) (A := fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (x := fun t => (Real.exp t, 0)) (a := 0) (b := 1) (t₀ := 0)
    (Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}) continuousOn_const (fun _ _ y hy => hy)
    (fun t _ => by
      simpa using ((Real.hasDerivAt_exp t).prodMk (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt)
    ⟨le_rfl, zero_le_one⟩ (by simp)
  trivial

/-- `mem_span_of_linear_frame` applies to the rotating frame `(cos t, sin t), (-sin t, cos t)`. -/
example : True := by
  have := mem_span_of_linear_frame (E := ℝ × ℝ) (ι := Fin 2) (a := 0) (b := 1) (t₀ := 0)
    (v := ![fun t => (Real.cos t, Real.sin t), fun t => (-Real.sin t, Real.cos t)])
    (c := ![![fun _ => 0, fun _ => 1], ![fun _ => -1, fun _ => 0]])
    (fun i j => by fin_cases i <;> fin_cases j <;> exact continuousOn_const)
    (fun i t _ => by
      fin_cases i
      · simpa using ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)).hasDerivWithinAt
      · simpa using ((Real.hasDerivAt_sin t).neg.prodMk (Real.hasDerivAt_cos t)).hasDerivWithinAt)
    ⟨le_rfl, zero_le_one⟩
  trivial

end ProjectiveFaces.JoinODE
