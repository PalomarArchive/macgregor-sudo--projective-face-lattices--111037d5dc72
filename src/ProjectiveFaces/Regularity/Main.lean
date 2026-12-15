module

public import ProjectiveFaces.Nested.FirstOrder
public import ProjectiveFaces.Nested.Step
public import ProjectiveFaces.LocalSmooth.Main

/-!
# Regularity of solutions of fully nonlinear systems with injective symbol

Lemma 7.3 of the paper: let `V`, `W`, `G` be finite-dimensional real inner product spaces, `Ω ⊆ V` open,
`v : V → W` of class `C²` on `Ω`, and `F : V × (V →L V →L W) → G` smooth on an open set containing the
graph `{(s, D²v s) : s ∈ Ω}`, with `F (s, D²v s) = 0` on `Ω`. If for every `s ∈ Ω` and every nonzero
covector `ξ` the map `c ↦ ∂₂F (s, D²v s) [ξ ⊗ ξ ⊗ c]` is injective, then `v` is smooth on `Ω`.

The proof has two parts. By induction on the order (`Nested.diffBoundAt_one`, `Nested.nestedStep`), the
Hessian satisfies local `L²` bounds `∫_{B(x,r)} ‖δ_h^j D²v‖² ≤ C ‖h‖^(2j)` for every `j ≥ 1`; then
`LocalSmooth.smoothOfLocalDifferences` (Plancherel and Fourier inversion) gives smoothness.
For the injectively elliptic estimate behind the first part see J. Van Schaftingen, *Injective
ellipticity, cancelling operators, and endpoint Gagliardo–Nirenberg–Sobolev inequalities for vector
fields*, Theorem 5.3; the difference-quotient method is L. Nirenberg's (*Remarks on strongly elliptic
partial differential equations*, Comm. Pure Appl. Math. 8 (1955)).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace ProjectiveFaces.Regularity

open ProjectiveFaces.Nested

variable {V W G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Under the hypotheses of the regularity lemma the Hessian satisfies local `L²` bounds on forward
differences of every order. -/
theorem hessian_localDiffBound [MeasurableSpace V] [BorelSpace V]
    {F : V × (V →L[ℝ] V →L[ℝ] W) → G} {v : V → W} {Ω : Set V}
    (hyp : InjectiveEllipticHyp F v Ω) :
    LocalSmooth.LocalDiffBound (fderiv ℝ (fderiv ℝ v)) Ω := by
  rw [localDiffBound_iff]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · obtain rfl : j = 1 := by omega
      exact diffBoundAt_one hyp
    · exact nestedStep hyp hj2 fun i hi hij => ih i hij hi

/-- **Lemma 7.3** (regularity). Let `Ω ⊆ V` be open and `v : V → W` of class `C²` on `Ω`. Let
`F : V × (V →L V →L W) → G` be smooth on an open set `U` containing `(s, D²v s)` for every `s ∈ Ω`,
with `F (s, D²v s) = 0` on `Ω`. Suppose that for every `s ∈ Ω` and nonzero covector `ξ` the map
`c ↦ ∂₂F (s, D²v s) [ξ ⊗ ξ ⊗ c]` is injective, where `∂₂F (s, X) [Y] = DF (s, X) (0, Y)` and
`ξ ⊗ ξ ⊗ c = ξ.smulRight (ξ.smulRight c)`. Then `v` is `C^∞` on `Ω`. -/
theorem injectiveEllipticSmooth {F : V × (V →L[ℝ] V →L[ℝ] W) → G} {v : V → W} {Ω : Set V}
    (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hF : ∃ U : Set (V × (V →L[ℝ] V →L[ℝ] W)), IsOpen U ∧
      (∀ s ∈ Ω, (s, fderiv ℝ (fderiv ℝ v) s) ∈ U) ∧ ContDiffOn ℝ ∞ F U)
    (heq : ∀ s ∈ Ω, F (s, fderiv ℝ (fderiv ℝ v) s) = 0)
    (hsymb : ∀ s ∈ Ω, ∀ ξ : V →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Injective fun c : W => fderiv ℝ F (s, fderiv ℝ (fderiv ℝ v) s)
        (0, ξ.smulRight (ξ.smulRight c))) :
    ContDiffOn ℝ ∞ v Ω := by
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  exact LocalSmooth.smoothOfLocalDifferences hΩ hv
    (hessian_localDiffBound ⟨hΩ, hv, hF, heq, hsymb⟩)

end ProjectiveFaces.Regularity
