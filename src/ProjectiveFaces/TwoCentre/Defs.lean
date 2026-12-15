module

public import ProjectiveFaces.Canonical
public import ProjectiveFaces.Minors.Basic

/-!
# Patches for the two-centre lemma

Hypotheses of the paper's Lemma 6.5 in the coordinates of `ProjectiveFacesTargets`. The ambient
space is `ℝ^N`, the lifted space is `V = ℝ × ℝ^N` and a point `x` lifts to `(1, x)`.

* `NullAt M P q`: in some `C¹` local graph of `M` at `q`, with chart `A : ℝ^N ≃ ℝ^m × ℝ^b`,
  some nondegenerate symmetric bilinear form on `ℝ^b` vanishes on the normal coordinates
  `(A (x - q))₂` of all points `x ∈ P`. The normal coordinate is the quotient map
  `V → V / T̂_q` (lifted tangent space `T̂_q = ℝ(1, q) ⊕ T_q M`) evaluated on `(1, x)`, so this is
  the paper's "some nondegenerate quadratic form on `V / T̂_q` vanishes on the image of `P`".
* `CentreChart M p d`: a `C²` local graph `f` of `M` at `p` whose tangent coordinates are
  identified with `D²` (`σ`) and whose normal coordinates with `Herm₂(D)` (`χ`, onto) so that
  `½ D²f(0)(s, s) = χ(J(σ s))`; in the paper's coordinates `(w, s, H)` this is
  `f(s) = J(s) + o(|s|²)`.
* `IsPatch M P d`: `P` is a relatively open subset of `M`; every nonempty relatively open subset
  of `P` affinely spans `ℝ^N` (equivalently, its lift spans `V`); and some `p ∈ P` has a
  `CentreChart` with `NullAt M P q` for all `q ∈ M` near `p`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.TwoCentre

open ProjectiveFacesTargets ProjectiveFaces.Minors Topology

/-- Some `C¹` local graph of `M` at `q` carries a nondegenerate symmetric bilinear form on its
normal coordinates vanishing on the normal coordinates of every point of `P`. -/
def NullAt {N : ℕ} (M P : Set (U N)) (q : U N) : Prop :=
  ∃ (m b : ℕ) (A : U N ≃L[ℝ] U m × U b) (Ω : Set (U m)) (f : U m → U b) (W : Set (U N)),
    IsGraphAt 1 M q A Ω f W ∧ ∃ Q : U b →L[ℝ] U b →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧
      (∀ x, (∀ y, Q x y = 0) → x = 0) ∧ ∀ x ∈ P, Q (A (x - q)).2 (A (x - q)).2 = 0

/-- A `C²` local graph of `M` at `p` with leading term `J`: linear coordinates `σ` of the tangent
coordinates onto `D²` and `χ` of `Herm₂(D)` onto the normal coordinates with
`χ(J(σ s)) = ½ D²f(0)(s, s)`. -/
def CentreChart {N : ℕ} (M : Set (U N)) (p : U N) (d : ℕ) : Prop :=
  ∃ (m b : ℕ) (f : U m → U b), GraphAt 2 M p m b f ∧
    ∃ (σ : U m →ₗ[ℝ] (Fin 2 → Coef)) (χ : Mat 2 →ₗ[ℝ] U b),
      Function.Injective σ ∧ Set.range σ = Col 2 d ∧ Set.InjOn χ (Herm 2 d) ∧
      χ '' Herm 2 d = Set.univ ∧ ∀ s, χ (Jmap (σ s)) = (1 / 2 : ℝ) • secondDeriv f s s

/-- A patch of the paper's Lemma 6.5: a relatively open subset `P` of `M`, each of whose
nonempty relatively open subsets affinely spans `ℝ^N`, with a centre `p ∈ P` carrying a
`CentreChart` such that `NullAt M P q` holds for every `q ∈ M` near `p`. -/
def IsPatch {N : ℕ} (M P : Set (U N)) (d : ℕ) : Prop :=
  (∃ O : Set (U N), IsOpen O ∧ P = O ∩ M) ∧
    (∀ O : Set (U N), IsOpen O → (O ∩ P).Nonempty → affineSpan ℝ (O ∩ P) = ⊤) ∧
    ∃ p ∈ P, CentreChart M p d ∧ ∀ᶠ q in 𝓝[M] p, NullAt M P q

end ProjectiveFaces.TwoCentre
