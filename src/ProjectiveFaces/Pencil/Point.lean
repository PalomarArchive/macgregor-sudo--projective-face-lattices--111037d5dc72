module

public import ProjectiveFaces.Pencil.Bridge

/-!
# Proposition 6.3: the pencil of Hessians at one extreme point

Let `K ⊆ ℝ^N` be a compact convex body with affine hull `ℝ^N`, let `p` be an extreme point, and
let `f : ℝ^m → ℝ^b` be the function of a `C²` local graph of the extreme points at `p`, with
`m ≥ 1`. Suppose the pencil of Hessians `e ∘ D²f(0)`, `e` in the dual of `ℝ^b`, satisfies

* (i) every nonzero singular positive semidefinite member has kernel of dimension `k`, and
* (ii) these kernels cover `ℝ^m`.

Then `m = 2k`, `k ∈ {1, 2, 4, 8}`, the first normal space and the pencil have dimension `k + 2`,
`N ≥ 3k + 2` with equality exactly when (iii) `e ↦ e ∘ D²f(0)` is injective, and there are
coordinates `σ : ℝ^m ≅ D²` and `χ : Herm₂(D) ≅ first normal space` in which
`½ D²f(0)(s, s) = χ (J (σ s))`. Under (iii) the first normal space is all of `ℝ^b` and
`f(s) = χ (J (σ s)) + o(‖s‖²)` (`pencilAtPoint`).

Only the local graph is used; the convexity hypotheses are those of the setting.

References: N. H. Kuiper, *Minimal total absolute curvature for immersions*, Invent. Math. 10
(1970), Lemma 5B; A. Hurwitz, *Über die Composition der quadratischen Formen von beliebig vielen
Variablen*, Nachr. Ges. Wiss. Göttingen (1898).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Pencil

open Module ProjectiveFacesTargets ProjectiveFaces.Graph
open scoped _root_.Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A `C²` local graph function is `C²` at `0`. -/
theorem contDiffAt_of_graphAt {M : Set X} {p : X} {m b : ℕ} {f : U m → U b}
    (hf : GraphAt 2 M p m b f) : ContDiffAt ℝ 2 f 0 := by
  obtain ⟨A, Ω, W, h⟩ := hf
  exact IsGraphAt.contDiffAt h h.2.1

/-- The ambient dimension of a local graph is the sum of the tangent and normal dimensions. -/
theorem dim_eq_of_graphAt {N m b : ℕ} {M : Set (U N)} {p : U N} {f : U m → U b} {j : WithTop ℕ∞}
    (hf : GraphAt j M p m b f) : N = m + b := by
  obtain ⟨A, -, -, -⟩ := hf
  have := A.toLinearEquiv.finrank_eq
  rwa [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at this

/-- **Dimension count (Proposition 6.3).** For a `C²` local graph satisfying (i) and (ii) with
kernel dimension `k`, the ambient dimension satisfies `N ≥ 3k + 2`, with equality exactly when
(iii) holds. -/
theorem normalCount {N m b : ℕ} {M : Set (U N)} {p : U N} {f : U m → U b}
    (hf : GraphAt 2 M p m b f) {k : ℕ} (hi : CondI f k) (hii : CondII f) :
    3 * k + 2 ≤ N ∧ (N = 3 * k + 2 ↔ CondIII f) := by
  obtain ⟨⟨hm, -, hW, -⟩, -⟩ := firstNormalForm (contDiffAt_of_graphAt hf) hi hii
  have hN := dim_eq_of_graphAt hf
  have hle : finrank ℝ (firstNormal f) ≤ b := by
    have := Submodule.finrank_le (firstNormal f)
    rwa [Module.finrank_fin_fun] at this
  refine ⟨by omega, ?_⟩
  rw [Jet.condIII_iff]
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    omega
  · intro h
    have : finrank ℝ (firstNormal f) = b := by
      rw [h, finrank_top, Module.finrank_fin_fun]
    omega

set_option linter.unusedVariables false in
/-- **Proposition 6.3.** Let `K ⊆ ℝ^N` be a nonempty compact convex set with affine hull `ℝ^N`,
`p` an extreme point and `f : ℝ^m → ℝ^b`, `m ≥ 1`, the function of a `C²` local graph of the
extreme points at `p`. If the pencil of Hessians `e ∘ D²f(0)` satisfies (i) with kernel
dimension `k` and (ii), then `m = 2k`, `k ∈ {1, 2, 4, 8}`, the first normal space and the pencil
have dimension `k + 2`; `N ≥ 3k + 2` with equality exactly when (iii) holds; there are a linear
injection `σ` of `ℝ^m` onto the columns `Col 2 k` and a linear map `χ`, injective on `Herm 2 k`
with image the first normal space, with `χ (J (σ s)) = ½ D²f(0)(s, s)`; and under (iii) the first
normal space is all of `ℝ^b` and `f(s) - χ (J (σ s)) = o(‖s‖²)`.

The hypotheses on `K`, `p` and `m ≥ 1` are part of the setting and are not needed by the proof. -/
theorem pencilAtPoint {N m b : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (p : U N)
    (hp : p ∈ Set.extremePoints ℝ K) (f : U m → U b)
    (hf : GraphAt 2 (Set.extremePoints ℝ K) p m b f) (hm : 1 ≤ m) (k : ℕ)
    (hi : CondI f k) (hii : CondII f) :
    (m = 2 * k ∧ (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) ∧
      Module.finrank ℝ (firstNormal f) = k + 2 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat f))) = k + 2) ∧
    (3 * k + 2 ≤ N ∧ (N = 3 * k + 2 ↔ CondIII f)) ∧
    ∃ (σ : U m →ₗ[ℝ] (Fin 2 → Coef)) (χ : Mat 2 →ₗ[ℝ] U b),
      Function.Injective σ ∧ Set.range σ = Col 2 k ∧ Set.InjOn χ (Herm 2 k) ∧
      χ '' Herm 2 k = firstNormal f ∧
      (∀ s, χ (Jmap (σ s)) = (1 / 2 : ℝ) • secondDeriv f s s) ∧
      (CondIII f → firstNormal f = ⊤ ∧
        (fun s => f s - χ (Jmap (σ s))) =o[𝓝 0] fun s => ‖s‖ ^ 2) := by
  obtain ⟨H1, σ, χ, hσ, hσr, hχ, hχr, hJ⟩ := firstNormalForm (contDiffAt_of_graphAt hf) hi hii
  refine ⟨H1, normalCount hf hi hii, σ, χ, hσ, hσr, hχ, hχr, hJ, fun h3 => ⟨?_, ?_⟩⟩
  · exact (Jet.condIII_iff f).1 h3
  · simp only [hJ]
    exact Jet.graphTaylor le_rfl hf

end ProjectiveFaces.Pencil
