module

public import ProjectiveFaces.Connection.Span
public import ProjectiveFaces.JoinODE.Geodesic
public import ProjectiveFaces.Parallel.Shear

/-!
# Chords along a joining geodesic (Lemma 7.6)

Setting: `f : V → W` smooth on an open set `Ω` of a finite-dimensional real space, whose Hessian
`B(s) = D²f(s)` has model type `C` at every point (`Symbol.IsModelType`), with `C` a real
composition algebra of dimension at least two, and a smooth field `G : V → (W →L V)` with
`D³f + Λ_B(G) = 0` on `Ω` (Lemma 7.5, `Parallel.uniqueShear`). The connection
`∇ₓY = ∂ₓY − G B(x, Y)` has geodesics `σ'' = G(σ) B(σ)(σ', σ')`.

`geodesicChords` (Lemma 7.6): around each point of `Ω` there is an open patch any two points `a, b`
of which are joined by such a geodesic, staying in `Ω`, whose chord `f b − f a` modulo the initial
tangent space `Df(a)(V)` is a multiple of `B(a)(x, x)`, `x` the initial velocity; precisely
`f b − f a − Df(a)(b − a) ∈ ℝ · B(a)(x, x)`.

Proof: local two-point existence of geodesics for the smooth Christoffel map
`Γ(s)(x, y) = G(s) B(s)(x, y)` (`JoinODE.smallEndpoints`; Whitehead 1932, Kobayashi–Nomizu I,
Chapter III, Theorem 8.7), then the transport step `Connection.stableSpan` at time one.

`chords` is the form used later: `G` is supplied by Lemma 7.5, and only the chord equation, with a
nonzero initial velocity when `a ≠ b`, is kept.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Chords

open ProjectiveFaces.Parallel ProjectiveFaces.Symbol ProjectiveFaces.SpinBasic
  ProjectiveFaces.Connection ProjectiveFaces.JoinODE Set Module
open scoped ContDiff

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The Christoffel map `Γ(s)(x, y) = G(s)(B(s)(x, y))` of the connection `∇ₓY = ∂ₓY − G B(x, Y)`,
`B = D²f`. -/
def christoffel (f : V → W) (G : V → W →L[ℝ] V) (s : V) : V →L[ℝ] V →L[ℝ] V :=
  (ContinuousLinearMap.compL ℝ V W V (G s)).comp (fderiv ℝ (fderiv ℝ f) s)

@[simp] theorem christoffel_apply (f : V → W) (G : V → W →L[ℝ] V) (s x y : V) :
    christoffel f G s x y = G s (fderiv ℝ (fderiv ℝ f) s x y) := rfl

theorem contDiffOn_christoffel {f : V → W} {Ω : Set V} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {G : V → W →L[ℝ] V} (hG : ContDiffOn ℝ ∞ G Ω) :
    ContDiffOn ℝ ∞ (christoffel f G) Ω := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by simp)
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) Ω := h1.fderiv_of_isOpen hΩ (by simp)
  have h3 : ContDiffOn ℝ ∞ (fun s => ContinuousLinearMap.compL ℝ V W V (G s)) Ω := by
    fun_prop
  exact h3.clm_comp h2

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- **Lemma 7.6** (chords along a joining geodesic). Let `f` be smooth on the open set `Ω` with
Hessian `B(s) = D²f(s)` of model type `C` (`2 ≤ dim C`) at every point, and let `G` be the smooth
field of Lemma 7.5, `D³f + Λ_B(G) = 0` on `Ω`. Around each `s₀ ∈ Ω` there is an open patch
`U ⊆ Ω` such that any `a, b ∈ U` are joined by a geodesic `σ` of the connection
`∇ₓY = ∂ₓY − G B(x, Y)` (velocity `v`, `v' = G(σ) B(σ)(v, v)`) lying in `Ω`, with nonzero initial
velocity when `a ≠ b`, whose chord modulo the initial tangent space is a multiple of
`B(a)(x, x)` for the initial velocity `x = v 0`:
`f b − f a − Df(a)(b − a) ∈ ℝ · B(a)(x, x)`. -/
theorem geodesicChords (hC : 2 ≤ finrank ℝ C) {f : V → W} {Ω : Set V} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω)
    (htype : ∀ s ∈ Ω, IsModelType C (fderiv ℝ (fderiv ℝ f) s))
    {G : V → W →L[ℝ] V} (hG : ContDiffOn ℝ ∞ G Ω)
    (hpar : ∀ s ∈ Ω, ∀ x y z : V, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) s x y z +
      shearB (fderiv ℝ (fderiv ℝ f) s) (G s) x y z = 0)
    {s₀ : V} (hs₀ : s₀ ∈ Ω) :
    ∃ U : Set V, IsOpen U ∧ s₀ ∈ U ∧ U ⊆ Ω ∧
      ∀ a ∈ U, ∀ b ∈ U, ∃ σ v : ℝ → V,
        σ 0 = a ∧ σ 1 = b ∧
        (∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt σ (v t) (Icc 0 1) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v
          (G (σ t) (fderiv ℝ (fderiv ℝ f) (σ t) (v t) (v t))) (Icc 0 1) t) ∧
        (a ≠ b → v 0 ≠ 0) ∧
        f b - f a - fderiv ℝ f a (b - a) ∈ ℝ ∙ fderiv ℝ (fderiv ℝ f) a (v 0) (v 0) := by
  have : Nontrivial C := nontrivial_of_two_le hC
  have hΓ := contDiffOn_christoffel hΩ hf hG
  obtain ⟨U, hUo, hs₀U, hUΩ, hU⟩ :=
    smallEndpoints hΩ (k := ∞) (by exact_mod_cast le_top) hΓ hs₀ Filter.univ_mem
  refine ⟨U, hUo, hs₀U, hUΩ, fun a ha b hb => ?_⟩
  obtain ⟨σ, v, h0, h1, hσΩ, hσ, hv, -, hne⟩ := hU a ha b hb
  have hσΩ' : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω := fun t ht => (hσΩ t ht).1
  have hv' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v
      (G (σ t) (fderiv ℝ (fderiv ℝ f) (σ t) (v t) (v t))) (Icc 0 1) t := fun t ht => hv t ht
  refine ⟨σ, v, h0, h1, hσΩ', hσ, hv', hne, ?_⟩
  have key := stableSpan (C := C) hΩ hf htype hG hpar hσΩ' hσ hv' 1 (by simp)
  rwa [h0, h1] at key

/-- **Lemma 7.6**, the form used for Theorem 7.1. Under the hypotheses of Theorem 7.1 on a reduced
smooth graph (`f` smooth on the open set `Ω`, Hessian of model type `C`, `2 ≤ dim C`), with `G`
from Lemma 7.5: every `s₀ ∈ Ω` has an open patch `U ⊆ Ω` such that for all `a, b ∈ U` there is
`x` (the initial velocity of a joining geodesic, nonzero if `a ≠ b`) with
`f b − f a − Df(a)(b − a) ∈ ℝ · B(a)(x, x)`. -/
theorem chords (hC : 2 ≤ finrank ℝ C) {f : V → W} {Ω : Set V} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω)
    (htype : ∀ s ∈ Ω, IsModelType C (fderiv ℝ (fderiv ℝ f) s)) {s₀ : V} (hs₀ : s₀ ∈ Ω) :
    ∃ U : Set V, IsOpen U ∧ s₀ ∈ U ∧ U ⊆ Ω ∧
      ∀ a ∈ U, ∀ b ∈ U, ∃ x : V, (a ≠ b → x ≠ 0) ∧
        f b - f a - fderiv ℝ f a (b - a) ∈ ℝ ∙ fderiv ℝ (fderiv ℝ f) a x x := by
  obtain ⟨⟨G, hG, hpar⟩, -⟩ := uniqueShear hC hΩ hf htype
  obtain ⟨U, hUo, hs₀U, hUΩ, hU⟩ := geodesicChords hC hΩ hf htype hG hpar hs₀
  refine ⟨U, hUo, hs₀U, hUΩ, fun a ha b hb => ?_⟩
  obtain ⟨σ, v, -, -, -, -, -, hne, hmem⟩ := hU a ha b hb
  exact ⟨v 0, hne, hmem⟩

end ProjectiveFaces.Chords
