module

public import ProjectiveFaces.Parallel.Shear
public import ProjectiveFaces.SpinBasic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Gauss formulas and the curvature identity for the sheared normal complement

Setting. `f : V → W` is smooth on an open set `Ω` of a finite-dimensional real space `V`; its graph
`X(s) = (s, f(s))` is a submanifold of `V × W` with tangent map `ι(s) x = (x, Df(s) x)`
(`tangentLift`) and second fundamental form `B(s) = D²f(s)`. A smooth `G : Ω → L(W, V)` defines the
lift of normal vectors `ȷ(s) n = (0, n) + ι(s)(G(s) n)` (`normalLift`), hence a complement of the
tangent space. Splitting ambient derivatives along `ι` and `ȷ` gives the Gauss and Weingarten
formulas

`∂ₓ(ι Y) = ι(∇ₓY) + ȷ B(x, Y)`, `∇ₓY = ∂ₓY − G B(x, Y)`,
`∂ₓ(ȷ n) = ι(Sₙ x) + ȷ(∇⊥ₓ n)`, `∇⊥ₓ n = ∂ₓ n + B(x, G n)`,

with `Sₙ x = (∂ₓG) n − G B(x, G n)` (`shapeOp`); these are `gauss_tangent` and `gauss_normal`
for constant `Y` and `n`. The covariant derivative of `B` is `D³f + Λ_B(G)`, with `Λ_B(G)` the
symmetric tensor `Parallel.shearB`; Lemma 7.5 of the paper (`Parallel.uniqueShear`) chooses `G` so
that it vanishes.

`gauss`: if `D³f + Λ_B(G) = 0` on `Ω`, then for `n = B(x, x)` every value `B(y, Sₙ x)` lies in the
image of `B(x, ·)`. This is the curvature identity of the paper's proof of Lemma 7.6 (the Ricci
equation `R⊥ n = B(y, Sₙ x) − B(x, Sₙ y)` combined with `2B(x, R x) = R⊥ n`), obtained here by
differentiating `D³f + Λ_B(G) = 0` once more and using the symmetry of the fourth derivative
(H. A. Schwarz, *Ueber ein vollständiges System von einander unabhängiger Voraussetzungen zum
Beweise des Satzes ∂/∂y(∂f/∂x) = ∂/∂x(∂f/∂y)*, 1873; Mathlib's `ContDiffAt.isSymmSndFDerivAt`).
In model coordinates (`gauss_plane`) it says that `Sₙ x` lies in the plane `Σₙ = ker n♯` of
Lemma 6.4.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Connection

open ProjectiveFaces.Parallel ProjectiveFaces.Symbol ProjectiveFaces.SpinBasic Filter Topology
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The algebraic core of the curvature identity. `B` is a symmetric bilinear map, `P = D³f`,
`Q = D⁴f` (symmetric in its first two arguments), `G` the correction and `G'` its derivative;
`hI` is `D³f + Λ_B(G) = 0` and `hII` its derivative. Then `B(y, G'ₓ n − G B(x, G n))` lies in
the image of `B(x, ·)` for `n = B(x, x)`. -/
theorem gauss_alg {B : V →L[ℝ] V →L[ℝ] W} {P : V →L[ℝ] V →L[ℝ] V →L[ℝ] W}
    {Q : V → V → V → V → W} {G : W →L[ℝ] V} {G' : V →L[ℝ] W →L[ℝ] V}
    (symB : ∀ a b, B a b = B b a) (symQ : ∀ y a b c, Q y a b c = Q a y b c)
    (hI : ∀ a b c, P a b c + shearB B G a b c = 0)
    (hII : ∀ y a b c, Q y a b c
      + (P y a (G (B b c)) + B a (G' y (B b c)) + B a (G (P y b c)))
      + (P y b (G (B c a)) + B b (G' y (B c a)) + B b (G (P y c a)))
      + (P y c (G (B a b)) + B c (G' y (B a b)) + B c (G (P y a b))) = 0)
    (x y : V) : ∃ w, B y (G' x (B x x) - G (B x (G (B x x)))) = B x w := by
  set R : Submodule ℝ W := LinearMap.range (B x : V →ₗ[ℝ] W) with hR
  set π := R.mkQ
  have hπ : ∀ w, π (B x w) = 0 := fun w =>
    (Submodule.Quotient.mk_eq_zero R).2 ⟨w, rfl⟩
  have hP : ∀ a b c, P a b c = -shearB B G a b c := fun a b c => eq_neg_of_add_eq_zero_left (hI a b c)
  suffices h : π (B y (G' x (B x x) - G (B x (G (B x x))))) = 0 by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero R).1 h
    exact ⟨w, hw.symm⟩
  have h1 := hII x y x x
  have h2 := hII y x x x
  have hQ : Q x y x x = Q y x x x := by rw [symQ]
  have h3 : π (Q x y x x + (P x y (G (B x x)) + B y (G' x (B x x)) + B y (G (P x x x)))
      + (P x x (G (B x y)) + B x (G' x (B x y)) + B x (G (P x x y)))
      + (P x x (G (B y x)) + B x (G' x (B y x)) + B x (G (P x y x))))
      - π (Q y x x x + (P y x (G (B x x)) + B x (G' y (B x x)) + B x (G (P y x x)))
      + (P y x (G (B x x)) + B x (G' y (B x x)) + B x (G (P y x x)))
      + (P y x (G (B x x)) + B x (G' y (B x x)) + B x (G (P y x x)))) = 0 := by
    rw [h1, h2, sub_self]
  rw [hQ] at h3
  simp only [hP, shearB, map_add, map_sub, map_neg, hπ, add_zero, zero_add, neg_zero] at h3 ⊢
  simp only [symB y x] at h3
  simp only [symB (G (B x x)) (G (B x y))] at h3
  simp only [symB (G (B x x)) x] at h3 ⊢
  refine Eq.trans ?_ h3
  abel

/-- The tangent map of the graph: `ι(s) x = (x, Df(s) x)`. -/
def tangentLift (f : V → W) (s x : V) : V × W := (x, fderiv ℝ f s x)

/-- The lift of a normal vector by the correction `G`: `ȷ(s) n = (0, n) + ι(s)(G(s) n)`. -/
def normalLift (f : V → W) (G : V → W →L[ℝ] V) (s : V) (n : W) : V × W :=
  ((0 : V), n) + tangentLift f s (G s n)

/-- The shape operator of the lifted normal complement:
`Sₙ x = (∂ₓG) n − G B(x, G n)` with `B = D²f`. -/
def shapeOp (f : V → W) (G : V → W →L[ℝ] V) (s : V) (n : W) (x : V) : V :=
  fderiv ℝ G s x n - G s (fderiv ℝ (fderiv ℝ f) s x (G s n))

/-- Gauss formula (first line of the paper's display defining the connections after
Lemma 7.5), for a constant tangent vector `Y`:
`∂ₓ(ι Y) = ι(∇ₓ Y) + ȷ B(x, Y)` with `∇ₓ Y = −G B(x, Y)`. -/
theorem gauss_tangent {f : V → W} {s : V} (hf : DifferentiableAt ℝ (fderiv ℝ f) s)
    (G : V → W →L[ℝ] V) (x Y : V) :
    fderiv ℝ (fun s' => tangentLift f s' Y) s x =
      tangentLift f s (-G s (fderiv ℝ (fderiv ℝ f) s x Y)) +
        normalLift f G s (fderiv ℝ (fderiv ℝ f) s x Y) := by
  change fderiv ℝ (fun s' => (Y, fderiv ℝ f s' Y)) s x = _
  rw [((hasFDerivAt_const Y s).prodMk (hf.hasFDerivAt.clm_apply (hasFDerivAt_const Y s))).fderiv]
  ext <;> simp [tangentLift, normalLift]

/-- Weingarten formula (second line of the paper's display defining the connections after
Lemma 7.5), for a constant normal vector `n`:
`∂ₓ(ȷ n) = ι(Sₙ x) + ȷ(∇⊥ₓ n)` with `∇⊥ₓ n = B(x, G n)`. -/
theorem gauss_normal {f : V → W} {G : V → W →L[ℝ] V} {s : V}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) s) (hG : DifferentiableAt ℝ G s) (x : V) (n : W) :
    fderiv ℝ (fun s' => normalLift f G s' n) s x =
      tangentLift f s (shapeOp f G s n x) +
        normalLift f G s (fderiv ℝ (fderiv ℝ f) s x (G s n)) := by
  change fderiv ℝ (fun s' => ((0 : V), n) + (G s' n, fderiv ℝ f s' (G s' n))) s x = _
  have hGn := hG.hasFDerivAt.clm_apply (hasFDerivAt_const n s)
  rw [((hGn.prodMk (hf.hasFDerivAt.clm_apply hGn)).const_add ((0 : V), n)).fderiv]
  ext <;> simp [tangentLift, normalLift, shapeOp]

/-- **Curvature identity** (paper, proof of Lemma 7.6, first paragraph). If `G` makes the second
fundamental form parallel, `D³f + Λ_B(G) = 0` on `Ω`, then at every point of `Ω`, for
`n = B(x, x)` and every `y`, `B(y, Sₙ x)` lies in the image of `B(x, ·)`. -/
theorem gauss {f : V → W} {Ω : Set V} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    {G : V → W →L[ℝ] V} (hG : ContDiffOn ℝ ∞ G Ω)
    (hpar : ∀ s ∈ Ω, ∀ x y z : V, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) s x y z +
      shearB (fderiv ℝ (fderiv ℝ f) s) (G s) x y z = 0)
    {s : V} (hs : s ∈ Ω) (x y : V) :
    ∃ w : V, fderiv ℝ (fderiv ℝ f) s y (shapeOp f G s (fderiv ℝ (fderiv ℝ f) s x x) x) =
      fderiv ℝ (fderiv ℝ f) s x w := by
  have hn : ∀ s ∈ Ω, Ω ∈ 𝓝 s := fun s hs => hΩ.mem_nhds hs
  have hf1 : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by simp)
  have hf2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) Ω := hf1.fderiv_of_isOpen hΩ (by simp)
  set B := fderiv ℝ (fderiv ℝ f) with hBdef
  have dBat : ∀ s ∈ Ω, HasFDerivAt B (fderiv ℝ B s) s := fun s hs =>
    ((hf2.contDiffAt (hn s hs)).differentiableAt (by simp)).hasFDerivAt
  have dB := dBat s hs
  have dG : HasFDerivAt G (fderiv ℝ G s) s :=
    ((hG.contDiffAt (hn s hs)).differentiableAt (by simp)).hasFDerivAt
  have symB : ∀ a b, B s a b = B s b a := fun a b =>
    ((hf.contDiffAt (hn s hs)).isSymmSndFDerivAt (by simp)).eq a b
  -- the entries `g_{bc}(s) = B(s)(b, c)`, whose derivatives are those of `D²f`
  have hg : ∀ b c, ContDiffOn ℝ ∞ (fun s => B s b c) Ω := fun b c =>
    (hf2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hgP : ∀ b c, ∀ s ∈ Ω, ∀ a, fderiv ℝ (fun s => B s b c) s a = fderiv ℝ B s a b c := by
    intro b c s' hs' a
    rw [(((dBat s' hs').clm_apply (hasFDerivAt_const b s')).clm_apply
      (hasFDerivAt_const c s')).fderiv]
    simp
  set Q : V → V → V → V → W := fun y a b c => fderiv ℝ (fderiv ℝ (fun s => B s b c)) s y a
  have symQ : ∀ y a b c, Q y a b c = Q a y b c := fun y a b c =>
    (((hg b c).contDiffAt (hn s hs)).isSymmSndFDerivAt (by simp)).eq y a
  have hII : ∀ y a b c, Q y a b c
      + (fderiv ℝ B s y a (G s (B s b c)) + B s a (fderiv ℝ G s y (B s b c))
        + B s a (G s (fderiv ℝ B s y b c)))
      + (fderiv ℝ B s y b (G s (B s c a)) + B s b (fderiv ℝ G s y (B s c a))
        + B s b (G s (fderiv ℝ B s y c a)))
      + (fderiv ℝ B s y c (G s (B s a b)) + B s c (fderiv ℝ G s y (B s a b))
        + B s c (G s (fderiv ℝ B s y a b))) = 0 := by
    intro y a b c
    have hgg : HasFDerivAt (fderiv ℝ (fun s => B s b c))
        (fderiv ℝ (fderiv ℝ (fun s => B s b c)) s) s :=
      ((((hg b c).fderiv_of_isOpen (m := ∞) hΩ (by simp)).contDiffAt (hn s hs)).differentiableAt
        (by simp)).hasFDerivAt
    have dP3 := hgg.clm_apply (hasFDerivAt_const a s)
    have dT1 := (dB.clm_apply (hasFDerivAt_const a s)).clm_apply
      (dG.clm_apply ((dB.clm_apply (hasFDerivAt_const b s)).clm_apply (hasFDerivAt_const c s)))
    have dT2 := (dB.clm_apply (hasFDerivAt_const b s)).clm_apply
      (dG.clm_apply ((dB.clm_apply (hasFDerivAt_const c s)).clm_apply (hasFDerivAt_const a s)))
    have dT3 := (dB.clm_apply (hasFDerivAt_const c s)).clm_apply
      (dG.clm_apply ((dB.clm_apply (hasFDerivAt_const a s)).clm_apply (hasFDerivAt_const b s)))
    have hd := dP3.add ((dT1.add dT2).add dT3)
    have hz : (fun s' => fderiv ℝ (fun s => B s b c) s' a + (B s' a (G s' (B s' b c)) +
        B s' b (G s' (B s' c a)) + B s' c (G s' (B s' a b)))) =ᶠ[𝓝 s] fun _ => (0 : W) := by
      filter_upwards [hn s hs] with s' hs'
      rw [hgP b c s' hs' a]
      simpa [shearB] using hpar s' hs' a b c
    have h0 := hd.unique ((hasFDerivAt_const (0 : W) s).congr_of_eventuallyEq hz)
    have h1 := congrArg (fun L => L y) h0
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply, map_zero,
      ContinuousLinearMap.map_add, add_zero, zero_add] at h1
    rw [← h1]
    abel
  exact gauss_alg (G' := fderiv ℝ G s) symB symQ (hpar s hs) hII x y

section Model

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

theorem ip2_zero_left (t : C × C) : ip2 (0 : C × C) t = 0 := by
  have := ip2_smul_left (0 : ℝ) (0 : C × C) t
  simpa using this

/-- **Curvature identity in model coordinates** (paper, proof of Lemma 7.6): if
`B(s)(a, b) = h(J(γ a, γ b))`, then `γ(Sₙ x)` lies in the plane `Σ_{J(γ x)} = ker J(γ x)♯` of
Lemma 6.4, where `n = B(s)(x, x)`. -/
theorem gauss_plane [Nontrivial C] {f : V → W} {Ω : Set V} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {G : V → W →L[ℝ] V} (hG : ContDiffOn ℝ ∞ G Ω)
    (hpar : ∀ s ∈ Ω, ∀ x y z : V, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) s x y z +
      shearB (fderiv ℝ (fderiv ℝ f) s) (G s) x y z = 0)
    {s : V} (hs : s ∈ Ω) (x : V) (γ : V ≃ₗ[ℝ] C × C) (h : Herm2 C ≃ₗ[ℝ] W)
    (hB : ∀ a b, fderiv ℝ (fderiv ℝ f) s a b = h (Jpair (γ a) (γ b))) :
    γ (shapeOp f G s (fderiv ℝ (fderiv ℝ f) s x x) x) ∈ plane (J (γ x)) := by
  set S := shapeOp f G s (fderiv ℝ (fderiv ℝ f) s x x) x with hS
  rw [mem_plane]
  refine eq_of_ip2_eq fun t => ?_
  obtain ⟨w, hw⟩ := gauss hΩ hf hG hpar hs x (γ.symm t)
  rw [← hS, hB, hB, LinearEquiv.apply_symm_apply] at hw
  have hJ : Jpair t (γ S) = Jpair (γ x) (γ w) := h.injective hw
  rw [ip2_zero_left, ← two_beta_Jpair, Jpair_symm, hJ, two_beta_Jpair, act_sharp_J_self,
    ip2_zero_left]

end Model

end ProjectiveFaces.Connection
