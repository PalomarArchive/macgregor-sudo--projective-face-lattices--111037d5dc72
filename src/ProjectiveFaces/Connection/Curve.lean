module

public import ProjectiveFaces.Connection.Gauss
public import ProjectiveFaces.Connection.LinearODE

/-!
# Calculus along a geodesic of the sheared connection

Setting (`ParallelCurve`). `f : V → W` is smooth on an open set `Ω`, `B(s) = D²f(s)`, and the smooth
correction `G : Ω → L(W, V)` satisfies `D³f + Λ_B(G) = 0` (the second fundamental form is
parallel). A curve `σ : [0, 1] → Ω` with velocity `v` is a geodesic of the connection
`∇ₓY = ∂ₓY − G B(x, Y)` (the paper's display after Lemma 7.5): `v' = G(σ) B(σ)(v, v)`.

Along `σ`, a tangent field `z` is parallel when `z' = A(t) z` with `A(t) = G(σ t) ∘ B(σ t)(v t, ·)`,
and a normal field `m` is parallel when `m' = A⊥(t) m` with `A⊥(t) = −B(σ t)(v t, G(σ t) ·)`.
Both are linear systems with continuous coefficients, so parallel fields exist with any initial
value and are determined by it (`LinearODE`). Parallel transport preserves `B`
(`bilin_par`): for parallel `z₁, z₂` the normal field `B(z₁, z₂)` is parallel. The velocity is
parallel, so `n = B(v, v)` is parallel, and `B(z₁, z₂) = c n` at all times once it holds at the
start (`bilin_eq_smul`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Connection

open ProjectiveFaces.Parallel Set Filter Topology
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The hypotheses shared by the transport lemmas: a smooth graph function `f` on an open `Ω`, a
smooth correction `G` with `D³f + Λ_B(G) = 0`, and a geodesic `σ` with velocity `v` on `[0, 1]`
staying in `Ω`. -/
structure ParallelCurve (f : V → W) (Ω : Set V) (G : V → W →L[ℝ] V) (σ v : ℝ → V) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ ∞ f Ω
  smoothG : ContDiffOn ℝ ∞ G Ω
  par : ∀ s ∈ Ω, ∀ x y z : V, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) s x y z +
    shearB (fderiv ℝ (fderiv ℝ f) s) (G s) x y z = 0
  mem : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω
  deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt σ (v t) (Icc 0 1) t
  geod : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt v (G (σ t) (fderiv ℝ (fderiv ℝ f) (σ t) (v t) (v t))) (Icc 0 1) t

namespace ParallelCurve

variable {f : V → W} {Ω : Set V} {G : V → W →L[ℝ] V} {σ v : ℝ → V}
  (H : ParallelCurve f Ω G σ v)

include H

theorem nhds {s : V} (hs : s ∈ Ω) : Ω ∈ 𝓝 s := H.isOpen.mem_nhds hs

theorem smooth1 : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := H.smooth.fderiv_of_isOpen H.isOpen (by simp)

theorem smooth2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) Ω :=
  H.smooth1.fderiv_of_isOpen H.isOpen (by simp)

theorem hasFDerivAt_f {s : V} (hs : s ∈ Ω) : HasFDerivAt f (fderiv ℝ f s) s :=
  ((H.smooth.contDiffAt (H.nhds hs)).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_Df {s : V} (hs : s ∈ Ω) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) s) s :=
  ((H.smooth1.contDiffAt (H.nhds hs)).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_B {s : V} (hs : s ∈ Ω) :
    HasFDerivAt (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) s) s :=
  ((H.smooth2.contDiffAt (H.nhds hs)).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_G {s : V} (hs : s ∈ Ω) : HasFDerivAt G (fderiv ℝ G s) s :=
  ((H.smoothG.contDiffAt (H.nhds hs)).differentiableAt (by simp)).hasFDerivAt

theorem symB {s : V} (hs : s ∈ Ω) (a b : V) :
    fderiv ℝ (fderiv ℝ f) s a b = fderiv ℝ (fderiv ℝ f) s b a :=
  ((H.smooth.contDiffAt (H.nhds hs)).isSymmSndFDerivAt (by simp)).eq a b

theorem contσ : ContinuousOn σ (Icc 0 1) := fun t ht => (H.deriv t ht).continuousWithinAt

theorem contv : ContinuousOn v (Icc 0 1) := fun t ht => (H.geod t ht).continuousWithinAt

theorem contDf : ContinuousOn (fun t => fderiv ℝ f (σ t)) (Icc 0 1) :=
  H.smooth1.continuousOn.comp H.contσ H.mem

theorem contB : ContinuousOn (fun t => fderiv ℝ (fderiv ℝ f) (σ t)) (Icc 0 1) :=
  H.smooth2.continuousOn.comp H.contσ H.mem

theorem contG : ContinuousOn (fun t => G (σ t)) (Icc 0 1) :=
  H.smoothG.continuousOn.comp H.contσ H.mem

theorem contDG : ContinuousOn (fun t => fderiv ℝ G (σ t)) (Icc 0 1) :=
  (H.smoothG.continuousOn_fderiv_of_isOpen H.isOpen (by simp)).comp H.contσ H.mem

theorem dDf {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => fderiv ℝ f (σ t)) (fderiv ℝ (fderiv ℝ f) (σ t) (v t))
      (Icc 0 1) t :=
  (H.hasFDerivAt_Df (H.mem t ht)).comp_hasDerivWithinAt t (H.deriv t ht)

theorem dB {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => fderiv ℝ (fderiv ℝ f) (σ t))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (σ t) (v t)) (Icc 0 1) t :=
  HasFDerivAt.comp_hasDerivWithinAt (l := fderiv ℝ (fderiv ℝ f)) t (H.hasFDerivAt_B (H.mem t ht))
    (H.deriv t ht)

theorem dG {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => G (σ t)) (fderiv ℝ G (σ t) (v t)) (Icc 0 1) t :=
  (H.hasFDerivAt_G (H.mem t ht)).comp_hasDerivWithinAt t (H.deriv t ht)

theorem df {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => f (σ t)) (fderiv ℝ f (σ t) (v t)) (Icc 0 1) t :=
  (H.hasFDerivAt_f (H.mem t ht)).comp_hasDerivWithinAt t (H.deriv t ht)

omit H in
/-- The coefficient of the tangent parallel-transport equation, `A(t) = G ∘ B(v, ·)`. -/
def tanOp (f : V → W) (G : V → W →L[ℝ] V) (σ v : ℝ → V) (t : ℝ) : V →L[ℝ] V :=
  (G (σ t)).comp (fderiv ℝ (fderiv ℝ f) (σ t) (v t))

omit H in
/-- The coefficient of the normal parallel-transport equation, `A⊥(t) = −B(v, G ·)`. -/
def norOp (f : V → W) (G : V → W →L[ℝ] V) (σ v : ℝ → V) (t : ℝ) : W →L[ℝ] W :=
  -((fderiv ℝ (fderiv ℝ f) (σ t) (v t)).comp (G (σ t)))

omit H in
@[simp] theorem tanOp_apply (t : ℝ) (z : V) :
    tanOp f G σ v t z = G (σ t) (fderiv ℝ (fderiv ℝ f) (σ t) (v t) z) := rfl

omit H in
@[simp] theorem norOp_apply (t : ℝ) (m : W) :
    norOp f G σ v t m = -fderiv ℝ (fderiv ℝ f) (σ t) (v t) (G (σ t) m) := rfl

theorem contTan : ContinuousOn (tanOp f G σ v) (Icc 0 1) :=
  H.contG.clm_comp (H.contB.clm_apply H.contv)

theorem contNor : ContinuousOn (norOp f G σ v) (Icc 0 1) :=
  ((H.contB.clm_apply H.contv).clm_comp H.contG).neg

omit H in
/-- A tangent field along the curve is parallel. -/
def IsPar (f : V → W) (G : V → W →L[ℝ] V) (σ v z : ℝ → V) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (tanOp f G σ v t (z t)) (Icc 0 1) t

theorem v_par : IsPar f G σ v v := fun t ht => H.geod t ht

theorem par_exists [CompleteSpace V] (x₀ : V) : ∃ z, z 0 = x₀ ∧ IsPar f G σ v z :=
  linear_exists zero_le_one H.contTan x₀

theorem par_unique {z₁ z₂ : ℝ → V} (h₁ : IsPar f G σ v z₁) (h₂ : IsPar f G σ v z₂) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (h0 : z₁ t₀ = z₂ t₀) : ∀ t ∈ Icc (0 : ℝ) 1, z₁ t = z₂ t :=
  linear_unique H.contTan h₁ h₂ ht₀ h0

theorem par_zero : IsPar f G σ v (fun _ => 0) := fun t _ => by
  simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : V)

theorem par_add {z₁ z₂ : ℝ → V} (h₁ : IsPar f G σ v z₁) (h₂ : IsPar f G σ v z₂) :
    IsPar f G σ v (fun t => z₁ t + z₂ t) := fun t ht => by
  refine ((h₁ t ht).add (h₂ t ht)).congr_deriv ?_
  simp [map_add]

theorem par_smul (c : ℝ) {z : ℝ → V} (h : IsPar f G σ v z) :
    IsPar f G σ v (fun t => c • z t) := fun t ht => by
  refine ((h t ht).const_smul c).congr_deriv ?_
  simp [map_smul]

theorem par_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {z : ι → ℝ → V}
    (h : ∀ i, IsPar f G σ v (z i)) : IsPar f G σ v (fun t => ∑ i ∈ s, c i • z i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H.par_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact H.par_add (H.par_smul (c i) (h i)) ih

/-- Parallel transport preserves the second fundamental form: for parallel `z₁, z₂`, the normal
field `B(z₁, z₂)` is parallel for `∇⊥`. -/
theorem bilin_par {z₁ z₂ : ℝ → V} (h₁ : IsPar f G σ v z₁) (h₂ : IsPar f G σ v z₂) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => fderiv ℝ (fderiv ℝ f) (σ t) (z₁ t) (z₂ t))
      (norOp f G σ v t (fderiv ℝ (fderiv ℝ f) (σ t) (z₁ t) (z₂ t))) (Icc 0 1) t := by
  have hd := ((H.dB ht).clm_apply (h₁ t ht)).clm_apply (h₂ t ht)
  refine hd.congr_deriv ?_
  have hs := H.mem t ht
  have hp := H.par (σ t) hs (v t) (z₁ t) (z₂ t)
  simp only [shearB] at hp
  simp only [add_apply, tanOp_apply, norOp_apply]
  rw [H.symB hs (z₂ t) (v t)] at hp
  rw [H.symB hs (G (σ t) _) (z₂ t), eq_neg_iff_add_eq_zero, ← hp]
  abel

/-- The parallel normal field `B(v, v)`. -/
theorem n_par {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => fderiv ℝ (fderiv ℝ f) (σ t) (v t) (v t))
      (norOp f G σ v t (fderiv ℝ (fderiv ℝ f) (σ t) (v t) (v t))) (Icc 0 1) t :=
  H.bilin_par H.v_par H.v_par ht

/-- If `B(z₁, z₂) = c B(v, v)` at the start, it holds at every time. -/
theorem bilin_eq_smul {z₁ z₂ : ℝ → V} (h₁ : IsPar f G σ v z₁) (h₂ : IsPar f G σ v z₂) {c : ℝ}
    (h0 : fderiv ℝ (fderiv ℝ f) (σ 0) (z₁ 0) (z₂ 0) =
      c • fderiv ℝ (fderiv ℝ f) (σ 0) (v 0) (v 0)) :
    ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ f) (σ t) (z₁ t) (z₂ t) =
      c • fderiv ℝ (fderiv ℝ f) (σ t) (v t) (v t) := by
  refine linear_unique H.contNor (fun t ht => H.bilin_par h₁ h₂ ht) (fun t ht => ?_)
    (left_mem_Icc.2 zero_le_one) h0
  refine ((H.n_par ht).const_smul c).congr_deriv ?_
  simp [map_smul]

end ParallelCurve

end ProjectiveFaces.Connection
