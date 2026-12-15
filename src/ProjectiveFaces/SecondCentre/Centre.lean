module

public import ProjectiveFaces.Quadric.Basic
public import ProjectiveFaces.Quadric.Finite

/-!
# The second centre of projection

Third step of the proof of the paper's Lemma 6.5 (two centres of projection). After the first
shear, a set `P` in `V = ℝ × S × N` (coordinates `(w, s, H)`, with `S ≅ D²` by `γ` and
`N ≅ Herm₂(D)` by `h`) contains the graph `s ↦ (1, s, g s)` near `0` of a `C²` map with
`g 0 = 0`, `Dg(0) = 0`, `D²g(0)(s, t) = 2 J(s, t)`, and on `P` the equations `det H = 0` and
`H♯ s = 0` hold. Writing `s = (x, y)` and `H = [[H₁₁, z̄], [z, H₂₂]]`, the second equation reads
`H₂₂ x = z̄ y`, `z x = H₁₁ y`.

Take the second centre `q = (1, a, g a)` with `γ a = (ε, 0)` for a small real `ε ≠ 0`. The two
equations at `q` and their derivatives along the graph give `g₂₂(a) = g₂₁(a) = 0`,
`Dg₂₂(a) = 0` and `Dg₂₁(a) σ = ρ σ₂` with `ρ = g₁₁(a)/ε`. The quotient by the lifted tangent
space at `q` therefore has coordinates whose last two are `H₂₂` and `z - ρ y`. A nondegenerate
quadratic form on the quotient vanishing on the image of `P` has, by the second-order behaviour of
the graph along `s = (0, t u)`, the shape `H₂₂ ℓ = κ |z - ρ y|²`. Expanding with `det H = 0` and
`⟨z, y⟩ = H₂₂ Re x` gives a linear function `w'` on `V` with `w'(1, 0, 0) = 1` and
`H₂₂ w' = |y|²` on `P` (`secondCentre`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.SecondCentre

open CompositionAlgebra ProjectiveFaces.SpinBasic ProjectiveFaces.Quadric Filter Set
open scoped _root_.Topology

variable {S N : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

/-! ### Linear-algebra helpers -/

/-- The projection `π_a` of `Quadric.piQ` as a continuous linear map. -/
def piL (g : S → N) (a : S) : (ℝ × S × N) →L[ℝ] N :=
  (ContinuousLinearMap.snd ℝ S N).comp (ContinuousLinearMap.snd ℝ ℝ (S × N))
    - (ContinuousLinearMap.fst ℝ ℝ (S × N)).smulRight (g a)
    - (fderiv ℝ g a).comp ((ContinuousLinearMap.fst ℝ S N).comp (ContinuousLinearMap.snd ℝ ℝ (S × N))
      - (ContinuousLinearMap.fst ℝ ℝ (S × N)).smulRight a)

theorem piL_apply (g : S → N) (a : S) (v : ℝ × S × N) : piL g a v = piQ g a v := by
  obtain ⟨w, s, H⟩ := v
  simp [piL, piQ_apply]

/-- `H♯ (x, y) = (H₂₂ x - z̄ y, H₁₁ y - z x)` in components. -/
theorem act_sharp_apply (n : Herm2 C) (x y : C) :
    act (sharp n) (x, y) = (n.2.1 • x - cstar n.2.2 * y, n.1 • y - n.2.2 * x) := by
  simp only [act, sharp, cstar_neg, neg_mul]
  ext <;> simp [sub_eq_add_neg, add_comm]

variable [FiniteDimensional ℝ N]

/-- The vertical coordinate `n ↦ H₁₁` of `N` as a continuous linear functional. -/
def cA (h : N ≃ₗ[ℝ] Herm2 C) : N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.fst ℝ ℝ (ℝ × C)).comp h.toLinearMap)

/-- The vertical coordinate `n ↦ H₂₂` of `N` as a continuous linear functional. -/
def cB (h : N ≃ₗ[ℝ] Herm2 C) : N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.fst ℝ ℝ C).comp ((LinearMap.snd ℝ ℝ (ℝ × C)).comp h.toLinearMap))

/-- The projection of `N` onto its off-diagonal part, `n ↦ h⁻¹ (0, 0, z)`. -/
def cZ (h : N ≃ₗ[ℝ] Herm2 C) : N →L[ℝ] N :=
  LinearMap.toContinuousLinearMap (h.symm.toLinearMap.comp
    (((LinearMap.inr ℝ ℝ (ℝ × C)).comp (LinearMap.inr ℝ ℝ C)).comp
      ((LinearMap.snd ℝ ℝ C).comp ((LinearMap.snd ℝ ℝ (ℝ × C)).comp h.toLinearMap))))

@[simp] theorem cA_apply (h : N ≃ₗ[ℝ] Herm2 C) (n : N) : cA h n = (h n).1 := rfl
@[simp] theorem cB_apply (h : N ≃ₗ[ℝ] Herm2 C) (n : N) : cB h n = (h n).2.1 := rfl
theorem cZ_apply (h : N ≃ₗ[ℝ] Herm2 C) (n : N) :
    cZ h n = h.symm ((0 : ℝ), (0 : ℝ), (h n).2.2) := rfl

/-- `n = H₁₁ E₁ + H₂₂ E₂ + Z(z)`. -/
theorem decomp (h : N ≃ₗ[ℝ] Herm2 C) (n : N) :
    n = (h n).1 • h.symm (1, 0, 0) + (h n).2.1 • h.symm (0, 1, 0) + cZ h n := by
  apply h.injective
  rw [cZ_apply]
  simp only [map_add, map_smul, LinearEquiv.apply_symm_apply]
  obtain ⟨a, b, z⟩ := h n
  ext <;> simp

theorem cZ_smul_off (h : N ≃ₗ[ℝ] Herm2 C) (r : ℝ) (c : C) :
    h.symm ((0 : ℝ), (0 : ℝ), r • c) = r • h.symm ((0 : ℝ), (0 : ℝ), c) := by
  rw [← map_smul]; congr 1; ext <;> simp

/-- The bilinear map `(n, s) ↦ γ⁻¹ ((h n)♯ (γ s))`, as a continuous bilinear map. -/
def actBil [FiniteDimensional ℝ S] (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C) :
    N →L[ℝ] S →L[ℝ] S :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (S →ₗ[ℝ] S) ≃ₗ[ℝ] (S →L[ℝ] S)).toLinearMap.comp
      (LinearMap.mk₂ ℝ (fun n s => γ.symm (act (sharp (h n)) (γ s)))
        (fun n n' s => by simp [sharp_add, act_add_left])
        (fun r n s => by simp [sharp_smul, act_smul_left])
        (fun n s s' => by simp [act_add_right])
        (fun r n s => by simp [act_smul_right])))

theorem actBil_apply [FiniteDimensional ℝ S] (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C)
    (n : N) (s : S) : actBil γ h n s = γ.symm (act (sharp (h n)) (γ s)) := rfl


/-! ### The equations at the second centre and their derivatives -/

theorem smul_one_eq_zero [Nontrivial C] {r : ℝ} (hr : r • (1 : C) = 0) : r = 0 := by
  rcases smul_eq_zero.1 hr with h | h
  · exact h
  · exact absurd h one_ne_zero

/-- At a graph point over `a` with `γ a = (ε, 0)`, `ε ≠ 0`, the equation `H♯ s = 0` forces
`g₂₂(a) = 0` and `g₂₁(a) = 0`; differentiating it along the graph gives `Dg₂₂(a) = 0` and
`Dg₂₁(a) σ = (g₁₁(a)/ε) σ₂`. -/
theorem centreDerivs [Nontrivial C] [FiniteDimensional ℝ S] (γ : S ≃ₗ[ℝ] C × C)
    (h : N ≃ₗ[ℝ] Herm2 C) {g : S → N} {U : Set S} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    (heq : ∀ s ∈ U, act (sharp (h (g s))) (γ s) = 0) {a : S} (ha : a ∈ U) {ε : ℝ}
    (hε : ε ≠ 0) (hγa : γ a = (ε • (1 : C), 0)) :
    (h (g a)).2.1 = 0 ∧ (h (g a)).2.2 = 0 ∧
      ∀ σ, (h (fderiv ℝ g a σ)).2.1 = 0 ∧
        (h (fderiv ℝ g a σ)).2.2 = ((h (g a)).1 / ε) • (γ σ).2 := by
  have e0 := heq a ha
  rw [hγa, act_sharp_apply] at e0
  simp only [mul_zero, sub_zero, smul_zero, zero_sub, Prod.mk_eq_zero, neg_eq_zero,
    mul_smul_comm, mul_one, smul_smul] at e0
  have hb : (h (g a)).2.1 = 0 := by
    have := smul_one_eq_zero (C := C) e0.1
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 hε
  have hz : (h (g a)).2.2 = 0 := by
    rcases smul_eq_zero.1 e0.2 with h1 | h1
    · exact absurd h1 hε
    · exact h1
  refine ⟨hb, hz, fun σ => ?_⟩
  -- derivative of `σ ↦ B (g σ) σ`, which vanishes on `U`
  have hgd : HasFDerivAt g (fderiv ℝ g a) a :=
    ((hg.differentiableOn (by norm_num)) a ha).differentiableAt (hU.mem_nhds ha) |>.hasFDerivAt
  have hD := (actBil γ h).hasFDerivAt_of_bilinear hgd (hasFDerivAt_id a)
  have h0 : HasFDerivAt (fun y => actBil γ h (g y) (id y)) (0 : S →L[ℝ] S) a := by
    refine (hasFDerivAt_const (0 : S) a).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds ha] with y hy
    simp [actBil_apply, heq y hy]
  have hDσ := congrArg (fun L : S →L[ℝ] S => γ (L σ)) (hD.unique h0)
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, id, actBil_apply,
    zero_apply, map_zero, map_add, LinearEquiv.apply_symm_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] at hDσ
  rw [hγa, show γ σ = ((γ σ).1, (γ σ).2) from rfl, act_sharp_apply, act_sharp_apply, hb, hz]
    at hDσ
  simp only [zero_smul, cstar_zero, zero_mul, sub_zero, mul_zero, smul_zero, zero_sub,
    Prod.mk_add_mk, Prod.mk_eq_zero, mul_smul_comm, mul_one, smul_smul, zero_add] at hDσ
  have hmb : (h (fderiv ℝ g a σ)).2.1 = 0 := by
    have := smul_one_eq_zero (C := C) hDσ.1
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 hε
  refine ⟨hmb, ?_⟩
  have h2 := hDσ.2
  have : ε • (h (fderiv ℝ g a σ)).2.2 = (h (g a)).1 • (γ σ).2 := by
    rw [← sub_eq_zero, ← neg_eq_zero, ← h2]; abel
  calc (h (fderiv ℝ g a σ)).2.2 = ε⁻¹ • (ε • (h (fderiv ℝ g a σ)).2.2) := by
        rw [smul_smul, inv_mul_cancel₀ hε, one_smul]
    _ = ((h (g a)).1 / ε) • (γ σ).2 := by rw [this, smul_smul, div_eq_inv_mul]


/-- Choice of the second centre: for small real `ε ≠ 0`, the point `a = ε γ⁻¹(1, 0)` lies in
`U`, `g₁₁(a) ≠ 0` (it is `ε² + o(ε²)`) and `Dg₁₁(a) a - g₁₁(a) ≠ 0` (it is `ε² + o(ε²)`). -/
theorem centreChoice [Nontrivial C] [FiniteDimensional ℝ S] (γ : S ≃ₗ[ℝ] C × C)
    (h : N ≃ₗ[ℝ] Herm2 C) {g : S → N} {U : Set S} (hU : IsOpen U) (hU0 : (0 : S) ∈ U)
    (hg : ContDiffOn ℝ 2 g U) (hg0 : g 0 = 0) (hDg : fderiv ℝ g 0 = 0)
    (hJ : ∀ s t, fderiv ℝ (fderiv ℝ g) 0 s t = (2 : ℝ) • h.symm (Jpair (γ s) (γ t))) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ε • γ.symm ((1 : C), (0 : C)) ∈ U ∧
      (h (g (ε • γ.symm ((1 : C), (0 : C))))).1 ≠ 0 ∧
      (h (fderiv ℝ g (ε • γ.symm ((1 : C), (0 : C))) (ε • γ.symm ((1 : C), (0 : C))))).1 -
        (h (g (ε • γ.symm ((1 : C), (0 : C))))).1 ≠ 0 := by
  set s0 : S := γ.symm ((1 : C), (0 : C)) with hs0
  have hγs0 : γ s0 = ((1 : C), (0 : C)) := by simp [hs0]
  have hJ10 : J (((1 : C), (0 : C))) = ((1 : ℝ), (0 : ℝ), (0 : C)) := by
    show (nf (1 : C), nf (0 : C), (0 : C) * cstar 1) = _
    rw [nf_one]; simp [nf]
  have hgA : ContDiffAt ℝ 2 g 0 := hg.contDiffAt (hU.mem_nhds hU0)
  -- `g₁₁(t s0) / t² → 1`
  have R1 := rayLimit γ h hgA hg0 hDg hJ s0
  rw [hγs0, hJ10] at R1
  have T1 : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * (h (g (t • s0))).1) (𝓝[≠] 0) (𝓝 1) := by
    have := ((cA h).continuous.tendsto _).comp R1
    simpa [Function.comp_def] using this
  -- `Dg₁₁(t s0) s0 / t → 2`
  have hD1 : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := hgA.fderiv_right (by norm_num)
  have hD2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) 0 :=
    (hD1.differentiableAt (by norm_num)).hasFDerivAt
  have hk : HasDerivAt (fun t : ℝ => t • s0) ((1 : ℝ) • s0) 0 := (hasDerivAt_id 0).smul_const s0
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ g (t • s0)) (fderiv ℝ (fderiv ℝ g) 0 ((1 : ℝ) • s0))
      0 := hD2.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hk (by simp)
  have hsl := hasDerivAt_iff_tendsto_slope.1 hcomp
  have T2' := (((cA h).comp (ContinuousLinearMap.apply ℝ N s0)).continuous.tendsto _).comp hsl
  have T2 : Tendsto (fun t : ℝ => t⁻¹ * (h (fderiv ℝ g (t • s0) s0)).1) (𝓝[≠] 0) (𝓝 2) := by
    have hv : ((cA h).comp (ContinuousLinearMap.apply ℝ N s0))
        (fderiv ℝ (fderiv ℝ g) 0 ((1 : ℝ) • s0)) = 2 := by
      simp [hJ, Jpair_self, hγs0, hJ10]
    rw [hv] at T2'
    refine T2'.congr' (Eventually.of_forall fun t => ?_)
    simp [slope, hDg]
  have T3 := T2.sub T1
  norm_num at T3
  have hk0 : Tendsto (fun t : ℝ => t • s0) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • s0) (𝓝 0) (𝓝 ((0 : ℝ) • s0)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hε, hεU⟩, h1, h3⟩ := (((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := {0}ᶜ)).and (hk0 (hU.mem_nhds hU0))).and
    ((T1.eventually_ne one_ne_zero).and (T3.eventually_ne one_ne_zero))).exists
  have hε' : ε ≠ 0 := hε
  refine ⟨ε, hε', hεU, ?_, ?_⟩
  · intro h0; apply h1; simp [h0]
  · intro h0
    apply h3
    rw [map_smul, map_smul] at h0
    simp only [Prod.smul_fst, smul_eq_mul] at h0
    have : (h (g (ε • s0))).1 = ε * (h (fderiv ℝ g (ε • s0) s0)).1 := by linarith
    rw [this]
    field_simp
    ring



/-! ### Expanding a form along a curve with a quadratic leading term -/

/-- If a symmetric form vanishes at `e₀` and along `e₀ + t δ + t² β(t)` for small `t ≠ 0`, with
`β(t) → J'`, then `Q(e₀, δ) = 0` and `2 Q(e₀, J') + Q(δ, δ) = 0`. -/
theorem formCurve {Q : N →L[ℝ] N →L[ℝ] ℝ} (hsym : ∀ x y, Q x y = Q y x) {e0 δ J' : N}
    {β : ℝ → N} (hβ : Tendsto β (𝓝[≠] 0) (𝓝 J')) (hQee : Q e0 e0 = 0)
    (hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      Q (e0 + t • δ + t ^ 2 • β t) (e0 + t • δ + t ^ 2 • β t) = 0) :
    Q e0 δ = 0 ∧ 2 * Q e0 J' + Q δ δ = 0 := by
  set φ : ℝ → ℝ := fun t => 2 * Q e0 (β t) + Q δ δ + 2 * t * Q δ (β t) + t ^ 2 * Q (β t) (β t)
    with hφ_def
  have hexp : ∀ t : ℝ, Q (e0 + t • δ + t ^ 2 • β t) (e0 + t • δ + t ^ 2 • β t) =
      t * (2 * Q e0 δ) + t ^ 2 * φ t := by
    intro t
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, hφ_def]
    rw [hsym δ e0, hsym (β t) e0, hsym (β t) δ, hQee]
    ring
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hQβ : Tendsto (fun t => Q (β t) (β t)) (𝓝[≠] 0) (𝓝 (Q J' J')) :=
    (Q.continuous₂.tendsto (J', J')).comp (hβ.prodMk_nhds hβ)
  have hφ : Tendsto φ (𝓝[≠] 0) (𝓝 (2 * Q e0 J' + Q δ δ)) := by
    have h1 := (((Q e0).continuous.tendsto _).comp hβ).const_mul 2
    have h2 := ((ht0.const_mul 2).mul (((Q δ).continuous.tendsto _).comp hβ))
    have h3 := (ht0.pow 2).mul hQβ
    have := ((h1.add_const (Q δ δ)).add h2).add h3
    simpa [hφ_def, Function.comp_def] using this
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := eventually_mem_nhdsWithin
  have hc1 : Q e0 δ = 0 := by
    have hT : Tendsto (fun t => 2 * Q e0 δ + t * φ t) (𝓝[≠] 0)
        (𝓝 (2 * Q e0 δ + 0 * (2 * Q e0 J' + Q δ δ))) :=
      tendsto_const_nhds.add (ht0.mul hφ)
    have hz : Tendsto (fun t => 2 * Q e0 δ + t * φ t) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev, hne] with t h1 h2
      rw [hexp] at h1
      have : t * (2 * Q e0 δ + t * φ t) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h2
      · exact h.symm
    have := tendsto_nhds_unique hT hz
    linarith
  refine ⟨hc1, ?_⟩
  have hz : Tendsto φ (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev, hne] with t h1 h2
    rw [hexp, hc1] at h1
    have : t ^ 2 * φ t = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) h2
    · exact h.symm
  exact tendsto_nhds_unique hφ hz

/-! ### The quadric at the second centre -/

/-- **Second centre** (part of the paper's Lemma 6.5). In the sheared coordinates, suppose `P`
contains the graph of `g` over the open `U ∋ 0`, with `g` of class `C²`, `g 0 = 0`,
`Dg(0) = 0`, `D²g(0)(s, t) = 2 J(s, t)`; suppose `det H = 0` and `H♯ s = 0` on `P`; and suppose
that for every `a ∈ U` some nondegenerate symmetric bilinear form on `N ≅ V / T̂_q`,
`q = (1, a, g a)`, vanishes on the projection of `P`. Then some linear function `w'` on `V` takes
the value `1` at the centre `(1, 0, 0)` and satisfies `H₂₂ w' = |y|²` on `P`, where `s = (x, y)`
and `H₂₂` is the second diagonal entry of `H`. -/
theorem secondCentre [Nontrivial C] [FiniteDimensional ℝ S] (γ : S ≃ₗ[ℝ] C × C)
    (h : N ≃ₗ[ℝ] Herm2 C) {g : S → N} {U : Set S} (hU : IsOpen U) (hU0 : (0 : S) ∈ U)
    (hg : ContDiffOn ℝ 2 g U) (hg0 : g 0 = 0) (hDg : fderiv ℝ g 0 = 0)
    (hJ : ∀ s t, fderiv ℝ (fderiv ℝ g) 0 s t = (2 : ℝ) • h.symm (Jpair (γ s) (γ t)))
    {P : Set (ℝ × S × N)} (hgraph : ∀ s ∈ U, ((1 : ℝ), s, g s) ∈ P)
    (heq : ∀ v ∈ P, det (h v.2.2) = 0 ∧ act (sharp (h v.2.2)) (γ v.2.1) = 0)
    (hQ : ∀ a ∈ U, ∃ Q : N →L[ℝ] N →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧
      (∀ x, (∀ y, Q x y = 0) → x = 0) ∧ ∀ v ∈ P, Q (piQ g a v) (piQ g a v) = 0) :
    ∃ w' : (ℝ × S × N) →ₗ[ℝ] ℝ, w' ((1 : ℝ), (0 : S), (0 : N)) = 1 ∧
      ∀ v ∈ P, (h v.2.2).2.1 * w' v = nf (γ v.2.1).2 := by
  obtain ⟨ε, hε, haU, hG, hA⟩ := centreChoice γ h hU hU0 hg hg0 hDg hJ
  set a : S := ε • γ.symm ((1 : C), (0 : C)) with ha_def
  have hγa : γ a = (ε • (1 : C), 0) := by simp [ha_def]
  have heqU : ∀ s ∈ U, act (sharp (h (g s))) (γ s) = 0 := fun s hs => (heq _ (hgraph s hs)).2
  obtain ⟨hb0, hz0, hDσ⟩ := centreDerivs γ h hU hg heqU haU hε hγa
  set G : ℝ := (h (g a)).1 with hG_def
  set ρ : ℝ := G / ε with hρ_def
  set A : ℝ := (h (fderiv ℝ g a a)).1 - G with hA_def
  have hρ : ρ ≠ 0 := div_ne_zero hG hε
  -- the coordinates of the projection at the second centre
  have hpb : ∀ v : ℝ × S × N, (h (piQ g a v)).2.1 = (h v.2.2).2.1 := by
    rintro ⟨w, s, H⟩
    simp [piQ_apply, hb0, (hDσ _).1]
  have hpz : ∀ v : ℝ × S × N, (h (piQ g a v)).2.2 = (h v.2.2).2.2 - ρ • (γ v.2.1).2 := by
    rintro ⟨w, s, H⟩
    simp [piQ_apply, hz0, (hDσ _).2, hγa]
  set E1 : N := h.symm ((1 : ℝ), (0 : ℝ), (0 : C)) with hE1
  set E2 : N := h.symm ((0 : ℝ), (1 : ℝ), (0 : C)) with hE2
  set e0 : N := piQ g a ((1 : ℝ), (0 : S), (0 : N)) with he0_def
  have he0 : e0 = A • E1 := by
    apply h.injective
    have h1 : (h e0).2.1 = 0 := by rw [he0_def, hpb]; simp
    have h2 : (h e0).2.2 = 0 := by rw [he0_def, hpz]; simp
    have h3 : (h e0).1 = A := by
      simp [he0_def, piQ_apply, hA_def, hG_def]; ring
    rw [map_smul, hE1, LinearEquiv.apply_symm_apply]
    ext <;> simp [h1, h2, h3]
  obtain ⟨Q, hsym, hnd, hQP⟩ := hQ a haU
  have hp : ((1 : ℝ), (0 : S), (0 : N)) ∈ P := by simpa [hg0] using hgraph 0 hU0
  have hQee : Q e0 e0 = 0 := hQP _ hp
  have hAne : A ≠ 0 := hA
  have hQ11 : Q E1 E1 = 0 := by
    rw [he0] at hQee
    simp only [map_smul, smul_apply, smul_eq_mul] at hQee
    rcases mul_eq_zero.1 hQee with h1 | h1
    · exact absurd h1 hAne
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hAne
      · exact h2
  have hgA : ContDiffAt ℝ 2 g 0 := hg.contDiffAt (hU.mem_nhds hU0)
  have key : ∀ u : C, Q e0 (piQ g a ((0 : ℝ), γ.symm ((0 : C), u), (0 : N))) = 0 ∧
      2 * Q e0 (h.symm (J ((0 : C), u))) + Q (piQ g a ((0 : ℝ), γ.symm ((0 : C), u), (0 : N)))
        (piQ g a ((0 : ℝ), γ.symm ((0 : C), u), (0 : N))) = 0 := by
    intro u
    set σ : S := γ.symm ((0 : C), u) with hσ
    have Rβ := rayLimit γ h hgA hg0 hDg hJ σ
    have hγσ : γ σ = ((0 : C), u) := by simp [hσ]
    rw [hγσ] at Rβ
    refine formCurve hsym Rβ hQee ?_
    have hk0 : Tendsto (fun t : ℝ => t • σ) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t • σ) (𝓝 0) (𝓝 ((0 : ℝ) • σ)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hk0 (hU.mem_nhds hU0), eventually_mem_nhdsWithin] with t htU ht
    have ht' : t ≠ 0 := ht
    have hv : ((1 : ℝ), t • σ, g (t • σ)) ∈ P := hgraph _ htU
    have hsplit : piQ g a ((1 : ℝ), t • σ, g (t • σ)) =
        e0 + t • piQ g a ((0 : ℝ), σ, (0 : N)) + t ^ 2 • ((t ^ 2)⁻¹ • g (t • σ)) := by
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 ht'), one_smul, he0_def]
      simp only [piQ_apply, map_sub, map_smul, smul_sub, one_smul, zero_smul, sub_zero,
        zero_sub, smul_zero, map_neg, smul_neg]
      abel
    rw [← hsplit]
    exact hQP _ hv
  -- the shape of the form
  set Z : C → N := fun c => h.symm ((0 : ℝ), (0 : ℝ), c) with hZ
  have hδ : ∀ u : C, piQ g a ((0 : ℝ), γ.symm ((0 : C), u), (0 : N)) =
      (h (piQ g a ((0 : ℝ), γ.symm ((0 : C), u), (0 : N)))).1 • E1 + Z (-(ρ • u)) := by
    intro u
    have := decomp h (piQ g a ((0 : ℝ), γ.symm ((0 : C), u), (0 : N)))
    rw [cZ_apply, hpb, hpz] at this
    simpa [hZ] using this
  have hE1Z : ∀ c, Q E1 (Z c) = 0 := by
    have hE1Z' : ∀ u : C, Q E1 (Z (-(ρ • u))) = 0 := by
      intro u
      have h1 := (key u).1
      rw [he0, hδ u] at h1
      simp only [map_add, map_smul, smul_apply,
        add_apply, hQ11, smul_eq_mul, mul_zero, zero_add] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hAne
      · exact h2
    intro c
    have := hE1Z' (-(ρ⁻¹ • c))
    rwa [show -(ρ • -(ρ⁻¹ • c)) = c by
      rw [smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hρ, one_smul]] at this
  set μ : ℝ := Q E1 E2 with hμ_def
  have hQ1 : ∀ n, Q E1 n = (h n).2.1 * μ := by
    intro n
    conv_lhs => rw [decomp h n]
    simp only [map_add, map_smul, smul_eq_mul, cZ_apply]
    rw [← hE1, ← hE2, hQ11, hE1Z]
    ring
  have hμ : μ ≠ 0 := by
    intro hμ0
    have hE10 : E1 = 0 := hnd E1 (fun y => by rw [hQ1, hμ0, mul_zero])
    have := congrArg h hE10
    simp [hE1] at this
  set κ : ℝ := -2 * A * μ / ρ ^ 2 with hκ_def
  have hψ : ∀ u : C, Q (Z u) (Z u) = κ * nf u := by
    intro u
    have h1 := (key u).2
    rw [he0, hδ u] at h1
    have hZs : Z (-(ρ • u)) = (-ρ) • Z u := by
      rw [hZ]; simp only; rw [← cZ_smul_off]; congr 2; rw [neg_smul]
    have hJ0 : (h (h.symm (J ((0 : C), u)))).2.1 = nf u := by simp [J]
    have hE1b : (h E1).2.1 = 0 := by simp [hE1]
    have hZb : (h (Z u)).2.1 = 0 := by simp [hZ]
    rw [hZs] at h1
    simp only [map_add, map_smul, smul_apply,
      add_apply, smul_eq_mul, hQ1, hJ0, hQ11, hE1b, hZb] at h1
    rw [hsym (Z u) E1, hE1Z] at h1
    rw [hκ_def]
    field_simp
    linear_combination h1
  have hexpand : ∀ n, Q n n = (h n).2.1 * (2 * μ * (h n).1 + (h n).2.1 * Q E2 E2 +
      2 * Q E2 (Z (h n).2.2)) + κ * nf (h n).2.2 := by
    intro n
    have hd := decomp h n
    rw [← hE1, ← hE2, cZ_apply] at hd
    calc Q n n = Q ((h n).1 • E1 + (h n).2.1 • E2 + Z (h n).2.2)
          ((h n).1 • E1 + (h n).2.1 • E2 + Z (h n).2.2) := by rw [← hd]
      _ = _ := by
        simp only [map_add, map_smul, add_apply,
          smul_apply, smul_eq_mul]
        rw [hsym E2 E1, hsym (Z (h n).2.2) E1, hsym (Z (h n).2.2) E2, hQ11, hE1Z, hψ,
          ← hμ_def]
        ring
  have hκ : κ ≠ 0 := by
    rw [hκ_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hAne) hμ) (pow_ne_zero 2 hρ)
  have hκρ : κ * ρ ^ 2 = -2 * A * μ := by
    rw [hκ_def]; field_simp
  clear_value κ μ ρ A G Z
  let w' : (ℝ × S × N) →ₗ[ℝ] ℝ :=
    { toFun := fun v => -((2 * μ * (h (piL g a v)).1 + (h (piL g a v)).2.1 * Q E2 E2 +
          2 * Q E2 (cZ h (piL g a v))) + κ * (h v.2.2).1 - 2 * κ * ρ * ip (γ v.2.1).1 1) /
          (κ * ρ ^ 2)
      map_add' := fun v v' => by
        simp only [map_add, Prod.fst_add, Prod.snd_add, ip_add_left]
        ring
      map_smul' := fun r v => by
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ip_smul_left,
          RingHom.id_apply]
        ring }
  refine ⟨w', ?_, ?_⟩
  · show -((2 * μ * (h (piL g a _)).1 + (h (piL g a _)).2.1 * Q E2 E2 +
          2 * Q E2 (cZ h (piL g a _))) + κ * _ - 2 * κ * ρ * _) / (κ * ρ ^ 2) = 1
    have hz00 : h.symm ((0 : ℝ), (0 : ℝ), (0 : C)) = 0 := by
      rw [← map_zero h.symm]; rfl
    rw [piL_apply, ← he0_def, he0, cZ_apply, hκρ]
    simp [hE1, hz00]
    field_simp
  · intro v hv
    obtain ⟨hdet, hact⟩ := heq v hv
    rw [show γ v.2.1 = ((γ v.2.1).1, (γ v.2.1).2) from rfl, act_sharp_apply] at hact
    have hfirst : cstar (h v.2.2).2.2 * (γ v.2.1).2 = (h v.2.2).2.1 • (γ v.2.1).1 :=
      (sub_eq_zero.1 (Prod.mk_eq_zero.1 hact).1).symm
    have e3 : ip (h v.2.2).2.2 (γ v.2.1).2 = (h v.2.2).2.1 * ip (γ v.2.1).1 1 := by
      calc ip (h v.2.2).2.2 (γ v.2.1).2 = ip (γ v.2.1).2 (h v.2.2).2.2 := ip_symm _ _
        _ = ip (cstar (h v.2.2).2.2 * (γ v.2.1).2) 1 := by
          rw [ip_mul_adj_left, cstar_cstar, mul_one]
        _ = (h v.2.2).2.1 * ip (γ v.2.1).1 1 := by rw [hfirst, ip_smul_left]
    have e2 : nf ((h v.2.2).2.2 - ρ • (γ v.2.1).2) = nf (h v.2.2).2.2 -
        2 * ρ * ip (h v.2.2).2.2 (γ v.2.1).2 + ρ ^ 2 * nf (γ v.2.1).2 := by
      rw [nf_sub, ip_smul_right, nf_smul]; ring
    have e4 : (h v.2.2).1 * (h v.2.2).2.1 - nf (h v.2.2).2.2 = 0 := hdet
    have e1 := hexpand (piQ g a v)
    rw [hQP v hv, hpb, hpz] at e1
    show (h v.2.2).2.1 * (-((2 * μ * (h (piL g a v)).1 + (h (piL g a v)).2.1 * Q E2 E2 +
          2 * Q E2 (cZ h (piL g a v))) + κ * (h v.2.2).1 - 2 * κ * ρ * ip (γ v.2.1).1 1) /
          (κ * ρ ^ 2)) = nf (γ v.2.1).2
    rw [piL_apply, cZ_apply, hpb, hpz, mul_div_assoc',
      div_eq_iff (mul_ne_zero hκ (pow_ne_zero 2 hρ))]
    rw [hZ] at e1
    generalize nf ((h v.2.2).2.2 - ρ • (γ v.2.1).2) = NF at e1 e2 ⊢
    generalize Q E2 (h.symm ((0 : ℝ), (0 : ℝ), (h v.2.2).2.2 - ρ • (γ v.2.1).2)) = QZ at e1 ⊢
    linear_combination e1 + κ * e2 - κ * e4 - 2 * κ * ρ * e3

end ProjectiveFaces.SecondCentre
