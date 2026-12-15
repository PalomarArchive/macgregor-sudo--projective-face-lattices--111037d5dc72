module

public import ProjectiveFaces.Parallel.Exists
public import ProjectiveFaces.Symbol.Construct
public import ProjectiveFaces.FiniteTests.Minor
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The unique correction on a smooth graph of model type

Let `f : V → W` be a smooth map on an open set `Ω` of a finite-dimensional real space `V` whose
Hessian `B(s) = D²f(s)` has model type `C` at every point: `B(s)(x, y) = h(J(γx, γy))` for linear
isomorphisms `γ : V ≃ C²`, `h : Herm₂(C) ≃ W` (depending on `s`), where `C` is a real
composition algebra of dimension at least two. For a linear `G : W → V` put

`Λ_B(G)(x, y, z) = B(x, G B(y, z)) + B(y, G B(z, x)) + B(z, G B(x, y))` (`shearB`).

`uniqueShear` (Lemma 7.5 of the paper): there is a smooth `G : Ω → L(W, V)` with
`D³f(s) + Λ_{B(s)}(G(s)) = 0` at every `s ∈ Ω`, and any two maps with this property agree on `Ω`.

The proof follows the paper. Pointwise, differentiating `Q_{B(s)}(B(s)(x, x)) = 0` (with the
smooth family of quadrics of `Symbol.quadricChoice`, a nonzero multiple of the transported
determinant at model tensors) gives the hypothesis of `shear_exists` in model coordinates;
uniqueness is `shear_injective`. Smoothness: the linear system `G ↦ Λ_{B(s)}(G)`, evaluated on
basis triples, has smooth coefficients and is injective, so its solution is smooth
(`FiniteTests.smoothNormalizedChoice`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Parallel

open CompositionAlgebra ProjectiveFaces.SpinBasic Module ProjectiveFaces.Symbol
  ProjectiveFaces.FiniteTests Filter Topology
open scoped ContDiff

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- `Λ_B(G)(x, y, z) = B(x, G B(y, z)) + B(y, G B(z, x)) + B(z, G B(x, y))`: the change of the
covariant derivative of the second fundamental form `B` when the normal complement is sheared by
`G`. -/
def shearB (B : V →L[ℝ] V →L[ℝ] W) (G : W →L[ℝ] V) (x y z : V) : W :=
  B x (G (B y z)) + B y (G (B z x)) + B z (G (B x y))

theorem shearB_sub (B : V →L[ℝ] V →L[ℝ] W) (G G' : W →L[ℝ] V) (x y z : V) :
    shearB B (G - G') x y z = shearB B G x y z - shearB B G' x y z := by
  simp only [shearB, sub_apply, map_sub]; abel

/-- `Λ_B(G)` as an algebraic trilinear map. -/
def shearT (B : V →L[ℝ] V →L[ℝ] W) (G : W →L[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W where
  toFun x := LinearMap.mk₂ ℝ (fun y z => shearB B G x y z)
    (fun y y' z => by simp only [shearB, map_add, add_apply]; abel)
    (fun r y z => by simp only [shearB, map_smul, smul_apply, smul_add])
    (fun y z z' => by simp only [shearB, map_add, add_apply]; abel)
    (fun r y z => by simp only [shearB, map_smul, smul_apply, smul_add])
  map_add' x x' := by
    refine LinearMap.ext fun y => LinearMap.ext fun z => ?_
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, shearB, map_add,
      add_apply]
    abel
  map_smul' r x := by
    refine LinearMap.ext fun y => LinearMap.ext fun z => ?_
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, shearB, map_smul,
      smul_apply, smul_add, RingHom.id_apply]

/-- A trilinear identity on basis triples extends to all triples. -/
theorem shearB_eq_zero_of_basis {ι : Type*} (b : Basis ι ℝ V) (B : V →L[ℝ] V →L[ℝ] W)
    (G : W →L[ℝ] V) (h : ∀ i j k, shearB B G (b i) (b j) (b k) = 0) (x y z : V) :
    shearB B G x y z = 0 := by
  have hT : shearT B G = 0 :=
    b.ext fun i => b.ext fun j => b.ext fun k => h i j k
  have := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hT x) y) z
  simpa [shearT] using this

/-- In model coordinates, `Λ_B(G)` is `Λ_J` of the transported map `γ ∘ G ∘ h`. -/
theorem shearB_model (γ : V ≃ₗ[ℝ] C × C) (h : Herm2 C ≃ₗ[ℝ] W) (B : V →L[ℝ] V →L[ℝ] W)
    (hB : ∀ x y, B x y = h (Jpair (γ x) (γ y))) (G : W →L[ℝ] V) (x y z : V) :
    shearB B G x y z = h (shear ((γ.toLinearMap ∘ₗ (G : W →ₗ[ℝ] V)) ∘ₗ h.toLinearMap)
      (γ x) (γ y) (γ z)) := by
  simp only [shearB, shear, hB, map_add, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe]

/-- **Pointwise uniqueness.** At a tensor of model type, `Λ_B(G) = 0` forces `G = 0`. -/
theorem shearB_injective (hC : 2 ≤ finrank ℝ C) {B : V →L[ℝ] V →L[ℝ] W}
    (hB : IsModelType C B) (G : W →L[ℝ] V) (h0 : ∀ x y z, shearB B G x y z = 0) : G = 0 := by
  have := nontrivial_of_two_le hC
  obtain ⟨γ, h, hB⟩ := hB
  set G' : Herm2 C →ₗ[ℝ] C × C := (γ.toLinearMap ∘ₗ (G : W →ₗ[ℝ] V)) ∘ₗ h.toLinearMap
  have hs : ∀ a b c, shear G' a b c = 0 := by
    intro a b c
    have e := h0 (γ.symm a) (γ.symm b) (γ.symm c)
    rw [shearB_model γ h B hB G] at e
    simpa using e
  have hG' := shear_injective G' hs
  ext1 w
  have e := LinearMap.congr_fun hG' (h.symm w)
  simp only [G', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    ContinuousLinearMap.coe_coe, LinearMap.zero_apply] at e
  simpa using e

/-- Derivative of `s ↦ B(s)(y, z)`. -/
theorem hasFDerivAt_apply2 {B : V → V →L[ℝ] V →L[ℝ] W} {D : V →L[ℝ] V →L[ℝ] V →L[ℝ] W}
    {s₀ : V} (hB : HasFDerivAt B D s₀) (y z : V) :
    HasFDerivAt (fun s => B s y z)
      (((ContinuousLinearMap.apply ℝ W z).comp
        (ContinuousLinearMap.apply ℝ (V →L[ℝ] W) y)).comp D) s₀ := by
  have := (hB.clm_apply (hasFDerivAt_const y s₀)).clm_apply (hasFDerivAt_const z s₀)
  convert this using 1
  ext x
  simp

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- **Pointwise existence.** At each point of `Ω` there is a linear `G` with
`D³f(s) + Λ_{B(s)}(G) = 0`. -/
theorem shear_exists_at (hC : 2 ≤ finrank ℝ C) {Ω : Set V} (hΩ : IsOpen Ω) {f : V → W}
    (hf : ContDiffOn ℝ ∞ f Ω)
    (htype : ∀ s ∈ Ω, IsModelType C (fderiv ℝ (fderiv ℝ f) s)) {s₀ : V} (hs₀ : s₀ ∈ Ω) :
    ∃ G : W →L[ℝ] V, ∀ x y z : V,
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) s₀ x y z +
        shearB (fderiv ℝ (fderiv ℝ f) s₀) G x y z = 0 := by
  have := nontrivial_of_two_le hC
  set B := fderiv ℝ (fderiv ℝ f) with hBdef
  have hf1 : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).1 hf).2
  have hB : ContDiffOn ℝ ∞ B Ω := ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).1 hf1).2
  have hBa : ContDiffAt ℝ ∞ B s₀ := hB.contDiffAt (hΩ.mem_nhds hs₀)
  have hBd : HasFDerivAt B (fderiv ℝ B s₀) s₀ :=
    (hBa.differentiableAt (by simp)).hasFDerivAt
  set D3 := fderiv ℝ B s₀ with hD3
  -- symmetry of the third derivative
  have sym12 : ∀ x y z, D3 x y z = D3 y x z := by
    intro x y z
    have hs := (hf1.contDiffAt (hΩ.mem_nhds hs₀)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
    rw [hs x y]
  have hBsymm : ∀ s ∈ Ω, ∀ y z, B s y z = B s z y := by
    intro s hs y z
    obtain ⟨γ, h, hm⟩ := htype s hs
    rw [hm, hm, Jpair_symm]
  have sym23 : ∀ x y z, D3 x y z = D3 x z y := by
    intro x y z
    have h1 := hasFDerivAt_apply2 hBd y z
    have h2 := (hasFDerivAt_apply2 hBd z y).congr_of_eventuallyEq
      (Filter.mem_of_superset (hΩ.mem_nhds hs₀) fun s hs => hBsymm s hs y z)
    have := congrArg (fun L => L x) (h1.unique h2)
    simpa using this
  -- the family of quadrics
  obtain ⟨γ, h, hm⟩ := htype s₀ hs₀
  obtain ⟨U, hU, hBU, q, hq, hqprop⟩ := quadricChoice hC (B s₀) ⟨γ, h, hm⟩
  obtain ⟨κ, hκ, hqκ⟩ := hqprop (B s₀) hBU γ h hm
  have hqd : HasFDerivAt q (fderiv ℝ q (B s₀)) (B s₀) :=
    ((hq.contDiffAt (hU.mem_nhds hBU)).differentiableAt (by simp)).hasFDerivAt
  set q' := fderiv ℝ q (B s₀)
  -- differentiate `q(B s)(B s x x, B s x x) = 0`
  have hderiv : ∀ x y : V,
      q (B s₀) (B s₀ x x) (D3 y x x) + q (B s₀) (D3 y x x) (B s₀ x x) +
        q' (D3 y) (B s₀ x x) (B s₀ x x) = 0 := by
    intro x y
    have hqB : HasFDerivAt (fun s => q (B s)) (q'.comp D3) s₀ := by
      exact (hqd.differentiableAt.comp s₀ hBd.differentiableAt).hasFDerivAt.congr_fderiv
        (by rw [fderiv_comp s₀ hqd.differentiableAt hBd.differentiableAt, hqd.fderiv,
          hBd.fderiv])
    have hu := hasFDerivAt_apply2 hBd x x
    have hφ := (hqB.clm_apply hu).clm_apply hu
    have hev : (fun s => q (B s) (B s x x) (B s x x)) =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := by
      have h1 : ∀ᶠ s in 𝓝 s₀, B s ∈ U :=
        hBa.continuousAt.preimage_mem_nhds (hU.mem_nhds hBU)
      filter_upwards [h1, hΩ.mem_nhds hs₀] with s hsU hsΩ
      obtain ⟨γs, hs', hms⟩ := htype s hsΩ
      obtain ⟨κs, -, hqs⟩ := hqprop (B s) hsU γs hs' hms
      rw [hms x x, Jpair_self, hqs, beta_self, det_J, mul_zero]
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) s₀).congr_of_eventuallyEq hev
    have := congrArg (fun L => L y) (hφ.unique h0)
    simp only [add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
      zero_apply] at this
    linear_combination this
  -- model coordinates
  let P' : (C × C) →ₗ[ℝ] (C × C) →ₗ[ℝ] (C × C) →ₗ[ℝ] Herm2 C :=
    { toFun := fun a => LinearMap.mk₂ ℝ
        (fun b c => h.symm (D3 (γ.symm a) (γ.symm b) (γ.symm c)))
        (fun b b' c => by simp) (fun r b c => by simp) (fun b c c' => by simp)
        (fun r b c => by simp)
      map_add' := fun a a' => LinearMap.ext fun b => LinearMap.ext fun c => by simp
      map_smul' := fun r a => LinearMap.ext fun b => LinearMap.ext fun c => by simp }
  have hP' : ∀ a b c, P' a b c = h.symm (D3 (γ.symm a) (γ.symm b) (γ.symm c)) :=
    fun _ _ _ => rfl
  let S : Herm2 C →ₗ[ℝ] Herm2 C →ₗ[ℝ] Dual ℝ (C × C) :=
    LinearMap.mk₂ ℝ
      (fun n m =>
        { toFun := fun y => -κ⁻¹ * q' (D3 (γ.symm y)) (h n) (h m)
          map_add' := fun y y' => by simp; ring
          map_smul' := fun r y => by simp; ring })
      (fun n n' m => LinearMap.ext fun y => by simp; ring)
      (fun r n m => LinearMap.ext fun y => by simp; ring)
      (fun n m m' => LinearMap.ext fun y => by simp; ring)
      (fun r n m => LinearMap.ext fun y => by simp; ring)
  have hS : ∀ x y, 2 * beta (J x) (P' x x y) = S (J x) (J x) y := by
    intro a y'
    have e := hderiv (γ.symm a) (γ.symm y')
    have hxx : B s₀ (γ.symm a) (γ.symm a) = h (J a) := by
      rw [hm, LinearEquiv.apply_symm_apply, Jpair_self]
    have hP : D3 (γ.symm y') (γ.symm a) (γ.symm a) = h (P' a a y') := by
      rw [hP', LinearEquiv.apply_symm_apply, sym12, sym23, sym12]
    rw [hxx, hP, hqκ, hqκ, beta_symm (P' a a y')] at e
    simp only [S, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
    field_simp
    linear_combination e
  obtain ⟨G', hG'⟩ := shear_exists hC P'
    (fun a b c => by simp only [hP', sym12])
    (fun a b c => by simp only [hP', sym23]) S hS
  let G : W →L[ℝ] V := LinearMap.toContinuousLinearMap
    ((γ.symm.toLinearMap ∘ₗ G') ∘ₗ h.symm.toLinearMap)
  have hGG : (γ.toLinearMap ∘ₗ (G : W →ₗ[ℝ] V)) ∘ₗ h.toLinearMap = G' := by
    refine LinearMap.ext fun n => ?_
    simp [G]
  refine ⟨G, fun x y z => ?_⟩
  rw [shearB_model γ h (B s₀) hm G, hGG]
  have hD : D3 x y z = h (P' (γ x) (γ y) (γ z)) := by simp [hP']
  rw [hD, ← map_add, hG', map_zero]

/-- **Lemma 7.5 (unique correction).** Let `f` be smooth on an open set `Ω` of a
finite-dimensional real space `V`, with values in a finite-dimensional space `W`, and suppose
that its Hessian `B(s) = D²f(s)` has model type `C` at every `s ∈ Ω`, where `C` is a real
composition algebra of dimension at least two. Then there is a smooth map `G : Ω → L(W, V)` with
`D³f(s) + Λ_{B(s)}(G(s)) = 0` on `Ω`, and any two maps with this property agree on `Ω`. -/
theorem uniqueShear (hC : 2 ≤ finrank ℝ C) {Ω : Set V} (hΩ : IsOpen Ω) {f : V → W}
    (hf : ContDiffOn ℝ ∞ f Ω)
    (htype : ∀ s ∈ Ω, IsModelType C (fderiv ℝ (fderiv ℝ f) s)) :
    (∃ G : V → W →L[ℝ] V, ContDiffOn ℝ ∞ G Ω ∧ ∀ s ∈ Ω, ∀ x y z : V,
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) s x y z +
          shearB (fderiv ℝ (fderiv ℝ f) s) (G s) x y z = 0) ∧
    ∀ G₁ G₂ : V → W →L[ℝ] V,
      (∀ s ∈ Ω, ∀ x y z : V, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) s x y z +
          shearB (fderiv ℝ (fderiv ℝ f) s) (G₁ s) x y z = 0) →
      (∀ s ∈ Ω, ∀ x y z : V, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) s x y z +
          shearB (fderiv ℝ (fderiv ℝ f) s) (G₂ s) x y z = 0) →
      ∀ s ∈ Ω, G₁ s = G₂ s := by
  classical
  set B := fderiv ℝ (fderiv ℝ f) with hBdef
  -- uniqueness
  have huniq : ∀ s ∈ Ω, ∀ G₁ G₂ : W →L[ℝ] V,
      (∀ x y z : V, fderiv ℝ B s x y z + shearB (B s) G₁ x y z = 0) →
      (∀ x y z : V, fderiv ℝ B s x y z + shearB (B s) G₂ x y z = 0) → G₁ = G₂ := by
    intro s hs G₁ G₂ h1 h2
    have := shearB_injective hC (htype s hs) (G₁ - G₂) (fun x y z => by
      rw [shearB_sub]
      have e1 := h1 x y z; have e2 := h2 x y z
      rw [← sub_eq_zero.mpr (show shearB (B s) G₁ x y z = shearB (B s) G₂ x y z from by
        rw [← add_right_inj (fderiv ℝ B s x y z), e1, e2])])
    exact sub_eq_zero.mp this
  refine ⟨?_, fun G₁ G₂ h1 h2 s hs => huniq s hs (G₁ s) (G₂ s) (h1 s hs) (h2 s hs)⟩
  -- the pointwise solution
  have hex := fun s (hs : s ∈ Ω) => shear_exists_at hC hΩ hf htype hs
  let Gf : V → W →L[ℝ] V := fun s => if hs : s ∈ Ω then Classical.choose (hex s hs) else 0
  have hGf : ∀ s ∈ Ω, ∀ x y z : V, fderiv ℝ B s x y z + shearB (B s) (Gf s) x y z = 0 := by
    intro s hs
    simp only [Gf, hs, dite_true]
    exact Classical.choose_spec (hex s hs)
  refine ⟨Gf, ?_, hGf⟩
  -- smoothness
  have hf1 : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).1 hf).2
  have hB : ContDiffOn ℝ ∞ B Ω := ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).1 hf1).2
  let b := Module.finBasis ℝ V
  let ι := Fin (finrank ℝ V) × Fin (finrank ℝ V) × Fin (finrank ℝ V)
  let Lmap : V → (W →L[ℝ] V) →L[ℝ] (ι → W) := fun s => LinearMap.toContinuousLinearMap
    { toFun := fun G i => shearB (B s) G (b i.1) (b i.2.1) (b i.2.2)
      map_add' := fun G G' => by
        funext i; simp only [shearB, add_apply, map_add, Pi.add_apply]; abel
      map_smul' := fun r G => by
        funext i
        simp only [shearB, smul_apply, map_smul, Pi.smul_apply, smul_add,
          RingHom.id_apply] }
  have hLapp : ∀ s G i, Lmap s G i = shearB (B s) G (b i.1) (b i.2.1) (b i.2.2) :=
    fun _ _ _ => rfl
  let yfun : V → ι → W := fun s i => -(fderiv ℝ B s (b i.1) (b i.2.1) (b i.2.2))
  have hL : ContDiffOn ℝ ∞ Lmap Ω := by
    intro s hs
    have hBa : ContDiffAt ℝ ∞ B s := hB.contDiffAt (hΩ.mem_nhds hs)
    refine (contDiffAt_of_clm_apply fun G => ?_).contDiffWithinAt
    have hfun : (fun s => Lmap s G) = fun s i => shearB (B s) G (b i.1) (b i.2.1) (b i.2.2) :=
      rfl
    rw [hfun]
    refine contDiffAt_pi.2 fun i => ?_
    have t : ∀ x y z : V, ContDiffAt ℝ ∞ (fun s => B s x (G (B s y z))) s := by
      intro x y z
      exact (hBa.clm_apply contDiffAt_const).clm_apply
        (contDiffAt_const.clm_apply
          ((hBa.clm_apply contDiffAt_const).clm_apply contDiffAt_const))
    exact ((t _ _ _).add (t _ _ _)).add (t _ _ _)
  have hBdiff : ∀ s ∈ Ω, HasFDerivAt B (fderiv ℝ B s) s := fun s hs =>
    ((hB.contDiffAt (hΩ.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
  have hy : ContDiffOn ℝ ∞ yfun Ω := by
    have hg : ∀ i : ι, ContDiffOn ℝ ∞
        (fun s => -(fderiv ℝ (fun s => B s (b i.2.1) (b i.2.2)) s (b i.1))) Ω := by
      intro i
      have h1 : ContDiffOn ℝ ∞ (fun s => B s (b i.2.1) (b i.2.2)) Ω :=
        (hB.clm_apply contDiffOn_const).clm_apply contDiffOn_const
      have h2 := ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).1 h1).2
      exact (h2.clm_apply contDiffOn_const).neg
    refine (contDiffOn_pi.2 hg).congr fun s hs => ?_
    funext i
    simp only [yfun]
    rw [(hasFDerivAt_apply2 (hBdiff s hs) (b i.2.1) (b i.2.2)).fderiv]
    rfl
  intro s₀ hs₀
  have hinj : Function.Injective (Lmap s₀) := by
    intro G₁ G₂ hG
    have h0 : ∀ i j k, shearB (B s₀) (G₁ - G₂) (b i) (b j) (b k) = 0 := by
      intro i j k
      have := congrFun hG (i, j, k)
      rw [hLapp, hLapp] at this
      rw [shearB_sub, this, sub_self]
    exact sub_eq_zero.mp
      (shearB_injective hC (htype s₀ hs₀) _ (shearB_eq_zero_of_basis b _ _ h0))
  obtain ⟨U, hUΩ, hU, hs₀U, X, hX, hXeq⟩ := smoothNormalizedChoice hΩ hs₀ hL hy hinj
  have hGX : ∀ s ∈ U, Gf s = X s := by
    intro s hs
    apply hXeq s hs
    funext i
    rw [hLapp]
    have := hGf s (hUΩ hs) (b i.1) (b i.2.1) (b i.2.2)
    simp only [yfun]
    exact eq_neg_of_add_eq_zero_right this
  exact ((hX.congr hGX).contDiffAt (hU.mem_nhds hs₀U)).contDiffWithinAt

end ProjectiveFaces.Parallel
