module

public import ProjectiveFaces.Quadric.Finite
public import ProjectiveFaces.Graph.Calculus
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The first derivative of the moving quadric

Second step of the proof of the paper's Lemma 6.5. Differentiating `Q_a(π_a v) = 0` at `a = 0`
in a direction `b`, with `D²f(0)(s, b) = 2 J(s, b)` and `2 β(H, J(s, b)) = ⟨H♯ s, b⟩`
(`SpinBasic.two_beta_Jpair`), gives `Q̇₀[b](H) = 2 ⟨H♯ s, b⟩` on `P`. Hence `H♯ s = R(H)` on `P`
for a homogeneous quadratic map `R`, and `H R(H) = (det H) s = 0` there. Dividing the values on
`f(t s)` by `t⁶` gives `J(s) R(J(s)) = 0`, so `R(H) = H♯ τ(H)` for a linear map `τ`
(`Division.linearSyzygy`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Quadric

open CompositionAlgebra ProjectiveFaces.SpinBasic Filter Asymptotics Set
open scoped _root_.Topology

variable {S N : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]


/-- The map `s ↦ ⟨s, ·⟩` from `C²` to its dual, for the real inner product `ip2`. -/
def ip2L : (C × C) →ₗ[ℝ] Module.Dual ℝ (C × C) where
  toFun s :=
    { toFun := fun t => ip2 s t
      map_add' := fun t t' => ip2_add_right s t t'
      map_smul' := fun r t => ip2_smul_right r s t }
  map_add' s s' := LinearMap.ext fun t => ip2_add_left s s' t
  map_smul' r s := LinearMap.ext fun t => ip2_smul_left r s t

@[simp] theorem ip2L_apply (s t : C × C) : ip2L s t = ip2 s t := rfl

theorem ip2L_bijective [FiniteDimensional ℝ (C × C)] : Function.Bijective (ip2L (C := C)) := by
  have hinj : Function.Injective (ip2L (C := C)) := fun s s' hss =>
    eq_of_ip2_eq fun w => congrArg (fun φ : Module.Dual ℝ (C × C) => φ w) hss
  have hrank : Module.finrank ℝ (C × C) = Module.finrank ℝ (Module.Dual ℝ (C × C)) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := C × C)).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩

/-- The Riesz isomorphism `C² ≃ (C²)*`. -/
def ip2Equiv [FiniteDimensional ℝ (C × C)] : (C × C) ≃ₗ[ℝ] Module.Dual ℝ (C × C) :=
  LinearEquiv.ofBijective ip2L ip2L_bijective

theorem ip2_ip2Equiv_symm [FiniteDimensional ℝ (C × C)] (φ : Module.Dual ℝ (C × C)) (t : C × C) :
    ip2 ((ip2Equiv (C := C)).symm φ) t = φ t := by
  have := congrArg (fun ψ : Module.Dual ℝ (C × C) => ψ t) ((ip2Equiv (C := C)).apply_symm_apply φ)
  exact this

/-- Left multiplication by `n` applied to a fixed column, as a linear map of `n`. -/
def actRight (c : C × C) : Herm2 C →ₗ[ℝ] C × C where
  toFun n := act n c
  map_add' n m := act_add_left n m c
  map_smul' r n := act_smul_left r n c

/-- **The lifted null equations** (paper, proof of Lemma 6.5, second paragraph). Under the
hypotheses of `finiteQuadric`, there is a linear map `τ : N → S` such that every point
`(w, s, H)` of `P` satisfies `det H = 0` and `H♯ (s - τ H) = 0`, with `H♯` acting on `D²` by left
multiplication. -/
theorem liftedNull [Nontrivial C] [FiniteDimensional ℝ S] [FiniteDimensional ℝ N]
    (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C) {f : S → N} {U : Set S} (hU : IsOpen U)
    (hU0 : (0 : S) ∈ U) (hf : ContDiffOn ℝ 2 f U) (hf0 : f 0 = 0) (hDf : fderiv ℝ f 0 = 0)
    (hJ : ∀ s t, fderiv ℝ (fderiv ℝ f) 0 s t = (2 : ℝ) • h.symm (Jpair (γ s) (γ t)))
    {P : Set (ℝ × S × N)} (hgraph : ∀ s ∈ U, ((1 : ℝ), s, f s) ∈ P)
    (hQ : ∀ a ∈ U, ∃ Q : N →L[ℝ] N →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧ Q ≠ 0 ∧
      ∀ v ∈ P, Q (piQ f a v) (piQ f a v) = 0) :
    ∃ τ : N →L[ℝ] S, ∀ v ∈ P,
      det (h v.2.2) = 0 ∧ act (sharp (h v.2.2)) (γ (v.2.1 - τ v.2.2)) = 0 := by
  classical
  have : FiniteDimensional ℝ (C × C) := LinearEquiv.finiteDimensional γ
  obtain ⟨U', hU'U, hU'o, hU'0, q, hqc, hq0, hqa⟩ :=
    finiteQuadric γ h hU hU0 hf hf0 hDf hJ hgraph hQ
  have hfa : ContDiffAt ℝ 2 f 0 := hf.contDiffAt (hU.mem_nhds hU0)
  set D := fderiv ℝ q 0 with hD
  have hqd : HasFDerivAt q D 0 :=
    ((hqc.differentiableOn one_ne_zero 0 hU'0).differentiableAt (hU'o.mem_nhds hU'0)).hasFDerivAt
  -- `det H = 0` on `P`
  have hdet : ∀ w ∈ P, det (h w.2.2) = 0 := by
    intro w hw
    have := (hqa 0 hU'0).2.2.1 w hw
    rwa [piQ_zero hf0 hDf, hq0, beta_self] at this
  -- the derivative of `a ↦ Q_a(π_a v)` at `0`
  have hderiv : ∀ w ∈ P, ∀ b : S,
      D b w.2.2 w.2.2 = 4 * beta (h w.2.2) (Jpair (γ b) (γ w.2.1)) := by
    intro w hw b
    obtain ⟨w₁, s, H⟩ := w
    have hf1 : HasFDerivAt f (0 : S →L[ℝ] N) 0 := by
      rw [← hDf]; exact (hfa.differentiableAt (by norm_num)).hasFDerivAt
    have hf2 := ProjectiveFaces.Graph.hasFDerivAt_fderiv_of_contDiffAt hfa
    have hu : HasFDerivAt (fun a : S => s - w₁ • a) (-(w₁ • ContinuousLinearMap.id ℝ S)) 0 := by
      have := ((hasFDerivAt_id (𝕜 := ℝ) (0 : S)).const_smul w₁).const_sub s
      simpa using this
    have hπ0 := ((hf1.const_smul w₁).const_sub H).sub (hf2.clm_apply hu)
    have hπ : HasFDerivAt (fun a => piQ f a (w₁, s, H)) _ 0 := hπ0
    have hG := (hqd.clm_apply hπ).clm_apply hπ
    have hG0 : (fun a => q a (piQ f a (w₁, s, H)) (piQ f a (w₁, s, H))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hU'o.mem_nhds hU'0] with a ha
      exact (hqa a ha).2.2.1 _ hw
    have hz := hG.unique ((hasFDerivAt_const (0 : ℝ) (0 : S)).congr_of_eventuallyEq hG0)
    have hzb := congrArg (fun F : S →L[ℝ] ℝ => F b) hz
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, sub_apply, neg_apply,
      smul_apply, zero_apply, smul_zero, neg_zero,
      zero_sub, hDf, sub_zero, piQ_zero hf0 hDf, hJ, hq0, map_neg, map_smul,
      LinearEquiv.apply_symm_apply, zero_add] at hzb
    have e1 : beta (h H) (-((2 : ℝ) • Jpair (γ b) (γ s))) =
        -(2 * beta (h H) (Jpair (γ b) (γ s))) := by
      rw [← neg_smul, beta_smul_right]; ring
    rw [e1, beta_symm (Jpair _ _) (h H), smul_eq_mul] at hzb
    show D b H H = 4 * beta (h H) (Jpair (γ b) (γ s))
    linarith
  -- the quadratic map `R` with `⟨R(H), c⟩ = ½ Q̇₀[γ⁻¹ c](H)`
  let φ : Herm2 C → Herm2 C → Module.Dual ℝ (C × C) := fun n m =>
    { toFun := fun c => (1 / 2 : ℝ) * D (γ.symm c) (h.symm n) (h.symm m)
      map_add' := fun c c' => by simp only [map_add, add_apply]; ring
      map_smul' := fun r c => by
        simp only [map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hφ : ∀ n m c, φ n m c = (1 / 2 : ℝ) * D (γ.symm c) (h.symm n) (h.symm m) :=
    fun _ _ _ => rfl
  let Rb : LinearMap.BilinMap ℝ (Herm2 C) (C × C) :=
    LinearMap.mk₂ ℝ (fun n m => (ip2Equiv (C := C)).symm (φ n m))
      (fun n n' m => by
        rw [← map_add]; congr 1; refine LinearMap.ext fun c => ?_
        simp only [LinearMap.add_apply, hφ, map_add, add_apply]; ring)
      (fun r n m => by
        rw [← map_smul]; congr 1; refine LinearMap.ext fun c => ?_
        simp only [LinearMap.smul_apply, hφ, map_smul, smul_apply,
          smul_eq_mul]; ring)
      (fun n m m' => by
        rw [← map_add]; congr 1; refine LinearMap.ext fun c => ?_
        simp only [LinearMap.add_apply, hφ, map_add]; ring)
      (fun r n m => by
        rw [← map_smul]; congr 1; refine LinearMap.ext fun c => ?_
        simp only [LinearMap.smul_apply, hφ, map_smul, smul_eq_mul]; ring)
  let R : QuadraticMap ℝ (Herm2 C) (C × C) := Rb.toQuadraticMap
  have hRip : ∀ n c, ip2 (R n) c = (1 / 2 : ℝ) * D (γ.symm c) (h.symm n) (h.symm n) := by
    intro n c
    simp only [R, LinearMap.BilinMap.toQuadraticMap_apply, Rb, LinearMap.mk₂_apply,
      ip2_ip2Equiv_symm, hφ]
  have hip0 : ∀ c : C × C, ip2 0 c = 0 := fun c => by
    simpa using ip2_smul_left (0 : ℝ) (0 : C × C) c
  -- `H♯ s = R(H)` on `P`
  have hRP : ∀ w ∈ P, R (h w.2.2) = act (sharp (h w.2.2)) (γ w.2.1) := by
    intro w hw
    refine eq_of_ip2_eq fun c => ?_
    rw [hRip, LinearEquiv.symm_apply_apply, hderiv w hw, ← two_beta_Jpair,
      LinearEquiv.apply_symm_apply, Jpair_symm]
    ring
  -- `J(c) R(J(c)) = 0`
  have hRnull : ∀ c : C × C, act (J c) (R (J c)) = 0 := by
    intro c
    set s := γ.symm c with hs
    refine eq_of_ip2_eq fun c' => ?_
    rw [hip0]
    let ℓ : N →ₗ[ℝ] S := γ.symm.toLinearMap ∘ₗ actRight c' ∘ₗ h.toLinearMap
    have hℓ : ∀ x, ℓ x = γ.symm (act (h x) c') := fun _ => rfl
    let g : N → ℝ := fun x => (1 / 2 : ℝ) * D (ℓ x) x x
    have hgc : Continuous g :=
      continuous_const.mul (((D.continuous.comp (LinearMap.continuous_of_finiteDimensional ℓ)).clm_apply
        continuous_id).clm_apply continuous_id)
    have hgF : ∀ x, g x = ip2 (act (h x) (R (h x))) c' := by
      intro x
      rw [ip2_symm, ← act_symm, ip2_symm, hRip, LinearEquiv.symm_apply_apply]
      rfl
    -- vanishing on scaled graph values
    have hk : Tendsto (fun t : ℝ => t • s) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t • s) (𝓝 0) (𝓝 ((0 : ℝ) • s)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hvan : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g ((t ^ 2)⁻¹ • f (t • s)) = 0 := by
      filter_upwards [hk (hU.mem_nhds hU0)] with t ht
      have hP := hgraph _ ht
      rw [hgF, map_smul, QuadraticMap.map_smul, act_smul_left, act_smul_right, hRP _ hP,
        act_act_sharp, hdet _ hP]
      simp [hip0]
    have hlim := (hgc.tendsto _).comp (rayLimit γ h hfa hf0 hDf hJ s)
    have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hvan.mono fun t ht => ht.symm))
    rw [hgF, LinearEquiv.apply_symm_apply, hs, LinearEquiv.apply_symm_apply] at h0
    exact h0
  obtain ⟨τ₀, hτ₀⟩ := ProjectiveFaces.Division.linearSyzygy R hRnull
  refine ⟨LinearMap.toContinuousLinearMap (γ.symm.toLinearMap ∘ₗ τ₀ ∘ₗ h.toLinearMap),
    fun w hw => ⟨hdet w hw, ?_⟩⟩
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, map_sub, LinearEquiv.apply_symm_apply, act_sub_right]
  rw [← hτ₀, hRP w hw, sub_self]

end ProjectiveFaces.Quadric
