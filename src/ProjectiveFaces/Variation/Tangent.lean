module

public import ProjectiveFaces.Variation.Hessian

/-!
# Tangent vectors of an embedded `C¹` family

Let `E` be, near `g`, a `C¹` local graph `s ↦ g + A⁻¹(s, γ s)` with `γ(0) = 0`, `Dγ(0) = 0`; its
tangent space is `graphTangent A = A⁻¹(ℝ^e × 0)`, of dimension `e`.

* `tangent_of_curve`: the one-sided velocity `lim_{t → 0⁺} (c_t − g)/t` of a curve in `E` lies in the
  tangent space.
* `tangent_zero_of_min`: a continuous linear functional whose restriction to `E` is minimal at `g`
  vanishes on the tangent space (Fermat's theorem in the chart).
* `finrank_graphTangent`, `finrank_ker_add`: the dimension counts used with these facts.
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter Asymptotics ProjectiveFacesTargets ProjectiveFaces.SupportBase
  ProjectiveFaces.SupportData ProjectiveFaces.Graph
open scoped _root_.Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The tangent space of a chart has the dimension of the parameter space. -/
theorem finrank_graphTangent {e b : ℕ} (A : X ≃L[ℝ] U e × U b) :
    Module.finrank ℝ (graphTangent A) = e := by
  unfold graphTangent
  rw [LinearMap.finrank_range_of_inj]
  · simp
  · intro u w huw
    have := congrArg (fun x => (A x).1) huw
    simpa using this

/-- `t ↦ t • w t` tends to `0` along `𝓝[>] 0` when `w t` converges. -/
theorem tendsto_smul_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {w : ℝ → Y}
    {φ : Y} (hw : Tendsto w (𝓝[>] 0) (𝓝 φ)) : Tendsto (fun t => t • w t) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using ht.smul hw

/-- A function with zero derivative at `0` and value `0` there, evaluated at `t • w t` with `w t`
bounded, is `o(t)`: `t⁻¹ • γ (t • w t) → 0` as `t → 0⁺`. -/
theorem tendsto_inv_smul_of_fderiv_zero {e b : ℕ} {γ : U e → U b}
    (hd : HasFDerivAt γ (0 : U e →L[ℝ] U b) 0) (h0 : γ 0 = 0) {w : ℝ → U e} {a : U e}
    (hw : Tendsto w (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => t⁻¹ • γ (t • w t)) (𝓝[>] 0) (𝓝 0) := by
  have ho : (fun y => γ y) =o[𝓝 0] fun y => y := by
    have := hd.isLittleO
    simpa [h0] using this
  have hz : Tendsto (fun t => t • w t) (𝓝[>] 0) (𝓝 0) := tendsto_smul_zero hw
  have h1 : (fun t => γ (t • w t)) =o[𝓝[>] 0] fun t => t • w t := ho.comp_tendsto hz
  have hb : (fun t => w t) =O[𝓝[>] 0] fun _ => (1 : ℝ) := hw.isBigO_one ℝ
  have h2 : (fun t => t • w t) =O[𝓝[>] 0] fun t => t * (1 : ℝ) :=
    (isBigO_refl (fun t : ℝ => t) _).smul hb
  have h3 : (fun t => γ (t • w t)) =o[𝓝[>] 0] fun t : ℝ => t := by
    simpa using h1.trans_isBigO h2
  have h4 : (fun t => t⁻¹ • γ (t • w t)) =o[𝓝[>] 0] fun t : ℝ => t⁻¹ * t :=
    (isBigO_refl (fun t : ℝ => t⁻¹) _).smul_isLittleO h3
  have h5 : (fun t => t⁻¹ • γ (t • w t)) =o[𝓝[>] 0] fun _ : ℝ => (1 : ℝ) := by
    refine h4.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact inv_mul_cancel₀ (ne_of_gt ht)
  exact isLittleO_one_iff ℝ |>.1 h5

/-- **Velocities of curves are tangent.** If `c t ∈ E` for small `t > 0` and `(c t − g)/t → φ`,
then `φ` lies in the tangent space `A⁻¹(ℝ^e × 0)` of a `C¹` chart of `E` at `g`. -/
theorem tangent_of_curve {E : Set X} {g : X} {e b : ℕ} {A : X ≃L[ℝ] U e × U b}
    {Ω : Set (U e)} {γ : U e → U b} {W : Set X} (hg : IsGraphAt 1 E g A Ω γ W) {c : ℝ → X}
    {φ : X} (hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ E)
    (hlim : Tendsto (fun t => t⁻¹ • (c t - g)) (𝓝[>] 0) (𝓝 φ)) : (A φ).2 = 0 := by
  have hc : Tendsto c (𝓝[>] 0) (𝓝 g) := by
    have h := tendsto_smul_zero hlim
    have : Tendsto (fun t => g + t • (t⁻¹ • (c t - g))) (𝓝[>] 0) (𝓝 (g + 0)) :=
      tendsto_const_nhds.add h
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul, add_sub_cancel]
  have hW : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ W := hc.eventually (hg.2.2.2.2.2.1.mem_nhds hg.2.2.2.2.2.2.1)
  set w : ℝ → U e × U b := fun t => A (t⁻¹ • (c t - g)) with hwdef
  have hwl : Tendsto w (𝓝[>] 0) (𝓝 (A φ)) := (A.continuous.tendsto φ).comp hlim
  have hd : HasFDerivAt γ (0 : U e →L[ℝ] U b) 0 := by
    have hda := (hg.2.2.1.contDiffAt (hg.1.mem_nhds hg.2.1)).differentiableAt (by norm_num)
    rw [← hg.2.2.2.2.1]; exact hda.hasFDerivAt
  have hT := tendsto_inv_smul_of_fderiv_zero hd hg.2.2.2.1
    ((continuous_fst.tendsto _).comp hwl)
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), (w t).2 = t⁻¹ • γ (t • (w t).1) := by
    filter_upwards [hmem, hW, self_mem_nhdsWithin] with t hE hWt ht
    obtain ⟨-, hpar⟩ := IsGraphAt.coord_mem hg hE hWt
    have hA : A (c t - g) = (graphCoord g A (c t), γ (graphCoord g A (c t))) := by
      conv_lhs => rw [← hpar]
      exact A_graphParam g A γ _
    have ht0 : t ≠ 0 := ne_of_gt ht
    simp only [hwdef, map_smul, Prod.smul_fst, Prod.smul_snd, hA]
    rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
  have h2 : Tendsto (fun t => (w t).2) (𝓝[>] 0) (𝓝 0) :=
    (hT.congr' (heq.mono fun t ht => ht.symm))
  exact tendsto_nhds_unique ((continuous_snd.tendsto _).comp hwl) h2

/-- **Fermat's theorem along a chart.** A continuous linear functional `L` with `L g ≤ L x` for all
`x ∈ E` vanishes on the tangent space of every `C¹` chart of `E` at `g`. -/
theorem tangent_zero_of_min {E : Set X} {g : X} {e b : ℕ} {A : X ≃L[ℝ] U e × U b}
    {Ω : Set (U e)} {γ : U e → U b} {W : Set X} (hg : IsGraphAt 1 E g A Ω γ W) (L : X →L[ℝ] ℝ)
    (hmin : ∀ x ∈ E, L g ≤ L x) (u : U e) : L (A.symm (u, 0)) = 0 := by
  have hD := L.hasFDerivAt.comp (0 : U e) (hasFDerivAt_graphParam le_rfl hg)
  have h0 : graphParam g A γ 0 = g := graphParam_zero g A hg.2.2.2.1
  have hloc : IsLocalMin (fun s => L (graphParam g A γ s)) 0 := by
    filter_upwards [hg.1.mem_nhds hg.2.1] with s hs
    rw [h0]; exact hmin _ (IsGraphAt.param_mem hg hs).1
  have := congrArg (fun T : U e →L[ℝ] ℝ => T u) (IsLocalMin.hasFDerivAt_eq_zero hloc hD)
  simpa using this

/-- Rank–nullity for a surjection onto `ℝ^k`. -/
theorem finrank_ker_add {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (Φ : V →ₗ[ℝ] (Fin k → ℝ)) (hΦ : Function.Surjective Φ) :
    Module.finrank ℝ (LinearMap.ker Φ) + k = Module.finrank ℝ V := by
  have h := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.2 hΦ, finrank_top, Module.finrank_fin_fun] at h
  omega

/-- The coefficient space `ℝ × ℝ^N` has dimension `N + 1`. -/
theorem finrank_coeff (N : ℕ) : Module.finrank ℝ (ℝ × U N) = N + 1 := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]; ring

/-- Derivative of the linear part along `v`, as a continuous linear functional of the coefficients. -/
noncomputable def linAt {N : ℕ} (v : U N) : (ℝ × U N) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => linEval e v
      map_add' := fun e e' => by simp [linEval, add_mul, Finset.sum_add_distrib]
      map_smul' := fun t e => by simp [linEval, Finset.mul_sum, mul_assoc] }

@[simp] theorem linAt_apply {N : ℕ} (v : U N) (e : ℝ × U N) : linAt v e = linEval e v := rfl

end ProjectiveFaces.Variation
