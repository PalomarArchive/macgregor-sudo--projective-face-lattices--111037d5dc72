module

public import ProjectiveFaces.Symbol.System
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Construction of the tensor system

Near a bilinear map `B₀ : V →L V →L W` of model type `C` (`dim C ≥ 2`) we choose, smoothly in
`B`,

* a symmetric bilinear form `q B` on `W`, normalized by `q B (w₀, w₀) = 1` and
  `q B (B(xᵢ,xᵢ), B(xᵢ,xᵢ)) = 0` at finitely many points `xᵢ` (`quadricChoice`); at every `B` of
  model type through `h` it is a nonzero multiple of the bilinear form `β` of the determinant
  transported by `h`, because a quadratic form vanishing on the null cone is a multiple of the
  determinant (`Division.nullQuadratic`);
* a right inverse `R B` of `c ↦ ∑ₖ cₖ B(aₖ, bₖ)` for finitely many pairs whose `B₀`-values form a
  basis of `W` (`pairChoice`).

With points `y_j` unisolvent for quartic forms these data give the system map of
`Symbol.System`, and `tensorSystem` collects its properties: it is `C^∞`, vanishes at every
Hessian whose first component has model type and whose second component factors through the
first, and its derivative there is injective on rank-one tensors (`symbolInjective`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Symbol

open CompositionAlgebra ProjectiveFaces.SpinBasic ProjectiveFaces.FiniteTests Module
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]
variable {W W' E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
  [FiniteDimensional ℝ E]

theorem beta_one_one : beta (one : Herm2 C) one = 1 := by
  simp [beta, one]

/-- In finite dimensions a family of continuous linear maps is `C^n` at a point as soon as all
its applications are (`contDiffWithinAt_clm_apply`). -/
theorem contDiffAt_of_clm_apply {D X Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : D → X →L[ℝ] Y} {p : D}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun p => f p v) p) : ContDiffAt ℝ ∞ f p := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  exact fun v => (h v).contDiffWithinAt

/-- The system map is `C^∞` at every point where `q` and `R` are. -/
theorem systemMap_contDiffAt {N r : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (e : E ≃L[ℝ] W × W') (ι : ((Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W')) ≃L[ℝ] G)
    (y : Fin N → V) (q : (V →L[ℝ] V →L[ℝ] W) → W →L[ℝ] W →L[ℝ] ℝ)
    (R : (V →L[ℝ] V →L[ℝ] W) → W →L[ℝ] (Fin r → ℝ)) (a b : Fin r → V)
    (H : V →L[ℝ] V →L[ℝ] E) (hq : ContDiffAt ℝ ∞ q (bPart e H))
    (hR : ContDiffAt ℝ ∞ R (bPart e H)) :
    ContDiffAt ℝ ∞ (systemMap e ι y q R a b) H := by
  have hb : ContDiffAt ℝ ∞ (fun H => bPart e H) H :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E)
      (F := V →L[ℝ] V →L[ℝ] W) (bPart e)).contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun H => cPart e H) H :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E)
      (F := V →L[ℝ] V →L[ℝ] W') (cPart e)).contDiffAt
  have hq' : ContDiffAt ℝ ∞ (fun H => q (bPart e H)) H :=
    ContDiffAt.comp (E := V →L[ℝ] V →L[ℝ] E) (F := V →L[ℝ] V →L[ℝ] W) H hq hb
  have hR' : ContDiffAt ℝ ∞ (fun H => R (bPart e H)) H :=
    ContDiffAt.comp (E := V →L[ℝ] V →L[ℝ] E) (F := V →L[ℝ] V →L[ℝ] W) H hR hb
  have hbxx : ∀ x x' : V, ContDiffAt ℝ ∞ (fun H => bPart e H x x') H := fun x x' =>
    ContDiffAt.clm_apply (ContDiffAt.clm_apply hb contDiffAt_const) contDiffAt_const
  have hcxx : ∀ x x' : V, ContDiffAt ℝ ∞ (fun H => cPart e H x x') H := fun x x' =>
    ContDiffAt.clm_apply (ContDiffAt.clm_apply hc contDiffAt_const) contDiffAt_const
  have h1 : ContDiffAt ℝ ∞ (fun H : V →L[ℝ] V →L[ℝ] E => fun j =>
      q (bPart e H) (bPart e H (y j) (y j)) (bPart e H (y j) (y j))) H := by
    refine contDiffAt_pi.2 fun j => ?_
    exact ContDiffAt.clm_apply (ContDiffAt.clm_apply hq' (hbxx _ _)) (hbxx _ _)
  have hΨ : ContDiffAt ℝ ∞ (fun H => pairSys a b (cPart e H)) H := by
    refine contDiffAt_of_clm_apply fun c => ?_
    simp only [pairSys_apply]
    exact ContDiffAt.sum fun k _ => contDiffAt_const.smul (hcxx _ _)
  have hK := ContDiffAt.clm_comp hΨ hR'
  have h2 : ContDiffAt ℝ ∞ (fun H => cPart e H -
      postLL ((pairSys a b (cPart e H)).comp (R (bPart e H))) (bPart e H)) H := by
    refine contDiffAt_of_clm_apply fun x => contDiffAt_of_clm_apply fun x' => ?_
    simp only [sub_apply, postLL_apply]
    exact (hcxx x x').sub (ContDiffAt.clm_apply hK (hbxx x x'))
  have h12 := ContDiffAt.prodMk h1 h2
  exact ContDiffAt.comp (E := V →L[ℝ] V →L[ℝ] E)
    (F := (Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W')) H
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W')) (F := G)
      (ι : (Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W') →L[ℝ] G)).contDiffAt h12

/-- A symmetric form vanishing on the diagonal vanishes. -/
theorem form_eq_zero_of_diag {s : W →L[ℝ] W →L[ℝ] ℝ} (hs : ∀ w w', s w w' = s w' w)
    (h : ∀ w, s w w = 0) : s = 0 := by
  ext w w'
  have h1 := h (w + w')
  simp only [map_add, add_apply, h w, h w', zero_add, add_zero] at h1
  have h2 := hs w w'
  simp only [zero_apply]
  linarith

/-- The form `β ∘ (h⁻¹ × h⁻¹)` on `W`. -/
def betaW (h : Herm2 C ≃ₗ[ℝ] W) : W →L[ℝ] W →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (W →L[ℝ] ℝ)).toLinearMap ∘ₗ
      ((LinearMap.mk₂ ℝ (fun n m : Herm2 C => beta n m)
        (fun n n' m => by rw [beta_symm, beta_add_right, beta_symm m, beta_symm m n'])
        (fun c n m => by rw [beta_symm, beta_smul_right, beta_symm, smul_eq_mul])
        (fun n m m' => beta_add_right n m m')
        (fun c n m => by rw [beta_smul_right, smul_eq_mul])).compl₁₂
          (h.symm : W →ₗ[ℝ] Herm2 C) (h.symm : W →ₗ[ℝ] Herm2 C)))

@[simp] theorem betaW_apply (h : Herm2 C ≃ₗ[ℝ] W) (w w' : W) :
    betaW h w w' = beta (h.symm w) (h.symm w') := rfl

set_option maxHeartbeats 1000000 in
/-- **Smooth choice of the quadric.** Near a bilinear map `B₀` of model type `C`
(`dim C ≥ 2`) there is a `C^∞` family `q B` of bilinear forms on `W` such that at every `B` of
model type through `h` the form `q B` is a nonzero multiple of `β` transported by `h`. The form
is normalized by `q B (w₀, w₀) = 1`, by its vanishing on finitely many diagonal values
`B(xᵢ, xᵢ)` and by symmetry; the normalization is inverted smoothly (`invertMinor`), and its
injectivity at `B₀` is the uniqueness of the quadric through the null cone
(`Division.nullQuadratic`). -/
theorem quadricChoice (hC : 2 ≤ finrank ℝ C) (B₀ : V →L[ℝ] V →L[ℝ] W)
    (hB₀ : IsModelType C B₀) :
    ∃ U : Set (V →L[ℝ] V →L[ℝ] W), IsOpen U ∧ B₀ ∈ U ∧
      ∃ q : (V →L[ℝ] V →L[ℝ] W) → W →L[ℝ] W →L[ℝ] ℝ, ContDiffOn ℝ ∞ q U ∧
        ∀ B ∈ U, ∀ (γ : V ≃ₗ[ℝ] C × C) (h : Herm2 C ≃ₗ[ℝ] W),
          (∀ x x', B x x' = h (Jpair (γ x) (γ x'))) →
          ∃ κ : ℝ, κ ≠ 0 ∧ ∀ n m, q B (h n) (h m) = κ * beta n m := by
  have : Nontrivial C := nontrivial_of_two_le hC
  obtain ⟨γ₀, h₀, hB0⟩ := hB₀
  set w₀ : W := h₀ one with hw₀
  let Ψ₀ : (W →L[ℝ] W →L[ℝ] ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun s x => s (B₀ x x) (B₀ x x)
      map_add' := fun s t => rfl
      map_smul' := fun c s => rfl }
  obtain ⟨k, xs, hxs⟩ := independentTests (LinearMap.range Ψ₀)
  set d := finrank ℝ (W →L[ℝ] W →L[ℝ] ℝ) with hd
  let ιs : (W →L[ℝ] W →L[ℝ] ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (E := W →L[ℝ] W →L[ℝ] ℝ) (F := Fin d → ℝ)
      (Module.finrank_fin_fun ℝ).symm
  let Lraw : (V →L[ℝ] V →L[ℝ] W) →
      (W →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] ℝ × (Fin k → ℝ) × (Fin d → ℝ) := fun B =>
    ((ContinuousLinearMap.apply ℝ ℝ w₀).comp (ContinuousLinearMap.apply ℝ (W →L[ℝ] ℝ) w₀)).prod
      ((ContinuousLinearMap.pi fun i => (ContinuousLinearMap.apply ℝ ℝ (B (xs i) (xs i))).comp
          (ContinuousLinearMap.apply ℝ (W →L[ℝ] ℝ) (B (xs i) (xs i)))).prod
        ((ιs : (W →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] (Fin d → ℝ)).comp (ContinuousLinearMap.id ℝ _ -
          (ContinuousLinearMap.flipₗᵢ ℝ W W ℝ).toContinuousLinearMap)))
  let Lm : (V →L[ℝ] V →L[ℝ] W) → (Fin d → ℝ) →L[ℝ] ℝ × (Fin k → ℝ) × (Fin d → ℝ) :=
    fun B => (Lraw B).comp (ιs.symm : (Fin d → ℝ) →L[ℝ] (W →L[ℝ] W →L[ℝ] ℝ))
  have hLm : ∀ B v, Lm B v = (ιs.symm v w₀ w₀,
      fun i => ιs.symm v (B (xs i) (xs i)) (B (xs i) (xs i)),
      ιs (ιs.symm v - (ιs.symm v).flip)) := fun B v => rfl
  have hsmooth : ContDiff ℝ ∞ Lm := by
    refine contDiff_clm_apply_iff.2 fun v => ?_
    simp only [hLm]
    refine contDiff_const.prodMk (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_const)
    let ev : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] W := (ContinuousLinearMap.apply ℝ W (xs i)).comp
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] W) (xs i))
    have hev : ContDiff ℝ ∞ (fun B : V →L[ℝ] V →L[ℝ] W => B (xs i) (xs i)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] W) (F := W) ev
    exact (contDiff_const.clm_apply hev).clm_apply hev
  have hinj0 : Function.Injective (Lm B₀) := by
    refine (injective_iff_map_eq_zero (Lm B₀)).2 fun v hv => ?_
    set s := ιs.symm v with hs
    rw [hLm] at hv
    simp only [Prod.mk_eq_zero] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have hsym : ∀ w w', s w w' = s w' w := by
      have h3' : s - s.flip = 0 := by simpa using h3
      intro w w'
      have := congrArg (fun T : W →L[ℝ] W →L[ℝ] ℝ => T w w') h3'
      simpa [sub_eq_zero] using this
    have hdiag : ∀ x, s (B₀ x x) (B₀ x x) = 0 := by
      have := hxs (Ψ₀ s) ⟨s, rfl⟩ (fun i => congrFun h2 i)
      exact fun x => congrFun this x
    let Q : QuadraticMap ℝ (Herm2 C) ℝ := LinearMap.BilinMap.toQuadraticMap
      ((ContinuousLinearMap.toLinearMap₁₂ s).compl₁₂ (h₀ : Herm2 C →ₗ[ℝ] W)
        (h₀ : Herm2 C →ₗ[ℝ] W))
    have hQ : ∀ t, Q (J t) = 0 := by
      intro t
      have := hdiag (γ₀.symm t)
      rw [hB0, Jpair_self, LinearEquiv.apply_symm_apply] at this
      simpa [Q] using this
    have hn := Division.nullQuadratic Q hQ
    have hdW : ∀ w, s w w = 0 := by
      intro w
      have := hn (h₀.symm w)
      change s (h₀ (h₀.symm w)) (h₀ (h₀.symm w)) = s (h₀ one) (h₀ one) * det (h₀.symm w) at this
      rw [LinearEquiv.apply_symm_apply] at this
      rw [this]
      exact mul_eq_zero_of_left h1 _
    have hs0 : s = 0 := form_eq_zero_of_diag hsym hdW
    have : v = ιs s := by rw [hs, ContinuousLinearEquiv.apply_symm_apply]
    rw [this, hs0, map_zero]
  obtain ⟨U, -, hU, hB₀U, R₁, hR₁, hR₁p⟩ :=
    invertMinor isOpen_univ (Set.mem_univ B₀) hsmooth.contDiffOn hinj0
  refine ⟨U, hU, hB₀U, fun B => ιs.symm (R₁ B (1, 0, 0)), ?_, ?_⟩
  · exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Fin d → ℝ)
      (F := W →L[ℝ] W →L[ℝ] ℝ) (ιs.symm : (Fin d → ℝ) →L[ℝ] (W →L[ℝ] W →L[ℝ] ℝ))).comp_contDiffOn
      (hR₁.clm_apply contDiffOn_const)
  · intro B hB γ h hBm
    set βh := betaW h with hβh
    have hβsym : βh - βh.flip = 0 := by
      ext w w'
      simp [βh, beta_symm]
    set a₀ := βh w₀ w₀ with ha₀def
    have hval : Lm B (ιs βh) = (a₀, 0, 0) := by
      rw [hLm, ContinuousLinearEquiv.symm_apply_apply, hβsym, map_zero]
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      simp only [βh, betaW_apply, hBm, Jpair_self, LinearEquiv.symm_apply_apply, beta_self,
        det_J, Pi.zero_apply]
    have ha₀ : a₀ ≠ 0 := by
      intro h0
      have hz : ιs βh = 0 := (hR₁p B hB).2 (by rw [hval, h0, map_zero]; rfl)
      have hz' : βh = 0 := by simpa using hz
      have := congrArg (fun T : W →L[ℝ] W →L[ℝ] ℝ => T (h one) (h one)) hz'
      simp [βh, beta_one_one] at this
    have hval' : Lm B (a₀⁻¹ • ιs βh) = (1, 0, 0) := by
      rw [map_smul, hval]
      simp [ha₀]
    have hR : R₁ B (1, 0, 0) = a₀⁻¹ • ιs βh := by
      rw [← hval']
      exact congrArg (fun T => T (a₀⁻¹ • ιs βh)) (hR₁p B hB).1
    refine ⟨a₀⁻¹, inv_ne_zero ha₀, fun n m => ?_⟩
    simp only [hR, map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_apply, βh,
      betaW_apply, LinearEquiv.symm_apply_apply, smul_eq_mul]

/-- **Smooth recovery of the factor.** Near `B₀` of model type there are pairs `(aₖ, bₖ)` whose
`B₀`-values form a basis of `W`, and a `C^∞` right inverse `R B` of
`c ↦ ∑ₖ cₖ B(aₖ, bₖ)`. -/
theorem pairChoice [Nontrivial C] (B₀ : V →L[ℝ] V →L[ℝ] W) (hB₀ : IsModelType C B₀) :
    ∃ U : Set (V →L[ℝ] V →L[ℝ] W), IsOpen U ∧ B₀ ∈ U ∧
      ∃ (r : ℕ) (a b : Fin r → V) (R : (V →L[ℝ] V →L[ℝ] W) → W →L[ℝ] (Fin r → ℝ)),
        ContDiffOn ℝ ∞ R U ∧
          ∀ B ∈ U, (pairSys a b B).comp (R B) = ContinuousLinearMap.id ℝ W := by
  obtain ⟨γ₀, h₀, hB0⟩ := hB₀
  let v : V × V → W := fun p => B₀ p.1 p.2
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : h₀.symm w ∈ Submodule.span ℝ (Set.range (J (C := C))) := by
      rw [span_range_J]; trivial
    have := Submodule.apply_mem_span_image_of_mem_span (h₀ : Herm2 C →ₗ[ℝ] W) hw
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨(γ₀.symm t, γ₀.symm t), by simp [v, hB0, Jpair_self]⟩
  obtain ⟨t, hli, -⟩ := spanningTests v hspan
  let a : Fin (finrank ℝ W) → V := fun k => (t k).1
  let b : Fin (finrank ℝ W) → V := fun k => (t k).2
  have hinj0 : Function.Injective (pairSys a b B₀) := by
    refine (injective_iff_map_eq_zero (pairSys a b B₀)).2 fun c hc => ?_
    rw [pairSys_apply] at hc
    exact funext (Fintype.linearIndependent_iff.1 hli c hc)
  obtain ⟨U, -, hU, hB₀U, R, hR, hRp⟩ := invertMinor (L := fun B => pairSys a b B)
    isOpen_univ (Set.mem_univ B₀)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] W)
      (F := (Fin (finrank ℝ W) → ℝ) →L[ℝ] W) (pairSys a b)).contDiffOn hinj0
  refine ⟨U, hU, hB₀U, finrank ℝ W, a, b, R, hR, fun B hB => ?_⟩
  have hsurj : Function.Surjective (pairSys a b B) := by
    have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (pairSys a b B : (Fin (finrank ℝ W) → ℝ) →ₗ[ℝ] W)) (by simp)).1 (hRp B hB).2
    exact this
  ext w
  obtain ⟨c, rfl⟩ := hsurj w
  have := congrArg (fun T => T c) (hRp B hB).1
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.id_apply] at this ⊢
  rw [this]

/-- **The tensor system.** Let `dim C ≥ 2` and let `B₀` have model type `C`. There are an open
neighbourhood `𝒰` of `B₀` and a map `F` from Hessians `H : V →L V →L E` to a Euclidean space,
`C^∞` where `bPart e H ∈ 𝒰`, such that, for every such `H` whose first component has model type
and whose second component factors through it as `C = α ∘ B`, one has `F H = 0` and the
derivative of `F` at `H` is injective on rank-one tensors `ξ ⊗ ξ ⊗ c`, `ξ ≠ 0`. -/
theorem tensorSystem (hC : 2 ≤ finrank ℝ C) (e : E ≃L[ℝ] W × W')
    (B₀ : V →L[ℝ] V →L[ℝ] W) (hB₀ : IsModelType C B₀) :
    ∃ (𝒰 : Set (V →L[ℝ] V →L[ℝ] W)) (n : ℕ)
      (F : (V →L[ℝ] V →L[ℝ] E) → EuclideanSpace ℝ (Fin n)),
      IsOpen 𝒰 ∧ B₀ ∈ 𝒰 ∧ ContDiffOn ℝ ∞ F (bPart e ⁻¹' 𝒰) ∧
      ∀ H : V →L[ℝ] V →L[ℝ] E, bPart e H ∈ 𝒰 → IsModelType C (bPart e H) →
        (∃ α : W →L[ℝ] W', ∀ x x', cPart e H x x' = α (bPart e H x x')) →
        F H = 0 ∧ ∀ ξ : V →L[ℝ] ℝ, ξ ≠ 0 → Function.Injective fun c : E =>
          fderiv ℝ F H (ξ.smulRight (ξ.smulRight c)) := by
  have : Nontrivial C := nontrivial_of_two_le hC
  obtain ⟨U₁, hU₁, hB₁, q, hq, hqB⟩ := quadricChoice hC B₀ hB₀
  obtain ⟨U₂, hU₂, hB₂, r, a, b, R, hR, hRB⟩ := pairChoice B₀ hB₀
  obtain ⟨N, y, hy⟩ := independentTests (quarticSpace V)
  set n := finrank ℝ ((Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W')) with hn
  let ι : ((Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W')) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (E := (Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W'))
      (F := EuclideanSpace ℝ (Fin n)) (by simp [n])
  have hqA : ∀ B ∈ U₁ ∩ U₂, ContDiffAt ℝ ∞ q B := fun B hB => hq.contDiffAt (hU₁.mem_nhds hB.1)
  have hRA : ∀ B ∈ U₁ ∩ U₂, ContDiffAt ℝ ∞ R B := fun B hB => hR.contDiffAt (hU₂.mem_nhds hB.2)
  refine ⟨U₁ ∩ U₂, n, systemMap e ι y q R a b, hU₁.inter hU₂, ⟨hB₁, hB₂⟩, ?_, ?_⟩
  · intro H hH
    exact (systemMap_contDiffAt e ι y q R a b H (hqA _ hH) (hRA _ hH)).contDiffWithinAt
  · rintro H hH ⟨γ, h, hBm⟩ ⟨α, hα⟩
    obtain ⟨κ, hκ, hqκ⟩ := hqB _ hH.1 γ h hBm
    refine ⟨?_, symbolInjective hC e ι y q R a b H γ h hBm
      ((hqA _ hH).differentiableAt (by simp)) ⟨κ, hκ, hqκ⟩
      ((hRA _ hH).differentiableAt (by simp)) hy⟩
    set B := bPart e H with hBdef
    have hC' : cPart e H = postLL α B := by
      ext x x'; rw [hα]; rfl
    have hΦ : (pairSys a b (cPart e H)).comp (R B) = α := by
      have h1 : pairSys a b (cPart e H) = α.comp (pairSys a b B) := by
        ext c; simp [hC', map_sum, map_smul]
      rw [h1, ContinuousLinearMap.comp_assoc, hRB B hH.2, ContinuousLinearMap.comp_id]
    have h1 : (fun j => q B (B (y j) (y j)) (B (y j) (y j))) = 0 := by
      funext j
      rw [hBm, Jpair_self, hqκ, beta_self, det_J, mul_zero, Pi.zero_apply]
    have h2 : cPart e H - postLL ((pairSys a b (cPart e H)).comp (R B)) B = 0 := by
      rw [hΦ, ← hC', sub_self]
    change ι (_, _) = 0
    rw [h1, h2]
    exact map_zero ι

end ProjectiveFaces.Symbol
