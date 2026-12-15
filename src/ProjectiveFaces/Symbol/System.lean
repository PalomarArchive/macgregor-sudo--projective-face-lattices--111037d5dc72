module

public import ProjectiveFaces.Symbol.Model
public import ProjectiveFaces.Symbol.Quartic
public import ProjectiveFaces.FiniteTests
public import ProjectiveFaces.Division
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The tensor system for the second fundamental form and its rank-one symbol

Setting. `V` is the tangent space, the unknown takes values in `E`, identified by
`e : E ≃L (W × W')` with the sum of a space `W` carrying the first normal space and a complement
`W'`. For a Hessian `H : V →L V →L E` write `B = bPart e H` and `C = cPart e H` for its two
components. A bilinear map `B : V →L V →L W` has *model type* `C` (`IsModelType`) when, for a
real composition algebra `C`, linear isomorphisms `γ : V ≃ C²` and `h : Herm₂(C) ≃ W` give
`B(x,y) = h(J(γx, γy))`.

The system (`systemMap`) consists of

* the quartic equations `Q_B(B(y_j, y_j)) = 0` at finitely many points `y_j` unisolvent for
  quartic forms, where `Q_B` is the symmetric bilinear form chosen smoothly in `B` by the
  normalization `Q_B(w₀, w₀) = 1` and `Q_B(B(x_i,x_i), B(x_i,x_i)) = 0` at finitely many
  `x_i` (`FiniteTests.invertMinor`);
* the linear equation `C - α_{B,C} ∘ B = 0`, where `α_{B,C}` is determined from `C = α B` on
  finitely many pairs whose `B`-values form a basis of `W`.

`tensorSystem`: near any `B₀` of model type with `dim C ≥ 2` this system is `C^∞`, is satisfied
by every Hessian whose first component has model type and whose second component factors
through it, and at each such Hessian its derivative is injective on rank-one tensors
`ξ ⊗ ξ ⊗ c` (`symbolInjective`), which is the hypothesis of the frozen-coefficient estimate.

This is the first part of the proof of the reduction lemma for the second fundamental form
(the system `F(B, C) = (x ↦ Q_B(B(x,x)), C - α_{B,C} B)` and the cancellation of `ξ²`). The
quadric through the null cone is unique up to scale by the two-by-two lemma
(`Division.nullQuadratic`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Symbol

open CompositionAlgebra ProjectiveFaces.SpinBasic ProjectiveFaces.FiniteTests Module
open scoped ContDiff

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Post-composition of the values of a bilinear map with a linear map, as a continuous bilinear
operation. -/
def postLL : (X →L[ℝ] Y) →L[ℝ] (V →L[ℝ] V →L[ℝ] X) →L[ℝ] (V →L[ℝ] V →L[ℝ] Y) :=
  (ContinuousLinearMap.compL ℝ V (V →L[ℝ] X) (V →L[ℝ] Y)).comp
    (ContinuousLinearMap.compL ℝ V X Y)

@[simp] theorem postLL_apply (L : X →L[ℝ] Y) (H : V →L[ℝ] V →L[ℝ] X) (x y : V) :
    postLL L H x y = L (H x y) := rfl

/-- The evaluation of a bilinear map on finitely many pairs, `c ↦ ∑ₖ cₖ B(aₖ, bₖ)`, as a
continuous linear function of `B`. -/
def pairSys {r : ℕ} (a b : Fin r → V) :
    (V →L[ℝ] V →L[ℝ] X) →L[ℝ] ((Fin r → ℝ) →L[ℝ] X) :=
  ∑ k, (ContinuousLinearMap.smulRightL ℝ (Fin r → ℝ) X
      (ContinuousLinearMap.proj k : (Fin r → ℝ) →L[ℝ] ℝ)).comp
    ((ContinuousLinearMap.apply ℝ X (b k)).comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] X) (a k)))

@[simp] theorem pairSys_apply {r : ℕ} (a b : Fin r → V) (B : V →L[ℝ] V →L[ℝ] X)
    (c : Fin r → ℝ) : pairSys a b B c = ∑ k, c k • B (a k) (b k) := by
  simp [pairSys, sum_apply]

/-- The derivative of `F` at `H` in direction `D` is the derivative of `t ↦ F(H + tD)` at `0`. -/
theorem hasDerivAt_line {F : X → Y} {H D : X} (hF : DifferentiableAt ℝ F H) :
    HasDerivAt (fun t : ℝ => F (H + t • D)) (fderiv ℝ F H D) 0 := by
  have hl : HasDerivAt (fun t : ℝ => H + t • D) D 0 := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) D).const_add H
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]
variable {W W' E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `B` has model type `C`: `B(x, y) = h(J(γ x, γ y))` for linear isomorphisms
`γ : V ≃ C × C` and `h : Herm₂(C) ≃ W`. -/
def IsModelType (C : Type*) [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
    [SMulCommClass ℝ C C] [CompositionAlgebra C] (B : V →L[ℝ] V →L[ℝ] W) : Prop :=
  ∃ (γ : V ≃ₗ[ℝ] C × C) (h : Herm2 C ≃ₗ[ℝ] W), ∀ x y, B x y = h (Jpair (γ x) (γ y))

/-- The first component `B` of a Hessian with values in `E ≃ W × W'`. -/
def bPart (e : E ≃L[ℝ] W × W') : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (V →L[ℝ] V →L[ℝ] W) :=
  postLL ((ContinuousLinearMap.fst ℝ W W').comp (e : E →L[ℝ] W × W'))

/-- The second component `C` of a Hessian with values in `E ≃ W × W'`. -/
def cPart (e : E ≃L[ℝ] W × W') : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (V →L[ℝ] V →L[ℝ] W') :=
  postLL ((ContinuousLinearMap.snd ℝ W W').comp (e : E →L[ℝ] W × W'))

@[simp] theorem bPart_apply (e : E ≃L[ℝ] W × W') (H : V →L[ℝ] V →L[ℝ] E) (x y : V) :
    bPart e H x y = (e (H x y)).1 := rfl

@[simp] theorem cPart_apply (e : E ≃L[ℝ] W × W') (H : V →L[ℝ] V →L[ℝ] E) (x y : V) :
    cPart e H x y = (e (H x y)).2 := rfl

/-- The system map. With `B = bPart e H`, `C = cPart e H`, it is
`ι ((Q_B(B(y_j,y_j), B(y_j,y_j)))_j, C - (Ψ(C) ∘ R(B)) ∘ B)`, where `Ψ(C) = pairSys a b C`
and `R(B)` is meant to invert `pairSys a b B`. -/
def systemMap {N r : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] W × W') (ι : ((Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W')) ≃L[ℝ] G)
    (y : Fin N → V) (q : (V →L[ℝ] V →L[ℝ] W) → W →L[ℝ] W →L[ℝ] ℝ)
    (R : (V →L[ℝ] V →L[ℝ] W) → W →L[ℝ] (Fin r → ℝ)) (a b : Fin r → V)
    (H : V →L[ℝ] V →L[ℝ] E) : G :=
  ι (fun j => q (bPart e H) (bPart e H (y j) (y j)) (bPart e H (y j) (y j)),
    cPart e H - postLL ((pairSys a b (cPart e H)).comp (R (bPart e H))) (bPart e H))

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
  [FiniteDimensional ℝ E]

/-- The system map is differentiable wherever `q` and `R` are. -/
theorem systemMap_differentiableAt {N r : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (e : E ≃L[ℝ] W × W') (ι : ((Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W')) ≃L[ℝ] G)
    (y : Fin N → V) (q : (V →L[ℝ] V →L[ℝ] W) → W →L[ℝ] W →L[ℝ] ℝ)
    (R : (V →L[ℝ] V →L[ℝ] W) → W →L[ℝ] (Fin r → ℝ)) (a b : Fin r → V)
    (H : V →L[ℝ] V →L[ℝ] E) (hq : DifferentiableAt ℝ q (bPart e H))
    (hR : DifferentiableAt ℝ R (bPart e H)) :
    DifferentiableAt ℝ (systemMap e ι y q R a b) H := by
  have hq' : DifferentiableAt ℝ (fun H => q (bPart e H)) H :=
    DifferentiableAt.comp (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E)
      (F := V →L[ℝ] V →L[ℝ] W) H hq (bPart e).differentiableAt
  have hR' : DifferentiableAt ℝ (fun H => R (bPart e H)) H :=
    DifferentiableAt.comp (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E)
      (F := V →L[ℝ] V →L[ℝ] W) H hR (bPart e).differentiableAt
  have hb : DifferentiableAt ℝ (fun H => bPart e H) H := (bPart e).differentiableAt
  have hby : ∀ j, DifferentiableAt ℝ (fun H => bPart e H (y j) (y j)) H := fun j => by
    let L : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] W := ((ContinuousLinearMap.apply ℝ W (y j)).comp
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] W) (y j))).comp (bPart e)
    exact ContinuousLinearMap.differentiableAt (𝕜 := ℝ) L
  have h1 : DifferentiableAt ℝ (fun H : V →L[ℝ] V →L[ℝ] E => fun j =>
      q (bPart e H) (bPart e H (y j) (y j)) (bPart e H (y j) (y j))) H := by
    refine (differentiableAt_pi (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E)
      (F' := fun _ : Fin N => ℝ)).2 fun j => ?_
    have hin := DifferentiableAt.clm_apply (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E) (G := W)
      (H := W →L[ℝ] ℝ) hq' (hby j)
    exact DifferentiableAt.clm_apply (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E) (G := W) (H := ℝ) hin (hby j)
  have hΨ : DifferentiableAt ℝ (fun H => pairSys a b (cPart e H)) H := by
    let L : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] ((Fin r → ℝ) →L[ℝ] W') := (pairSys a b).comp (cPart e)
    exact ContinuousLinearMap.differentiableAt (𝕜 := ℝ) L
  have hK := DifferentiableAt.clm_comp (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E) (F := W) (G := Fin r → ℝ)
    (H := W') hΨ hR'
  have hPK := DifferentiableAt.comp (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E)
    (F := W →L[ℝ] W') (G := (V →L[ℝ] V →L[ℝ] W) →L[ℝ] (V →L[ℝ] V →L[ℝ] W')) H
    (postLL (V := V)).differentiableAt hK
  have hg := DifferentiableAt.clm_apply (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E) (G := V →L[ℝ] V →L[ℝ] W)
    (H := V →L[ℝ] V →L[ℝ] W') hPK hb
  have hc : DifferentiableAt ℝ (fun H => cPart e H) H := (cPart e).differentiableAt
  have h2 := DifferentiableAt.sub (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E) (F := V →L[ℝ] V →L[ℝ] W') hc hg
  have h12 := DifferentiableAt.prodMk (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E) (F := Fin N → ℝ)
    (G := V →L[ℝ] V →L[ℝ] W') h1 h2
  exact DifferentiableAt.comp (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E)
    (F := (Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W')) H
    (ι : (Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W') →L[ℝ] G).differentiableAt h12

set_option maxHeartbeats 1000000 in
/-- **Rank-one symbol test.** Let the first component `B` of `H` have model type through `γ, h`
with `dim C ≥ 2`, let `q` be differentiable at `B` with `q(B)` a nonzero multiple of `β`
transported by `h`, let `R` be differentiable at `B`, and let the points `y_j` be unisolvent for
quartic forms. Then for every nonzero covector `ξ` the map `c ↦ DF(H)[ξ ⊗ ξ ⊗ c]` of the system
map `F` is injective. -/
theorem symbolInjective (hC : 2 ≤ finrank ℝ C) {N r : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (e : E ≃L[ℝ] W × W') (ι : ((Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W')) ≃L[ℝ] G)
    (y : Fin N → V) (q : (V →L[ℝ] V →L[ℝ] W) → W →L[ℝ] W →L[ℝ] ℝ)
    (R : (V →L[ℝ] V →L[ℝ] W) → W →L[ℝ] (Fin r → ℝ)) (a b : Fin r → V)
    (H : V →L[ℝ] V →L[ℝ] E) (γ : V ≃ₗ[ℝ] C × C) (h : Herm2 C ≃ₗ[ℝ] W)
    (hB : ∀ x x', bPart e H x x' = h (Jpair (γ x) (γ x')))
    (hq : DifferentiableAt ℝ q (bPart e H))
    (hqB : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ n m : Herm2 C, q (bPart e H) (h n) (h m) = κ * beta n m)
    (hR : DifferentiableAt ℝ R (bPart e H))
    (hy : ∀ φ ∈ quarticSpace V, (∀ j, φ (y j) = 0) → φ = 0) :
    ∀ ξ : V →L[ℝ] ℝ, ξ ≠ 0 → Function.Injective fun c : E =>
      fderiv ℝ (systemMap e ι y q R a b) H (ξ.smulRight (ξ.smulRight c)) := by
  intro ξ hξ
  have hF : DifferentiableAt ℝ (systemMap e ι y q R a b) H :=
    systemMap_differentiableAt e ι y q R a b H hq hR
  let D : E → V →L[ℝ] V →L[ℝ] E := fun c => ξ.smulRight (ξ.smulRight c)
  suffices hker : ∀ c, fderiv ℝ (systemMap e ι y q R a b) H (D c) = 0 → c = 0 by
    intro c₁ c₂ h12
    have hsub : D (c₁ - c₂) = D c₁ - D c₂ := by
      ext x x'; simp [D, smul_sub]
    have h0 : fderiv ℝ (systemMap e ι y q R a b) H (D (c₁ - c₂)) = 0 := by
      rw [hsub, map_sub]; exact sub_eq_zero.2 h12
    exact sub_eq_zero.1 (hker _ h0)
  intro c hc0
  obtain ⟨κ, hκ, hqκ⟩ := hqB
  -- notation
  set B := bPart e H with hBdef
  set Bd := bPart e (D c) with hBd
  set u := (e c).1 with hudef
  set v := (e c).2 with hvdef
  have hBd_apply : ∀ x x', Bd x x' = ξ x • ξ x' • u := by
    intro x x'; simp [hBd, D, u, map_smul]
  have hBxx : ∀ x, B x x = h (J (γ x)) := fun x => by rw [hB, Jpair_self]
  have hbline : ∀ t : ℝ, bPart e (H + t • D c) = B + t • Bd := fun t => by
    rw [map_add, map_smul]
  have hξ' : (ξ : V →ₗ[ℝ] ℝ) ∘ₗ (γ.symm : C × C →ₗ[ℝ] V) ≠ 0 := by
    intro h0
    apply hξ
    ext x
    have := LinearMap.congr_fun h0 (γ x)
    simpa using this
  -- the derivative along the line through `H` in direction `D c` vanishes
  have hline := hasDerivAt_line (X := V →L[ℝ] V →L[ℝ] E) (Y := G) (D := D c) hF
  rw [hc0] at hline
  have hk1 := ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (V →L[ℝ] V →L[ℝ] W')).comp
    (ι.symm : G →L[ℝ] (Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W'))).hasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
      (0 : ℝ) hline
  have hsnd : HasFDerivAt (𝕜 := ℝ) (⇑((ContinuousLinearMap.snd ℝ (Fin N → ℝ)
      (V →L[ℝ] V →L[ℝ] W')).comp (ι.symm : G →L[ℝ] (Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W'))))
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (V →L[ℝ] V →L[ℝ] W')).comp
        (ι.symm : G →L[ℝ] (Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W')))
      (systemMap e ι y q R a b (H + (0 : ℝ) • D c)) := ContinuousLinearMap.hasFDerivAt _
  have hk2 := hsnd.comp_hasDerivAt (E := V →L[ℝ] V →L[ℝ] W') (0 : ℝ) hline
  rw [map_zero] at hk1 hk2
  -- first component
  have hg1 : (⇑((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (V →L[ℝ] V →L[ℝ] W')).comp
      (ι.symm : G →L[ℝ] (Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W'))) ∘ fun t : ℝ =>
      systemMap e ι y q R a b (H + t • D c)) = fun t : ℝ => fun j =>
        q (B + t • Bd) ((B + t • Bd) (y j) (y j)) ((B + t • Bd) (y j) (y j)) := by
    funext t
    simp only [Function.comp_apply, systemMap, ContinuousLinearMap.coe_comp,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearMap.coe_fst', hbline]
  rw [hg1] at hk1
  have hqline : HasDerivAt (fun t : ℝ => q (B + t • Bd)) (fderiv ℝ q B Bd) 0 :=
    hasDerivAt_line (X := V →L[ℝ] V →L[ℝ] W) (Y := W →L[ℝ] W →L[ℝ] ℝ) hq
  have hj : ∀ j, HasDerivAt (fun t : ℝ =>
      q (B + t • Bd) ((B + t • Bd) (y j) (y j)) ((B + t • Bd) (y j) (y j)))
      ((fderiv ℝ q B Bd (B (y j) (y j)) + q B (Bd (y j) (y j))) (B (y j) (y j)) +
        q B (B (y j) (y j)) (Bd (y j) (y j))) 0 := by
    intro j
    have hu : HasDerivAt (fun t : ℝ => (B + t • Bd) (y j) (y j)) (Bd (y j) (y j)) 0 := by
      have := (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (Bd (y j) (y j))).const_add
        (B (y j) (y j))
      simpa using this
    have := (hqline.clm_apply hu).clm_apply hu
    have h00 : B + (0:ℝ) • Bd = B := by
      have hz := zero_smul ℝ Bd
      rw [hz, add_zero]
    rw [h00] at this
    exact this
  set u' := h.symm u with hu'def
  have hu : u = h u' := (h.apply_symm_apply u).symm
  have hBdxx : ∀ x, Bd x x = h ((ξ x ^ 2) • u') := by
    intro x; rw [hBd_apply, hu, smul_smul, ← map_smul, sq]
  have key : ∀ j, fderiv ℝ q B Bd (h (J (γ (y j)))) (h (J (γ (y j)))) +
      2 * κ * ξ (y j) ^ 2 * beta (J (γ (y j))) u' = 0 := by
    intro j
    have h0 := (hasDerivAt_pi.1 hk1 j).unique (hj j)
    rw [add_apply, hBdxx, hBxx, hqκ, hqκ, beta_symm ((ξ (y j) ^ 2) • u'),
      beta_smul_right] at h0
    simp only [Pi.zero_apply] at h0
    linear_combination -h0
  -- the quartic identity holds everywhere by unisolvence
  let P : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := ContinuousLinearMap.toLinearMap₁₂ (fderiv ℝ q B Bd)
  let Bl : V →ₗ[ℝ] V →ₗ[ℝ] W := ContinuousLinearMap.toLinearMap₁₂ B
  let ℓ : W →ₗ[ℝ] ℝ := (2 * κ) • ((betaL u') ∘ₗ (h.symm : W →ₗ[ℝ] Herm2 C))
  let φ : V → ℝ := (fun x => P (Bl x x) (Bl x x)) + (fun x => (ξ : V →ₗ[ℝ] ℝ) x ^ 2 * ℓ (Bl x x))
  have hφval : ∀ x, φ x = fderiv ℝ q B Bd (h (J (γ x))) (h (J (γ x))) +
      2 * κ * ξ x ^ 2 * beta (J (γ x)) u' := by
    intro x
    change fderiv ℝ q B Bd (B x x) (B x x) + ξ x ^ 2 * ((2 * κ) * beta (h.symm (B x x)) u') = _
    rw [hBxx, LinearEquiv.symm_apply_apply]
    ring
  have hmem : φ ∈ quarticSpace V :=
    add_mem (bilin_mem_quarticSpace P Bl) (sq_mul_mem_quarticSpace _ ℓ Bl)
  have hφ := hy φ hmem (fun j => by rw [hφval]; exact key j)
  have hu'0 : u' = 0 := by
    refine firstSymbol hC (fun n => fderiv ℝ q B Bd (h n) (h n)) ?_ _ hξ' (2 * κ)
      (mul_ne_zero two_ne_zero hκ) u' ?_
    · intro r n; simp only [map_smul, smul_apply, smul_eq_mul]; ring
    · intro z
      have := congrFun hφ (γ.symm z)
      rw [hφval] at this
      simpa using this
  have hu0 : u = 0 := by rw [hu, hu'0, map_zero]
  have hBd0 : Bd = 0 := by
    ext x x'; rw [hBd_apply, hu0]; simp
  -- second component: along the line the first component is constant
  have hbl : ∀ t : ℝ, bPart e (H + t • D c) = B := fun t => by
    rw [hbline, hBd0]
    have hz := smul_zero (A := V →L[ℝ] V →L[ℝ] W) t
    rw [hz, add_zero]
  set Cd := cPart e (D c) with hCd
  set adot := (pairSys a b Cd).comp (R B) with hadot
  have hg2 : (⇑((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (V →L[ℝ] V →L[ℝ] W')).comp
      (ι.symm : G →L[ℝ] (Fin N → ℝ) × (V →L[ℝ] V →L[ℝ] W'))) ∘ fun t : ℝ =>
      systemMap e ι y q R a b (H + t • D c)) = fun t : ℝ =>
        (cPart e H - postLL ((pairSys a b (cPart e H)).comp (R B)) B) +
          t • (Cd - postLL adot B) := by
    funext t
    simp only [Function.comp_apply, systemMap, ContinuousLinearMap.coe_comp,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearMap.coe_snd', hbl, map_add, map_smul,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, add_apply,
      FunLike.coe_smul, Pi.smul_apply, hadot, hCd]
    module
  rw [hg2] at hk2
  have hK : Cd - postLL adot B = 0 := by
    have h' : HasDerivAt (fun t : ℝ => (cPart e H - postLL ((pairSys a b (cPart e H)).comp (R B)) B) +
        t • (Cd - postLL adot B)) (Cd - postLL adot B) 0 := by
      let Lt : ℝ →L[ℝ] (V →L[ℝ] V →L[ℝ] W') :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (Cd - postLL adot B)
      have h1 : HasDerivAt (⇑Lt) (Lt 1) 0 := Lt.hasFDerivAt.hasDerivAt
      have h2 := HasDerivAt.const_add (𝕜 := ℝ) (F := V →L[ℝ] V →L[ℝ] W')
        (cPart e H - postLL ((pairSys a b (cPart e H)).comp (R B)) B) h1
      have hL1 : Lt 1 = Cd - postLL adot B := by
        simp only [Lt, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
        exact one_smul ℝ _
      rw [hL1] at h2
      exact h2
    exact (h'.unique hk2)
  have hCdxx : ∀ x, ξ x • ξ x • v = adot (h (J (γ x))) := by
    intro x
    have := congrArg (fun T : V →L[ℝ] V →L[ℝ] W' => T x x) hK
    simp only [sub_apply, postLL_apply, zero_apply,
      sub_eq_zero] at this
    rw [← hBxx, ← this, hCd, cPart_apply]
    simp [D, v, map_smul]
  have hv0 : v = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun lam => ?_
    refine secondSymbol hC _ hξ' ((lam ∘ₗ (adot : W →ₗ[ℝ] W')) ∘ₗ (h : Herm2 C →ₗ[ℝ] W)) (lam v)
      fun z => ?_
    have := congrArg lam (hCdxx (γ.symm z))
    simp only [map_smul, smul_eq_mul, LinearEquiv.apply_symm_apply] at this
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearMap.coe_coe]
    rw [← this]; ring
  have hec : e c = 0 := Prod.ext hu0 hv0
  simpa using congrArg e.symm hec

end ProjectiveFaces.Symbol
