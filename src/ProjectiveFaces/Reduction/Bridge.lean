module

public import ProjectiveFaces.Herm.Corner
public import ProjectiveFaces.Jet.Pencil
public import ProjectiveFaces.Graph.Chart
public import ProjectiveFaces.Symbol.System
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.Module

/-!
# From a second fundamental form of type `D` to a bilinear map of model type

The canonical condition `SecondFormType M p d` says that in a local graph `f` at `p` there are a
linear isomorphism `σ` of the tangent coordinates onto the columns `D²` and a linear map `χ`,
injective on `Herm₂(D)` with image the first normal space, such that
`D²f(0)(s, s) = χ (J (σ s))`. For an embedding `e : CoefEmb D d` of a composition algebra `D`
onto the coefficients of dimension `d`, this file translates the condition into the form used by
the symbol computation: after composing with any linear map `π` that is injective on the first
normal space and maps it onto `W`, the second derivative is `h (J(γ x, γ y))` for linear
isomorphisms `γ : ℝ^m ≃ D²` and `h : Herm₂(D) ≃ W` (`Symbol.IsModelType D`).

The quadratic identity is polarized with the symmetry of the second derivative of a `C²` map
(H. A. Schwarz; Mathlib's `ContDiffAt.isSymmSndFDerivAt`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Reduction

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.SpinBasic
open CompositionAlgebra Module

variable {D : Type*} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D] {d : ℕ}

section Coord

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The `i`-th entry of a column-valued linear map with entries in `coef d`, as a map into
`coefSub d`. -/
def entryL (σ : V →ₗ[ℝ] (Fin 2 → Coef)) (hσ : ∀ s, σ s ∈ Col 2 d) (i : Fin 2) :
    V →ₗ[ℝ] coefSub d :=
  ((LinearMap.proj i).comp σ).codRestrict (coefSub d) (fun s => hσ s i)

@[simp] theorem entryL_apply (σ : V →ₗ[ℝ] (Fin 2 → Coef)) (hσ : ∀ s, σ s ∈ Col 2 d)
    (i : Fin 2) (s : V) : (entryL σ hσ i s : Coef) = σ s i := rfl

/-- The linear map `V → D²` whose image column under `e` is `σ`. -/
def colCoords (e : CoefEmb D d) (σ : V →ₗ[ℝ] (Fin 2 → Coef)) (hσ : ∀ s, σ s ∈ Col 2 d) :
    V →ₗ[ℝ] D × D :=
  ((e.equiv.symm : coefSub d →ₗ[ℝ] D).comp (entryL σ hσ 0)).prod
    ((e.equiv.symm : coefSub d →ₗ[ℝ] D).comp (entryL σ hσ 1))

theorem toLin_equiv_symm (e : CoefEmb D d) (c : coefSub d) :
    e.toLin (e.equiv.symm c) = c := by
  rw [← CoefEmb.equiv_apply, LinearEquiv.apply_symm_apply]

theorem colOf_colCoords (e : CoefEmb D d) (σ : V →ₗ[ℝ] (Fin 2 → Coef))
    (hσ : ∀ s, σ s ∈ Col 2 d) (s : V) : colOf e (colCoords e σ hσ s) = σ s := by
  funext i
  fin_cases i <;>
    simp [colOf, colCoords, toLin_equiv_symm]

theorem colOf_injective (e : CoefEmb D d) : Function.Injective (colOf (d := d) e) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [colOf, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (e.injective h0) (e.injective h1)

theorem colCoords_bijective (e : CoefEmb D d) (σ : V →ₗ[ℝ] (Fin 2 → Coef))
    (hσ : ∀ s, σ s ∈ Col 2 d) (hinj : Function.Injective σ) (hrange : Set.range σ = Col 2 d) :
    Function.Bijective (colCoords e σ hσ) := by
  constructor
  · intro s t h
    apply hinj
    rw [← colOf_colCoords e σ hσ s, ← colOf_colCoords e σ hσ t, h]
  · intro x
    have hx : colOf e x ∈ Set.range σ := hrange ▸ colOf_mem e x
    obtain ⟨s, hs⟩ := hx
    refine ⟨s, colOf_injective e ?_⟩
    rw [colOf_colCoords, hs]

theorem toMat2_injective (e : CoefEmb D d) : Function.Injective (toMat2 e) := by
  intro x y h
  apply (herm2Equiv e).injective
  apply Subtype.ext
  simpa using h

theorem toMat2_surj (e : CoefEmb D d) {A : Mat 2} (hA : A ∈ Herm 2 d) :
    ∃ x : Herm2 D, toMat2 e x = A := by
  obtain ⟨x, hx⟩ := (herm2Equiv e).surjective ⟨A, hA⟩
  exact ⟨x, by simpa using congrArg Subtype.val hx⟩

end Coord

variable {V Y W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Linear-algebra form of the bridge. Let `B` be a symmetric bilinear map with
`B(s, s) = χ (J (σ s))`, where `σ` is a linear isomorphism onto the columns `Col 2 d` and `χ` is
injective on `Herm 2 d`. If `π` is injective on `χ(Herm 2 d)` and maps it onto `W`, then
`π ∘ B` has model type `D`. -/
theorem isModelType_of_formData (e : CoefEmb D d) (B : V →L[ℝ] V →L[ℝ] Y)
    (hBsymm : ∀ u v, B u v = B v u) (σ : V →ₗ[ℝ] (Fin 2 → Coef)) (χ : Mat 2 →ₗ[ℝ] Y)
    (hσ : Function.Injective σ) (hσr : Set.range σ = Col 2 d) (hχ : Set.InjOn χ (Herm 2 d))
    (hJ : ∀ s, χ (Jmap (σ s)) = B s s) (π : Y →L[ℝ] W) (hπ : Set.InjOn π (χ '' Herm 2 d))
    (hπs : ∀ w : W, ∃ y ∈ χ '' Herm 2 d, π y = w) :
    Symbol.IsModelType D (Symbol.postLL π B) := by
  have hcol : ∀ s, σ s ∈ Col 2 d := fun s => hσr ▸ Set.mem_range_self s
  set g := colCoords e σ hcol with hg
  have hgb := colCoords_bijective e σ hcol hσ hσr
  -- the quadratic identity in `D²`
  have hQ : ∀ s, B s s = χ (toMat2 e (J (g s))) := by
    intro s; rw [toMat2_J, hg, colOf_colCoords, hJ]
  -- polarization
  have hP : ∀ s t, B s t = χ (toMat2 e (Jpair (g s) (g t))) := by
    intro s t
    have h1 := hQ (s + t)
    rw [show g (s + t) = g s + g t from map_add g s t, J_add] at h1
    simp only [map_add, add_apply, map_smul] at h1
    rw [← hQ s, ← hQ t, hBsymm t s] at h1
    have h2 : (2 : ℝ) • B s t = (2 : ℝ) • χ (toMat2 e (Jpair (g s) (g t))) := by
      linear_combination (norm := module) h1
    exact (smul_right_injective Y (two_ne_zero (α := ℝ))) h2
  -- the isomorphism `h`
  let hl : Herm2 D →ₗ[ℝ] W := (π : Y →ₗ[ℝ] W).comp (χ.comp (toMat2 e))
  have hlb : Function.Bijective hl := by
    constructor
    · intro x y hxy
      have hx : toMat2 e x ∈ Herm 2 d := toMat2_mem e x
      have hy : toMat2 e y ∈ Herm 2 d := toMat2_mem e y
      have h1 : χ (toMat2 e x) = χ (toMat2 e y) :=
        hπ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ hxy
      exact toMat2_injective e (hχ hx hy h1)
    · intro w
      obtain ⟨y, ⟨A, hA, rfl⟩, hw⟩ := hπs w
      obtain ⟨x, rfl⟩ := toMat2_surj e hA
      exact ⟨x, hw⟩
  refine ⟨LinearEquiv.ofBijective g hgb, LinearEquiv.ofBijective hl hlb, fun x y => ?_⟩
  simp only [Symbol.postLL_apply, LinearEquiv.ofBijective_apply, hl, LinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_coe]
  rw [hP]

/-- **Bridge to model type.** If the second fundamental form of a local graph `f` has type `D`
(`FormTypeIn f d`, for an embedding `e : CoefEmb D d`), `f` is `C²` at the origin, and the
continuous linear map `π` is injective on the first normal space and maps it onto `W`, then
`π ∘ D²f(0)` has model type `D`: `π (D²f(0)(x, y)) = h (J(γ x, γ y))` for linear isomorphisms
`γ : ℝ^m ≃ D²` and `h : Herm₂(D) ≃ W`. -/
theorem isModelType_of_formTypeIn (e : CoefEmb D d) {m b : ℕ} {f : U m → U b}
    (hf : ContDiffAt ℝ 2 f 0) (htype : ProjectiveFaces.Jet.FormTypeIn f d) (π : U b →L[ℝ] W)
    (hπ : Set.InjOn π (firstNormal f)) (hπs : ∀ w : W, ∃ y ∈ firstNormal f, π y = w) :
    Symbol.IsModelType D (Symbol.postLL π (secondDeriv f)) := by
  obtain ⟨σ, χ, hσ, hσr, hχ, himage, hJ⟩ := htype
  have hsymm : ∀ u v, secondDeriv f u v = secondDeriv f v u := fun u v =>
    (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq u v
  refine isModelType_of_formData e (secondDeriv f) hsymm σ χ hσ hσr hχ hJ π ?_ ?_
  · rw [himage]; exact hπ
  · intro w
    obtain ⟨y, hy, hw⟩ := hπs w
    exact ⟨y, by rw [himage]; exact hy, hw⟩

/-- **Bridge to model type, canonical form.** If `M` has second fundamental form of type `D` at
`p` (`SecondFormType M p d`), then in every `C^j` local graph `f` at `p` (`j ≥ 2`) and for every
continuous linear `π` injective on the first normal space of `f` and onto `W`, the bilinear map
`π ∘ D²f(0)` has model type `D`. -/
theorem isModelType_of_secondFormType (e : CoefEmb D d) {N : ℕ} {M : Set (U N)} {p : U N}
    (h : SecondFormType M p d) {j : WithTop ℕ∞} (hj : 2 ≤ j) {m b : ℕ} {f : U m → U b}
    (hf : GraphAt j M p m b f) (π : U b →L[ℝ] W) (hπ : Set.InjOn π (firstNormal f))
    (hπs : ∀ w : W, ∃ y ∈ firstNormal f, π y = w) :
    Symbol.IsModelType D (Symbol.postLL π (secondDeriv f)) := by
  have htype := ProjectiveFaces.Jet.formTypeIn_of_secondFormType h hj hf
  obtain ⟨A, Ω, W₀, hG⟩ := hf
  have hc : ContDiffAt ℝ 2 f 0 :=
    ((ProjectiveFaces.Graph.IsGraphAt.mono hG hj).2.2.1).contDiffAt (hG.1.mem_nhds hG.2.1)
  exact isModelType_of_formTypeIn e hc htype π hπ hπs

/-- The real dimension of a composition algebra embedded onto the coefficients of dimension
`d ∈ {1, 2, 4, 8}` is `d`. -/
theorem finrank_of_coefEmb (e : CoefEmb D d) (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) :
    finrank ℝ D = d := by
  rw [← e.finrank_coefSub]; exact (subalgebra hd).1

end ProjectiveFaces.Reduction
