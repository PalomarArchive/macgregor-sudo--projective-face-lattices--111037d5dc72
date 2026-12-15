module

public import ProjectiveFaces.Jet.Pencil
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The pencil as the dual of the first normal space

The Hessian map `e ↦ e ∘ D²f(0)` (`ProjectiveFacesTargets.pencilMat`) is linear on the full dual
of `ℝ^b`. Its kernel is the annihilator of the first normal space `W` (the span of the values of
`D²f(0)`), so it factors through the restriction `e ↦ e|_W` and induces a linear isomorphism of
the dual of `W` onto the pencil, the span of all Hessians (`normalDualRange`). Consequently the
pencil and the first normal space have the same dimension, and condition (iii) holds exactly when
the first normal space is the whole normal space.
-/

@[expose] public section

namespace ProjectiveFaces.Jet

open ProjectiveFacesTargets

variable {m b : ℕ}

/-- The Hessian map `e ↦ e ∘ D²f(0)` as a linear map. -/
noncomputable def pencilLin (f : U m → U b) : Module.Dual ℝ (U b) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun := pencilMat f
  map_add' e e' := by ext i j; simp [pencilMat]
  map_smul' c e := by ext i j; simp [pencilMat]

theorem pencilLin_apply (f : U m → U b) (e : Module.Dual ℝ (U b)) :
    pencilLin f e = pencilMat f e := rfl

/-- A Hessian vanishes exactly when the linear form vanishes on the first normal space. -/
theorem pencilMat_eq_zero_iff (f : U m → U b) (e : Module.Dual ℝ (U b)) :
    pencilMat f e = 0 ↔ ∀ w ∈ firstNormal f, e w = 0 := by
  constructor
  · intro h
    have hval : ∀ u v, e (secondDeriv f u v) = 0 := by
      intro u v
      rw [bilin_expand (secondDeriv f) u v, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      have := congrFun (congrFun h k) l
      simp only [pencilMat, Matrix.zero_apply] at this
      rw [map_smul, this, smul_zero]
    have hle : firstNormal f ≤ LinearMap.ker e := by
      rw [firstNormal, Submodule.span_le]
      rintro _ ⟨uv, rfl⟩
      exact hval uv.1 uv.2
    intro w hw
    exact hle hw
  · intro h
    ext i j
    exact h _ (Submodule.subset_span ⟨(Pi.single i 1, Pi.single j 1), rfl⟩)

theorem ker_pencilLin (f : U m → U b) :
    LinearMap.ker (pencilLin f) = (firstNormal f).dualAnnihilator := by
  ext e
  rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, pencilLin_apply, pencilMat_eq_zero_iff]

theorem range_pencilLin (f : U m → U b) :
    LinearMap.range (pencilLin f) = Submodule.span ℝ (Set.range (pencilMat f)) := by
  rw [← Submodule.span_eq (LinearMap.range (pencilLin f)), LinearMap.coe_range]
  rfl

/-- Two linear forms give the same Hessian exactly when they agree on the first normal space. -/
theorem pencilMat_eq_iff (f : U m → U b) (e e' : Module.Dual ℝ (U b)) :
    pencilMat f e = pencilMat f e' ↔ ∀ w ∈ firstNormal f, e w = e' w := by
  rw [← sub_eq_zero, ← pencilLin_apply, ← pencilLin_apply, ← map_sub, pencilLin_apply,
    pencilMat_eq_zero_iff]
  simp [sub_eq_zero]

/-- **The pencil is the dual of the first normal space.** The map `e ↦ e ∘ D²f(0)` factors
through the restriction of `e` to the first normal space and induces a linear isomorphism of the
dual of the first normal space onto the span of all Hessians. -/
theorem normalDualRange (f : U m → U b) :
    ∃ Φ : Module.Dual ℝ (firstNormal f) ≃ₗ[ℝ] Submodule.span ℝ (Set.range (pencilMat f)),
      ∀ e : Module.Dual ℝ (U b),
        (Φ (e.domRestrict (firstNormal f)) : Matrix (Fin m) (Fin m) ℝ) = pencilMat f e := by
  let W := firstNormal f
  let Φ₁ := (Subspace.quotAnnihilatorEquiv W).symm
  let Φ₂ := Submodule.quotEquivOfEq _ _ (ker_pencilLin f).symm
  let Φ₃ := (pencilLin f).quotKerEquivRange
  let Φ₄ := LinearEquiv.ofEq _ _ (range_pencilLin f)
  refine ⟨((Φ₁.trans Φ₂).trans Φ₃).trans Φ₄, fun e => ?_⟩
  have h1 : e.domRestrict W = Subspace.quotAnnihilatorEquiv W (Submodule.Quotient.mk e) := by
    rw [Subspace.quotAnnihilatorEquiv_apply]; rfl
  rw [h1]
  simp only [LinearEquiv.trans_apply, Φ₁, LinearEquiv.symm_apply_apply, Φ₂,
    Submodule.quotEquivOfEq_mk, Φ₄, Φ₃]
  rw [LinearEquiv.coe_ofEq_apply, LinearMap.quotKerEquivRange_apply_mk]
  rfl

/-- The pencil and the first normal space have the same dimension. -/
theorem finrank_pencil (f : U m → U b) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat f))) =
      Module.finrank ℝ (firstNormal f) := by
  obtain ⟨Φ, -⟩ := normalDualRange f
  rw [← Φ.finrank_eq, Subspace.dual_finrank_eq]

/-- Condition (iii) holds exactly when the first normal space is the whole normal space. -/
theorem condIII_iff (f : U m → U b) : CondIII f ↔ firstNormal f = ⊤ := by
  rw [CondIII, show (pencilMat f : Module.Dual ℝ (U b) → _) = pencilLin f from rfl,
    ← LinearMap.ker_eq_bot, ker_pencilLin, Submodule.dualAnnihilator_eq_bot_iff]

end ProjectiveFaces.Jet
