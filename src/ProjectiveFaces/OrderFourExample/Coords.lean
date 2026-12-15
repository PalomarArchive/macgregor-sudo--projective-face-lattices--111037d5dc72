module

public import ProjectiveFaces.OrderFourExample.Bridge
public import ProjectiveFaces.OrderFourExample.Main

/-!
# Affine copies of `S₄(D)`: density-matrix coordinates

Let `K ⊆ ℝ^N` have full affine hull and be affinely isomorphic to `S₄(D)`, `D = ℝ` or `ℂ`. Composing
the isomorphism with the entrywise embedding of matrices over `D` gives an affine map `F` from
matrices to `ℝ^N` carrying the density matrices onto `K`, with an affine map `G` back that inverts
it on `K`. The affine function `x ↦ Re tr (Q G(x))` has coefficients `Ξ Q`. On Hermitian matrices
`Ξ` is injective (a Hermitian `Q` with `Re tr (Q ρ) = 0` on all density matrices is positive
semidefinite of trace zero, hence zero), and both sides have dimension `N + 1`, so `Ξ` is a linear
isomorphism from the Hermitian matrices onto the coefficients of affine functions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.SupportBase Set Module Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

/-- The coefficients of an affine function on `ℝ^N`. -/
def coefOf {N : ℕ} (φ : U N →ᵃ[ℝ] ℝ) : ℝ × U N := (φ 0, fun j => φ.linear (Pi.single j 1))

theorem affEval_coefOf {N : ℕ} (φ : U N →ᵃ[ℝ] ℝ) (x : U N) : affEval (coefOf φ) x = φ x := by
  have hx : x = ∑ j, x j • (Pi.single j (1 : ℝ) : U N) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : φ x = φ.linear x + φ 0 := by
    have := congrFun φ.decomp x; simpa using this
  rw [h1, affEval]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul, coefOf]
  linarith [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) =>
    mul_comm (φ.linear (Pi.single j 1)) (x j))]

section Coords

variable {𝕜 : Type*} [RCLike 𝕜] [ProjectiveFaces.Assoc.AssocScalar 𝕜] {d N : ℕ}
  {K : Set (U N)}

theorem fval_add_left (P Q ρ : Matrix (Fin 4) (Fin 4) 𝕜) :
    fval (P + Q) ρ = fval P ρ + fval Q ρ := by simp [fval, Matrix.add_mul, trace_add]

theorem fval_smul_left (r : ℝ) (P ρ : Matrix (Fin 4) (Fin 4) 𝕜) :
    fval (r • P) ρ = r * fval P ρ := by simp [fval, trace_smul, RCLike.smul_re]

/-- The trace functional `ρ ↦ Re tr (P ρ)` as a real-linear map. -/
def fvalL (P : Matrix (Fin 4) (Fin 4) 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 →ₗ[ℝ] ℝ where
  toFun := fval P
  map_add' := fval_add P
  map_smul' r ρ := fval_smul P ρ r

theorem cen_mem : cen 𝕜 (Fin 4) ∈ states 𝕜 (Fin 4) := by
  refine ⟨PosSemidef.one.smul (by norm_num), ?_⟩
  rw [cen, trace_smul, trace_one]; rw [RCLike.real_smul_eq_coe_mul]; norm_num
  rw [map_ofNat]; exact inv_mul_cancel₀ (by norm_num)

theorem convex_states : Convex ℝ (states 𝕜 (Fin 4)) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul ha).add (hy.1.smul hb), ?_⟩
  rw [trace_add, trace_smul, trace_smul, hx.2, hy.2]
  simp only [RCLike.real_smul_eq_coe_mul, mul_one]
  rw [← RCLike.ofReal_add, hab, RCLike.ofReal_one]

/-- A Hermitian matrix with `Re tr (Q ρ) = 0` for every density matrix is zero. -/
theorem herm_eq_zero {Q : Matrix (Fin 4) (Fin 4) 𝕜} (hQ : Q.IsHermitian)
    (h : ∀ ρ ∈ states 𝕜 (Fin 4), fval Q ρ = 0) : Q = 0 := by
  have hP : Q.PosSemidef := posSemidef_of_nonneg hQ fun ρ hρ => (h ρ hρ).ge
  have h0 := h _ cen_mem
  rw [fval_cen] at h0
  have hre : RCLike.re Q.trace = 0 := by simpa using h0
  rw [← hP.trace_eq_zero_iff, trace_eq_re hP, hre]; simp

/-- The data: an affine copy `K` of `S₄(D)` with full affine hull, and the embedding of
matrices over `D`. -/
structure Coords (𝕜 : Type*) [RCLike 𝕜] [ProjectiveFaces.Assoc.AssocScalar 𝕜] (d N : ℕ)
    (K : Set (U N)) where
  I : ModelIso 4 d N K
  fm : MatEmb 𝕜 d
  hd : d = 1 ∨ d = 2
  hre : ∀ z : 𝕜, ProjectiveFaces.Assoc.re z = RCLike.re z
  hfull : affineSpan ℝ K = ⊤

/-- The Hermitian matrices. -/
abbrev H : Submodule ℝ (Matrix (Fin 4) (Fin 4) 𝕜) := ProjectiveFaces.Assoc.hermSubmodule 4 𝕜

namespace Coords

variable (C : Coords 𝕜 d N K)

theorem allowed (C : Coords 𝕜 d N K) : Allowed 4 d := Or.inl ⟨by norm_num, by rcases C.hd with h | h <;> simp [h]⟩

theorem states_eq (C : Coords 𝕜 d N K) : matMap C.fm '' states 𝕜 (Fin 4) = St 4 d :=
  matMap_states C.fm (by rcases C.hd with h | h <;> simp [h]) C.hre

/-- A linear left inverse of the entrywise embedding. -/
def Linv : Mat 4 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) 𝕜 :=
  Classical.choose (LinearMap.exists_leftInverse_of_injective (matMap (n := 4) C.fm)
    (LinearMap.ker_eq_bot.2 (matMap_injective C.fm)))

theorem Linv_mm (A : Matrix (Fin 4) (Fin 4) 𝕜) : C.Linv (matMap C.fm A) = A := by
  have := Classical.choose_spec (LinearMap.exists_leftInverse_of_injective (matMap (n := 4) C.fm)
    (LinearMap.ker_eq_bot.2 (matMap_injective C.fm)))
  exact LinearMap.congr_fun this A

/-- Density matrices to `K`. -/
def F : Matrix (Fin 4) (Fin 4) 𝕜 →ᵃ[ℝ] U N := C.I.g.comp (matMap C.fm).toAffineMap

/-- `K` back to matrices. -/
def G : U N →ᵃ[ℝ] Matrix (Fin 4) (Fin 4) 𝕜 := C.Linv.toAffineMap.comp C.I.f

theorem F_apply (ρ : Matrix (Fin 4) (Fin 4) 𝕜) : C.F ρ = C.I.g (matMap C.fm ρ) := rfl

theorem mm_mem {ρ : Matrix (Fin 4) (Fin 4) 𝕜} (hρ : ρ ∈ states 𝕜 (Fin 4)) :
    matMap C.fm ρ ∈ St 4 d := C.states_eq ▸ mem_image_of_mem _ hρ

theorem F_mem {ρ : Matrix (Fin 4) (Fin 4) 𝕜} (hρ : ρ ∈ states 𝕜 (Fin 4)) : C.F ρ ∈ K :=
  C.I.hg (C.mm_mem hρ)

theorem GF {ρ : Matrix (Fin 4) (Fin 4) 𝕜} (hρ : ρ ∈ states 𝕜 (Fin 4)) : C.G (C.F ρ) = ρ := by
  show C.Linv (C.I.f (C.I.g (matMap C.fm ρ))) = ρ
  rw [C.I.hfg _ (C.mm_mem hρ), C.Linv_mm]

theorem G_mem_FG {x : U N} (hx : x ∈ K) : C.G x ∈ states 𝕜 (Fin 4) ∧ C.F (C.G x) = x := by
  have h1 : C.I.f x ∈ matMap C.fm '' states 𝕜 (Fin 4) := C.states_eq ▸ C.I.hf hx
  obtain ⟨ρ, hρ, hρx⟩ := h1
  have hG : C.G x = ρ := by show C.Linv (C.I.f x) = ρ; rw [← hρx, C.Linv_mm]
  refine ⟨hG ▸ hρ, ?_⟩
  rw [hG, F_apply, hρx, C.I.hgf x hx]

theorem image_F : C.F '' states 𝕜 (Fin 4) = K := by
  ext x; constructor
  · rintro ⟨ρ, hρ, rfl⟩; exact C.F_mem hρ
  · intro hx; exact ⟨C.G x, (C.G_mem_FG hx).1, (C.G_mem_FG hx).2⟩

theorem F_injOn : InjOn C.F (states 𝕜 (Fin 4)) := fun ρ hρ σ hσ h => by
  rw [← C.GF hρ, h, C.GF hσ]

/-- The extreme points of `K` are the images of the pure states. -/
theorem ext_eq : extremePoints ℝ K =
    C.F '' {ρ | ∃ ξ : Fin 4 → 𝕜, star ξ ⬝ᵥ ξ = 1 ∧ ρ = pure ξ} := by
  rw [← (rankBoundary 𝕜).2.2.2.1]
  ext x; constructor
  · intro hx
    refine ⟨C.G x, ?_, (C.G_mem_FG hx.1).2⟩
    exact Reverse.extreme_transfer C.G C.F (fun y hy => (C.G_mem_FG hy).1) (fun ρ hρ => C.F_mem hρ)
      (fun y hy => (C.G_mem_FG hy).2) (fun ρ hρ => C.GF hρ) hx
  · rintro ⟨ρ, hρ, rfl⟩
    exact Reverse.extreme_transfer C.F C.G (fun ρ hρ => C.F_mem hρ) (fun y hy => (C.G_mem_FG hy).1)
      (fun ρ hρ => C.GF hρ) (fun y hy => (C.G_mem_FG hy).2) hρ

theorem ext_eq' : extremePoints ℝ K = C.F '' (states 𝕜 (Fin 4)).extremePoints ℝ := by
  rw [C.ext_eq, (rankBoundary 𝕜).2.2.2.1]

/-! ### The coefficient map -/

/-- The coefficients of `x ↦ Re tr (Q G(x))`. -/
def Ξ : Matrix (Fin 4) (Fin 4) 𝕜 →ₗ[ℝ] ℝ × U N where
  toFun Q := coefOf ((fvalL Q).toAffineMap.comp C.G)
  map_add' P Q := by
    simp only [coefOf, AffineMap.comp_apply, LinearMap.coe_toAffineMap, AffineMap.comp_linear,
      LinearMap.toAffineMap_linear, LinearMap.coe_comp, Function.comp_apply]
    ext <;> simp [fvalL, fval_add_left]
  map_smul' r Q := by
    simp only [coefOf, AffineMap.comp_apply, LinearMap.coe_toAffineMap, AffineMap.comp_linear,
      LinearMap.toAffineMap_linear, LinearMap.coe_comp, Function.comp_apply]
    ext <;> simp [fvalL, fval_smul_left]

theorem affEval_Ξ (Q : Matrix (Fin 4) (Fin 4) 𝕜) (x : U N) :
    affEval (C.Ξ Q) x = fval Q (C.G x) := affEval_coefOf _ x

theorem affEval_Ξ_F (Q : Matrix (Fin 4) (Fin 4) 𝕜) {ρ : Matrix (Fin 4) (Fin 4) 𝕜}
    (hρ : ρ ∈ states 𝕜 (Fin 4)) : affEval (C.Ξ Q) (C.F ρ) = fval Q ρ := by
  rw [affEval_Ξ, C.GF hρ]

theorem adim_K (C : Coords 𝕜 d N K) : adim K = N := by
  unfold adim
  rw [← direction_affineSpan, C.hfull, AffineSubspace.direction_top, finrank_top]
  simp

theorem finrank_H (C : Coords 𝕜 d N K) : finrank ℝ (H (𝕜 := 𝕜)) = finrank ℝ (ℝ × U N) := by
  rw [(hermEquiv C.fm).finrank_eq, finrank_prod, finrank_self, finrank_fin_fun]
  have h1 := finrank_vectorSpan_St C.allowed
  have h2 := C.I.adim_eq
  rw [C.adim_K] at h2
  omega

theorem Ξ_injOn {Q : Matrix (Fin 4) (Fin 4) 𝕜} (hQ : Q.IsHermitian) (h0 : C.Ξ Q = 0) : Q = 0 :=
  herm_eq_zero hQ fun ρ hρ => by rw [← C.affEval_Ξ_F Q hρ, h0]; simp [affEval]

theorem bij : Function.Bijective (C.Ξ ∘ₗ (H (𝕜 := 𝕜)).subtype) := by
  have hinj : Function.Injective (C.Ξ ∘ₗ (H (𝕜 := 𝕜)).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Q hQ
    exact Subtype.ext (C.Ξ_injOn Q.2 hQ)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank C.finrank_H).1 hinj⟩

/-- The inverse of `Ξ` on Hermitian matrices. -/
def Ξinv : (ℝ × U N) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) 𝕜 :=
  (H (𝕜 := 𝕜)).subtype ∘ₗ (LinearEquiv.ofBijective _ C.bij).symm.toLinearMap

theorem Ξ_Ξinv (e : ℝ × U N) : C.Ξ (C.Ξinv e) = e :=
  (LinearEquiv.ofBijective _ C.bij).apply_symm_apply e

theorem Ξinv_herm (e : ℝ × U N) : (C.Ξinv e).IsHermitian :=
  ((LinearEquiv.ofBijective _ C.bij).symm e).2

theorem Ξinv_Ξ {Q : Matrix (Fin 4) (Fin 4) 𝕜} (hQ : Q.IsHermitian) : C.Ξinv (C.Ξ Q) = Q := by
  have := (LinearEquiv.ofBijective _ C.bij).symm_apply_apply ⟨Q, hQ⟩
  exact congrArg Subtype.val this

/-- Every affine function is `Ξ` of a Hermitian matrix. -/
theorem exists_herm (e : ℝ × U N) : ∃ Q : Matrix (Fin 4) (Fin 4) 𝕜, Q.IsHermitian ∧ C.Ξ Q = e :=
  ⟨C.Ξinv e, C.Ξinv_herm e, C.Ξ_Ξinv e⟩

end Coords

end Coords

end ProjectiveFaces.OrderFourExample
