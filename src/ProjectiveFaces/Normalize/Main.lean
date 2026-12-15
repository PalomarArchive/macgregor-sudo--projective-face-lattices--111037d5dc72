module

public import ProjectiveFaces.Normalize.Scale

/-!
# Trace adjustment for arbitrary cone equivalences

The paper's Proposition 4.8. Let `V` be a real vector space with a linear functional `η` and a
set `C` (the cone over a compact convex body placed at height `η = 1`), and let
`Φ : V ≃ Herm n d` be a linear equivalence carrying `C` onto the positive cone of an allowed model,
with `η > 0` on `C ∖ {0}`. Then there is a linear automorphism `Ψ` of `Herm n d` preserving the
positive cone with `htr ∘ Ψ ∘ Φ = η`. Consequently `Ψ ∘ Φ` carries the section `C ∩ {η = 1}`
bijectively onto `St n d`.

Proof (as in the paper): write `η ∘ Φ⁻¹ = ⟨T, ·⟩` (the pairing is positive definite), diagonalize
`T = g(diag(t))` by a Jordan automorphism `g`, note `tᵢ = η(Φ⁻¹ g(Eᵢᵢ)) > 0`, and put
`Ψ(S) = D g⁻¹(S) D` with `D = diag(√tᵢ)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Normalize

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral

set_option linter.unusedSectionVars false

variable {n d : ℕ}

/-- Every linear functional on `Herm n d` is `⟨T, ·⟩` for some `T ∈ Herm n d`. -/
theorem exists_hinner_rep (l : hermSub n d →ₗ[ℝ] ℝ) :
    ∃ T : hermSub n d, ∀ S : hermSub n d, l S = hinner (T : Mat n) S := by
  let L : hermSub n d →ₗ[ℝ] Module.Dual ℝ (hermSub n d) :=
    (hinnerBil n).compl₁₂ (hermSub n d).subtype (hermSub n d).subtype
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun T hT => ?_
    have h := LinearMap.congr_fun hT T
    exact Subtype.ext (hinner_self_eq_zero.1 h)
  have hfin : Module.finrank ℝ (hermSub n d) = Module.finrank ℝ (Module.Dual ℝ (hermSub n d)) :=
    (Subspace.dual_finrank_eq).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj
  obtain ⟨T, hT⟩ := hsurj l
  refine ⟨T, fun S => ?_⟩
  rw [← hT]
  exact LinearMap.compl₁₂_apply _ _ _ _ _

/-- The scaling `S ↦ diag(s) S diag(s)` as an automorphism of `Herm n d`, for nonzero `s`. -/
def scaleEquiv (s : Fin n → ℝ) (hs : ∀ i, s i ≠ 0) : hermSub n d ≃ₗ[ℝ] hermSub n d where
  toFun S := ⟨scaleMat s S, scaleMat_mem_herm s S.2⟩
  invFun S := ⟨scaleMat (fun i => (s i)⁻¹) S, scaleMat_mem_herm _ S.2⟩
  map_add' S T := Subtype.ext (map_add (scaleMat s) _ _)
  map_smul' r S := Subtype.ext (map_smul (scaleMat s) r _)
  left_inv S := Subtype.ext (scaleMat_inv s hs S)
  right_inv S := Subtype.ext (by
    have := scaleMat_inv (fun i => (s i)⁻¹) (fun i => inv_ne_zero (hs i)) (S : Mat n)
    simpa using this)

theorem hinner_diagUnit (i : Fin n) (X : Mat n) : hinner (diagUnit n i) X = (X i i).1.re := by
  rw [hinner_eq, Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp [diagUnit, cip_eq]
  · intro b _ hb; simp [diagUnit, hb, cip_eq]
  · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [diagUnit, ha, cip_eq]
  · simp

/-- Trace adjustment, the cone form (Proposition 4.8). -/
theorem normalizeCone (h : Allowed n d) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Φ : V ≃ₗ[ℝ] hermSub n d) (η : V →ₗ[ℝ] ℝ) (C : Set V)
    (hC : ∀ v, v ∈ C ↔ (Φ v : Mat n) ∈ PosCone n d) (hη : ∀ v ∈ C, v ≠ 0 → 0 < η v) :
    ∃ Ψ : hermSub n d ≃ₗ[ℝ] hermSub n d,
      (∀ A : hermSub n d, (Ψ A : Mat n) ∈ PosCone n d ↔ (A : Mat n) ∈ PosCone n d) ∧
      ∀ v, htr (Ψ (Φ v) : Mat n) = η v := by
  have pkg := allowedPackage h
  have hd : 1 ≤ d := by rcases h with ⟨-, h | h | h⟩ | ⟨-, h⟩ <;> omega
  obtain ⟨T, hT⟩ := exists_hinner_rep (η ∘ₗ Φ.symm.toLinearMap)
  obtain ⟨g, t, P, hg, hP, hgE, hTP, -⟩ := spectralAut h T.2
  -- the coefficients are positive
  have ht : ∀ i, 0 < t i := fun i => by
    let Pi : hermSub n d := ⟨P i, (hP.1 i).1⟩
    have h1 : t i = η (Φ.symm Pi) := by
      have := hT Pi
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at this
      rw [this, hTP, hP.hinner_sum_eq]
    rw [h1]
    refine hη _ ((hC _).2 (by simpa [Pi] using pkg.idem_mem (hP.1 i))) fun h0 => ?_
    have : (Pi : Mat n) = 0 := by
      rw [← LinearEquiv.apply_symm_apply Φ Pi, h0, map_zero]; rfl
    have h2 := (hP.1 i).2.2
    change htr (Pi : Mat n) = 1 at h2
    rw [this, htr_zero] at h2; exact zero_ne_one h2
  set s : Fin n → ℝ := fun i => Real.sqrt (t i)
  have hs : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (ht i)
  refine ⟨g.symm.trans (scaleEquiv s fun i => (hs i).ne'), fun A => ?_, fun v => ?_⟩
  · change scaleMat s (g.symm A : Mat n) ∈ PosCone n d ↔ _
    rw [scale_mem_posCone_iff h s hs, (hg.symm pkg).mem_posCone_iff pkg]
  · change htr (scaleMat s (g.symm (Φ v) : Mat n)) = η v
    have hv := hT (Φ v)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at hv
    rw [hv, htr_scaleMat]
    -- `g⁻¹ T = ∑ tᵢ Eᵢᵢ`
    let E : Fin n → hermSub n d := fun i => ⟨diagUnit n i, ((diagFrame hd).1 i).1⟩
    have hgT : g.symm T = ∑ i, t i • E i := by
      apply g.injective
      rw [LinearEquiv.apply_symm_apply, map_sum]
      apply Subtype.ext
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
      rw [hTP]
      exact Finset.sum_congr rfl fun i _ => by rw [hgE i (E i) rfl]
    rw [← (hg.symm pkg).hinner_eq pkg T (Φ v), hgT, Submodule.coe_sum]
    simp only [Submodule.coe_smul, hinner_sum_left, E, hinner_diagUnit]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.sq_sqrt (ht i).le]

/-- **Trace adjustment** (Proposition 4.8). For an allowed model, a linear equivalence
`Φ : V ≃ Herm n d` carrying `C` onto the positive cone, and a linear functional `η` positive on
`C ∖ {0}`, some linear automorphism `Ψ` of `Herm n d` preserving the positive cone satisfies
`htr (Ψ (Φ v)) = η v` for all `v`; hence the linear equivalence `v ↦ Ψ (Φ v)` maps the section
`C ∩ {η = 1}` exactly onto `St n d`. -/
theorem normalizeSection (h : Allowed n d) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Φ : V ≃ₗ[ℝ] hermSub n d) (η : V →ₗ[ℝ] ℝ) (C : Set V)
    (hC : ∀ v, v ∈ C ↔ (Φ v : Mat n) ∈ PosCone n d) (hη : ∀ v ∈ C, v ≠ 0 → 0 < η v) :
    ∃ Ψ : hermSub n d ≃ₗ[ℝ] hermSub n d,
      (∀ A : hermSub n d, (Ψ A : Mat n) ∈ PosCone n d ↔ (A : Mat n) ∈ PosCone n d) ∧
      (∀ v, htr (Ψ (Φ v) : Mat n) = η v) ∧
      ∀ v, (v ∈ C ∧ η v = 1) ↔ (Ψ (Φ v) : Mat n) ∈ St n d := by
  obtain ⟨Ψ, hΨ, hΨtr⟩ := normalizeCone h Φ η C hC hη
  refine ⟨Ψ, hΨ, hΨtr, fun v => ?_⟩
  change _ ↔ (Ψ (Φ v) : Mat n) ∈ PosCone n d ∧ htr (Ψ (Φ v) : Mat n) = 1
  rw [hΨ, hΨtr, hC]

end ProjectiveFaces.Normalize
