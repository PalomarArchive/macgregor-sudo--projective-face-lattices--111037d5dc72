module

public import ProjectiveFaces.SpinBasic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank-one symbol test in model coordinates

Let `C` be a real composition algebra of dimension `d ≥ 2`, `J(s) = s s*` on `C²` and `β` the
polarization of `det` on `Herm₂(C)`. The two algebraic facts behind the injectivity of the
rank-one symbol of the system for the second fundamental form are:

* `exists_ker_mem_plane`: for every nonzero `s` and every linear functional `ξ` on `C²`, the
  `d`-plane `Σ_{J(s)}` contains a nonzero `t` with `ξ(t) = 0`, and then `J(t)` is a positive
  multiple of `J(s)`. This is where `d ≥ 2` is used.
* `firstSymbol`: if `Q̇(J(x)) + κ ξ(x)² β(J(x), u) = 0` for all `x`, with `Q̇` homogeneous of
  degree two, `κ ≠ 0` and `ξ ≠ 0`, then `u = 0`.
* `secondSymbol`: if `ξ(x)² c = ℓ(J(x))` for all `x`, with `ℓ` linear and `ξ ≠ 0`, then `c = 0`;
  that is, no scalar component of `J` is a rank-one quadratic form.

They are the model-coordinate form of the symbol computation in the proof of the reduction
lemma for the second fundamental form, and rest on the two-by-two lemma (the planes `Σ_n` and
the polarization of `J`): J. C. Baez, *The octonions*, Bull. AMS 39 (2002), §3.4; J. Faraut and
A. Korányi, *Analysis on symmetric cones*, Ch. V.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Symbol

open CompositionAlgebra ProjectiveFaces.SpinBasic Module

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

/-- A composition algebra of dimension at least two is nontrivial. -/
theorem nontrivial_of_two_le (hC : 2 ≤ finrank ℝ C) : Nontrivial C :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

/-- `β(·, u)` as a linear functional. -/
def betaL (u : Herm2 C) : Herm2 C →ₗ[ℝ] ℝ where
  toFun n := beta n u
  map_add' n n' := by rw [beta_symm, beta_add_right, beta_symm u, beta_symm u]
  map_smul' r n := by rw [beta_symm, beta_smul_right, beta_symm]; rfl

/-- `β` is nondegenerate. -/
theorem eq_zero_of_beta (u : Herm2 C) (h : ∀ n : Herm2 C, beta n u = 0) : u = 0 := by
  obtain ⟨a, b, z⟩ := u
  have h1 := h (0, 1, 0)
  have h2 := h (1, 0, 0)
  have h3 := h (0, 0, z)
  simp only [beta, ip_zero_left, zero_mul, mul_one, one_mul, zero_add, sub_zero] at h1 h2 h3
  have hz : nf z = 0 := by rw [nf_eq_ip]; linarith
  have hz0 : z = 0 := nf_eq_zero_iff.mp hz
  ext <;> simp_all

/-- For `s ≠ 0` and any functional `ξ` on `C²`, the plane `Σ_{J(s)}` (of dimension `dim C ≥ 2`)
contains a nonzero `t` with `ξ(t) = 0`, and `J(t)` is a positive multiple of `J(s)`. -/
theorem exists_ker_mem_plane (hC : 2 ≤ finrank ℝ C) (ξ : C × C →ₗ[ℝ] ℝ) {s : C × C}
    (hs : s ≠ 0) : ∃ t : C × C, t ≠ 0 ∧ ξ t = 0 ∧ ∃ r : ℝ, 0 < r ∧ J t = r • J s := by
  have := nontrivial_of_two_le hC
  have : FiniteDimensional ℝ C := Module.finite_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨hd, ht⟩ := det_J_tr_J hs
  let Pn := plane (J s)
  have hdim : finrank ℝ Pn = finrank ℝ C := finrank_plane hd ht
  let ξr : Pn →ₗ[ℝ] ℝ := ξ.comp Pn.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker ξr
  have hle : finrank ℝ (LinearMap.range ξr) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range ξr)
  have hker : LinearMap.ker ξr ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hrn
    omega
  obtain ⟨⟨t, htP⟩, htk, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have ht0' : t ≠ 0 := fun h => ht0 (by subst h; rfl)
  refine ⟨t, ht0', htk, nsq t / tr (J s), div_pos (nsq_pos ht0') ht, ?_⟩
  exact J_of_mem_plane hd ht htP

/-- **First symbol equation, model coordinates.** Let `Q̇` be homogeneous of degree two on
`Herm₂(C)`, `ξ ≠ 0` a functional on `C²`, `κ ≠ 0`. If `Q̇(J(x)) + κ ξ(x)² β(J(x), u) = 0` for all
`x`, then `u = 0`. -/
theorem firstSymbol (hC : 2 ≤ finrank ℝ C) (Q : Herm2 C → ℝ)
    (hQ : ∀ (r : ℝ) (n : Herm2 C), Q (r • n) = r ^ 2 * Q n) (ξ : C × C →ₗ[ℝ] ℝ) (hξ : ξ ≠ 0)
    (κ : ℝ) (hκ : κ ≠ 0) (u : Herm2 C)
    (h : ∀ x : C × C, Q (J x) + κ * ξ x ^ 2 * beta (J x) u = 0) : u = 0 := by
  have := nontrivial_of_two_le hC
  -- `Q̇` vanishes on the null cone.
  have hQJ : ∀ s : C × C, Q (J s) = 0 := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · have := hQ 0 (J 0); simpa using this
    obtain ⟨t, -, hξt, r, hr, hJt⟩ := exists_ker_mem_plane hC ξ hs
    have h1 := h t
    rw [hξt, hJt, hQ] at h1
    have : r ^ 2 * Q (J s) = 0 := by simpa using h1
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have hβ1 : ∀ x : C × C, ξ x ≠ 0 → beta (J x) u = 0 := by
    intro x hx
    have h1 := h x
    rw [hQJ, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hκ (pow_ne_zero _ hx))
  obtain ⟨w, hw⟩ : ∃ w, ξ w ≠ 0 := by
    by_contra hc; push Not at hc; exact hξ (LinearMap.ext hc)
  have hβ : ∀ x : C × C, beta (J x) u = 0 := by
    intro x
    by_cases hx : ξ x ≠ 0
    · exact hβ1 x hx
    push Not at hx
    have hexp : ∀ t : ℝ, beta (J (x + t • w)) u =
        beta (J x) u + t * (2 * beta (Jpair x w) u) + t ^ 2 * beta (J w) u := by
      intro t
      rw [J_add, Jpair_smul_right, J_smul]
      simp only [beta_symm _ u, beta_add_right, beta_smul_right]
      ring
    have hne : ∀ t : ℝ, t ≠ 0 → beta (J (x + t • w)) u = 0 := fun t ht =>
      hβ1 _ (by simp [hx, ht, hw])
    have e1 := hne 1 one_ne_zero
    have e2 := hne (-1) (by norm_num)
    have e3 := hne 2 two_ne_zero
    rw [hexp] at e1 e2 e3
    nlinarith [e1, e2, e3]
  apply eq_zero_of_beta u
  have hl : betaL u = 0 := LinearMap.ext_on_range span_range_J (fun x => by
    simpa [betaL] using hβ x)
  exact fun n => LinearMap.congr_fun hl n

/-- **Second symbol equation, model coordinates.** If `ξ ≠ 0` and `ξ(x)² c = ℓ(J(x))` for all
`x`, with `ℓ` linear on `Herm₂(C)`, then `c = 0`: no scalar component of `J` has rank one. -/
theorem secondSymbol (hC : 2 ≤ finrank ℝ C) (ξ : C × C →ₗ[ℝ] ℝ) (hξ : ξ ≠ 0)
    (ℓ : Herm2 C →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ x : C × C, ξ x ^ 2 * c = ℓ (J x)) : c = 0 := by
  have := nontrivial_of_two_le hC
  have hℓ : ∀ s : C × C, ℓ (J s) = 0 := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · have : J (0 : C × C) = 0 := J_eq_zero_iff.mpr rfl
      rw [this, map_zero]
    obtain ⟨t, -, hξt, r, hr, hJt⟩ := exists_ker_mem_plane hC ξ hs
    have h1 := h t
    rw [hξt, hJt, map_smul, smul_eq_mul] at h1
    have : r * ℓ (J s) = 0 := by linarith [h1]
    exact (mul_eq_zero.mp this).resolve_left hr.ne'
  obtain ⟨w, hw⟩ : ∃ w, ξ w ≠ 0 := by
    by_contra hc; push Not at hc; exact hξ (LinearMap.ext hc)
  have h1 := h w
  rw [hℓ] at h1
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hw)

end ProjectiveFaces.Symbol
