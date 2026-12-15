module

public import ProjectiveFaces.OrderFourExample.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The support family of the state space at the maximally mixed state

Normalize at `c = I/N` (`N` the size). The nonnegative normalized functionals are
`ρ ↦ Re tr (P ρ)` with `P` positive semidefinite of trace `N`; such a functional vanishes at a
pure state `u u*` exactly when `P u = 0`. So the family `E` of normalized supports with two
distinct extreme zeros is the set of positive semidefinite `P` of trace `N` whose kernel
contains an orthonormal pair, that is, of rank at most `N - 2`. It is compact, and any two
pure states are zeros of `N ψ ψ*` for a unit `ψ` orthogonal to both.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open Matrix Set
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

variable (𝕜 n) in
/-- The normalizing point `I/N`. -/
def cen : Matrix n n 𝕜 := (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)

variable (𝕜 n) in
/-- The family `E`: Hermitian `P` whose functional is nonnegative on the states, equal to one at
`I/N`, and zero at two distinct extreme points. -/
def famE : Set (Matrix n n 𝕜) :=
  {P | P.IsHermitian ∧ (∀ ρ ∈ states 𝕜 n, 0 ≤ fval P ρ) ∧ fval P (cen 𝕜 n) = 1 ∧
    ∃ p ∈ (states 𝕜 n).extremePoints ℝ, ∃ q ∈ (states 𝕜 n).extremePoints ℝ, p ≠ q ∧
      fval P p = 0 ∧ fval P q = 0}

variable (𝕜 n) in
/-- Positive semidefinite matrices of trace `N` whose kernel contains an orthonormal pair. -/
def kerPair : Set (Matrix n n 𝕜) :=
  {P | P.PosSemidef ∧ RCLike.re P.trace = Fintype.card n ∧
    ∃ u w : n → 𝕜, star u ⬝ᵥ u = 1 ∧ star w ⬝ᵥ w = 1 ∧ star u ⬝ᵥ w = 0 ∧
      P *ᵥ u = 0 ∧ P *ᵥ w = 0}

theorem fval_cen (P : Matrix n n 𝕜) :
    fval P (cen 𝕜 n) = (Fintype.card n : ℝ)⁻¹ * RCLike.re P.trace := by
  rw [cen, fval_smul, fval, Matrix.mul_one]

/-- Normalizing a nonzero vector. -/
theorem normalize {x : n → 𝕜} (hx : x ≠ 0) :
    ∃ w : n → 𝕜, star w ⬝ᵥ w = 1 ∧ x = Real.sqrt (RCLike.re (star x ⬝ᵥ x)) • w := by
  set t := RCLike.re (star x ⬝ᵥ x) with ht
  have htpos : 0 < t := re_star_dot_self_pos hx
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 htpos
  refine ⟨(Real.sqrt t)⁻¹ • x, ?_, ?_⟩
  · rw [star_smul, star_trivial ((Real.sqrt t)⁻¹ : ℝ), smul_dotProduct, dotProduct_smul,
      star_dot_self_eq, ← ht, smul_smul, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt htpos.le, inv_mul_cancel₀ htpos.ne', RCLike.ofReal_one]
  · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

theorem card_pos_of_unit {u : n → 𝕜} (hu : star u ⬝ᵥ u = 1) : (0 : ℝ) < Fintype.card n := by
  have : Nonempty n := by
    by_contra hne; rw [not_nonempty_iff] at hne
    simp [dotProduct, Finset.univ_eq_empty] at hu
  exact_mod_cast Fintype.card_pos

theorem pure_real_smul (r : ℝ) (w : n → 𝕜) : pure (r • w) = (r * r) • pure w := by
  rw [pure, pure, star_smul, star_trivial r, smul_vecMulVec, vecMulVec_smul, smul_smul]

/-- **Nonnegativity on the states is positive semidefiniteness.** -/
theorem posSemidef_of_nonneg {P : Matrix n n 𝕜} (hH : P.IsHermitian)
    (h : ∀ ρ ∈ states 𝕜 n, 0 ≤ fval P ρ) : P.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [RCLike.nonneg_iff]
  refine ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨w, hw, hxw⟩ := normalize hx
  rw [hxw]
  have := h _ (pure_mem hw)
  rw [fval_pure] at this
  rw [star_smul, star_trivial, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul,
    RCLike.smul_re]
  exact mul_nonneg (mul_self_nonneg _) this

theorem mulVec_eq_zero_of_fval {P : Matrix n n 𝕜} (hP : P.PosSemidef) {u : n → 𝕜}
    (hu : star u ⬝ᵥ u = 1) (h : fval P (pure u) = 0) : P *ᵥ u = 0 := by
  have h1 := (fval_eq_zero_iff hP (pure_posSemidef u)).1 h
  have h2 : (P * pure u) *ᵥ u = P *ᵥ u := by
    rw [← mulVec_mulVec, pure_mulVec, hu, one_smul]
  rw [← h2, h1, zero_mulVec]

theorem fval_pure_of_mulVec {P : Matrix n n 𝕜} {u : n → 𝕜} (h : P *ᵥ u = 0) :
    fval P (pure u) = 0 := by
  rw [fval_pure, h]; simp

/-- Distinct pure states have non-proportional vectors. -/
theorem pure_eq_of_smul {u w : n → 𝕜} (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) {c : 𝕜}
    (hc : w = c • u) : pure w = pure u := by
  subst hc
  have hcc : star c * c = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul,
      mul_one] at hw
    exact hw
  rw [pure, pure, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm, hcc, one_smul]

/-- **The family is the set of positive semidefinite matrices of trace `N` with an orthonormal
pair in the kernel.** -/
theorem famE_eq : famE 𝕜 n = kerPair 𝕜 n := by
  ext P
  constructor
  · rintro ⟨hH, hnn, hc, p, hp, q, hq, hpq, hzp, hzq⟩
    have hP := posSemidef_of_nonneg hH hnn
    refine ⟨hP, ?_, ?_⟩
    · rw [fval_cen] at hc
      obtain ⟨u, hu, -⟩ := extreme_pure hp
      have hN := card_pos_of_unit hu
      rw [inv_mul_eq_iff_eq_mul₀ hN.ne', mul_one] at hc
      exact hc
    obtain ⟨u, hu, rfl⟩ := extreme_pure hp
    obtain ⟨w, hw, rfl⟩ := extreme_pure hq
    have hPu := mulVec_eq_zero_of_fval hP hu hzp
    have hPw := mulVec_eq_zero_of_fval hP hw hzq
    set w' := w - (star u ⬝ᵥ w) • u with hw'
    have hw'0 : w' ≠ 0 := by
      intro h0; rw [hw', sub_eq_zero] at h0
      exact hpq (pure_eq_of_smul hu hw h0).symm
    obtain ⟨z, hz, hz'⟩ := normalize hw'0
    have hsq : 0 < Real.sqrt (RCLike.re (star w' ⬝ᵥ w')) :=
      Real.sqrt_pos.2 (re_star_dot_self_pos hw'0)
    have horth : star u ⬝ᵥ w' = 0 := by
      rw [hw', dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one, sub_self]
    have hPw' : P *ᵥ w' = 0 := by rw [hw', mulVec_sub, mulVec_smul, hPu, hPw]; simp
    refine ⟨u, z, hu, hz, ?_, hPu, ?_⟩
    · rw [hz', dotProduct_smul] at horth
      exact (smul_eq_zero.1 horth).resolve_left hsq.ne'
    · rw [hz', mulVec_smul] at hPw'
      exact (smul_eq_zero.1 hPw').resolve_left hsq.ne'
  · rintro ⟨hP, htr, u, w, hu, hw, huw, hPu, hPw⟩
    refine ⟨hP.isHermitian, fun ρ hρ => fval_nonneg hP hρ.1, ?_, pure u, pure_extreme hu,
      pure w, pure_extreme hw, ?_, fval_pure_of_mulVec hPu, fval_pure_of_mulVec hPw⟩
    · rw [fval_cen, htr]
      exact inv_mul_cancel₀ (card_pos_of_unit hu).ne'
    · intro h
      have h1 : pure u *ᵥ u = u := by rw [pure_mulVec, hu, one_smul]
      have h2 : pure w *ᵥ u = 0 := by
        rw [pure_mulVec, star_dotProduct, huw, star_zero, zero_smul]
      have : u = 0 := by rw [← h1, h, h2]
      simp [this] at hu

/-- For `N ≥ 3` some unit vector is orthogonal to two given vectors. -/
theorem exists_unit_orth (hn : 2 < Fintype.card n) (u w : n → 𝕜) :
    ∃ ψ : n → 𝕜, star ψ ⬝ᵥ ψ = 1 ∧ star ψ ⬝ᵥ u = 0 ∧ star ψ ⬝ᵥ w = 0 := by
  let M : Matrix (Fin 2) n 𝕜 := Matrix.of ![star u, star w]
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hn)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hxu : star u ⬝ᵥ x = 0 := by
    have := congrFun (LinearMap.mem_ker.1 hx) 0; exact this
  have hxw : star w ⬝ᵥ x = 0 := by
    have := congrFun (LinearMap.mem_ker.1 hx) 1; exact this
  obtain ⟨ψ, hψ, hxψ⟩ := normalize hx0
  have hsq : 0 < Real.sqrt (RCLike.re (star x ⬝ᵥ x)) :=
    Real.sqrt_pos.2 (re_star_dot_self_pos hx0)
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [hxψ, dotProduct_smul] at hxu
    rw [star_dotProduct, (smul_eq_zero.1 hxu).resolve_left hsq.ne', star_zero]
  · rw [hxψ, dotProduct_smul] at hxw
    rw [star_dotProduct, (smul_eq_zero.1 hxw).resolve_left hsq.ne', star_zero]

theorem scaled_mulVec {ψ v : n → 𝕜} (hv : star ψ ⬝ᵥ v = 0) :
    ((Fintype.card n : ℝ) • pure ψ) *ᵥ v = 0 := by
  rw [smul_mulVec, pure_mulVec, hv, zero_smul, smul_zero]

theorem scaled_posSemidef (ψ : n → 𝕜) : ((Fintype.card n : ℝ) • pure ψ).PosSemidef :=
  (pure_posSemidef ψ).smul (Nat.cast_nonneg _)

theorem fval_scaled_cen {ψ : n → 𝕜} (hψ : star ψ ⬝ᵥ ψ = 1) :
    fval ((Fintype.card n : ℝ) • pure ψ) (cen 𝕜 n) = 1 := by
  rw [fval_cen, trace_smul, trace_pure, hψ, RCLike.smul_re]
  simp only [RCLike.one_re, mul_one]
  exact inv_mul_cancel₀ (card_pos_of_unit hψ).ne'

theorem pure_ne_of_orth {a c : n → 𝕜} (ha : star a ⬝ᵥ a = 1) (hca : star c ⬝ᵥ a = 0) :
    pure a ≠ pure c := by
  intro h
  have h1 : pure a *ᵥ a = a := by rw [pure_mulVec, ha, one_smul]
  have h2 : pure c *ᵥ a = 0 := by rw [pure_mulVec, hca, zero_smul]
  have : a = 0 := by rw [← h1, h, h2]
  simp [this] at ha

/-- **Condition (a): every two pure states are zeros of a common member**, namely `N ψ ψ*` for
a unit `ψ` orthogonal to both (`N ≥ 3`). -/
theorem common_zero (hn : 2 < Fintype.card n) {p q : Matrix n n 𝕜}
    (hp : p ∈ (states 𝕜 n).extremePoints ℝ) (hq : q ∈ (states 𝕜 n).extremePoints ℝ)
    (hpq : p ≠ q) : ∃ ψ : n → 𝕜, star ψ ⬝ᵥ ψ = 1 ∧ (Fintype.card n : ℝ) • pure ψ ∈ famE 𝕜 n ∧
      fval ((Fintype.card n : ℝ) • pure ψ) p = 0 ∧ fval ((Fintype.card n : ℝ) • pure ψ) q = 0 := by
  obtain ⟨u, hu, rfl⟩ := extreme_pure hp
  obtain ⟨w, hw, rfl⟩ := extreme_pure hq
  obtain ⟨ψ, hψ, hψu, hψw⟩ := exists_unit_orth hn u w
  have hP := scaled_posSemidef (𝕜 := 𝕜) ψ
  have z1 := fval_pure_of_mulVec (scaled_mulVec hψu)
  have z2 := fval_pure_of_mulVec (scaled_mulVec hψw)
  exact ⟨ψ, hψ, ⟨hP.isHermitian, fun ρ hρ => fval_nonneg hP hρ.1, fval_scaled_cen hψ, pure u, hp,
    pure w, hq, hpq, z1, z2⟩, z1, z2⟩

variable (𝕜 n) in
/-- The rank-one members `N ψ ψ*`. -/
def rankOneFam : Set (Matrix n n 𝕜) :=
  {P | ∃ ψ : n → 𝕜, star ψ ⬝ᵥ ψ = 1 ∧ P = (Fintype.card n : ℝ) • pure ψ}

theorem rankOneFam_subset (hn : 2 < Fintype.card n) : rankOneFam 𝕜 n ⊆ famE 𝕜 n := by
  rintro _ ⟨ψ, hψ, rfl⟩
  obtain ⟨a, ha, haψ, -⟩ := exists_unit_orth hn ψ ψ
  obtain ⟨c, hc, hcψ, hca⟩ := exists_unit_orth hn ψ a
  have hP := scaled_posSemidef (𝕜 := 𝕜) ψ
  have hψa : star ψ ⬝ᵥ a = 0 := by rw [star_dotProduct, haψ, star_zero]
  have hψc : star ψ ⬝ᵥ c = 0 := by rw [star_dotProduct, hcψ, star_zero]
  exact ⟨hP.isHermitian, fun ρ hρ => fval_nonneg hP hρ.1, fval_scaled_cen hψ, pure a,
    pure_extreme ha, pure c, pure_extreme hc, pure_ne_of_orth ha hca,
    fval_pure_of_mulVec (scaled_mulVec hψa), fval_pure_of_mulVec (scaled_mulVec hψc)⟩

end ProjectiveFaces.OrderFourExample
