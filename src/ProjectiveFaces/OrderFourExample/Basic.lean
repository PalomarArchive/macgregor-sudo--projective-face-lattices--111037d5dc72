module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Convex.Extreme

/-!
# Density matrices: trace pairings, zeros and extreme points

For `𝕜 = ℝ` or `ℂ` (any `RCLike` field) the state space is the set of positive semidefinite
matrices of trace one. The affine functional attached to a Hermitian `P` is
`ρ ↦ Re tr (P ρ)`. For positive semidefinite `P` and `ρ` this is nonnegative, and it vanishes
exactly when `P ρ = 0`; writing `ρ` as a sum of rank-one terms `v v*` reduces this to the
quadratic form of `P`. The extreme points of the state space are the pure states `v v*` with
`v* v = 1`: a pure state is exposed by `1 - v v*`, and a mixed state splits off one rank-one
summand. These are the standard facts about the state space of a matrix algebra.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open Matrix
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

variable (𝕜 n) in
/-- The state space: positive semidefinite matrices of trace one. -/
def states : Set (Matrix n n 𝕜) := {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

/-- The real affine functional `ρ ↦ Re tr (P ρ)`. -/
def fval (P ρ : Matrix n n 𝕜) : ℝ := RCLike.re (P * ρ).trace

/-- The pure state of a vector. -/
def pure (v : n → 𝕜) : Matrix n n 𝕜 := vecMulVec v (star v)

theorem fval_pure (P : Matrix n n 𝕜) (v : n → 𝕜) :
    fval P (pure v) = RCLike.re (star v ⬝ᵥ P *ᵥ v) := by
  rw [fval, pure, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem fval_add (P ρ σ : Matrix n n 𝕜) : fval P (ρ + σ) = fval P ρ + fval P σ := by
  simp [fval, Matrix.mul_add, trace_add]

theorem fval_smul (P ρ : Matrix n n 𝕜) (r : ℝ) : fval P (r • ρ) = r * fval P ρ := by
  simp [fval, Matrix.mul_smul, trace_smul, RCLike.smul_re]

theorem fval_sum {ι : Type*} (s : Finset ι) (P : Matrix n n 𝕜) (ρ : ι → Matrix n n 𝕜) :
    fval P (∑ i ∈ s, ρ i) = ∑ i ∈ s, fval P (ρ i) := by
  simp [fval, Matrix.mul_sum, trace_sum]

theorem fval_sub (P ρ σ : Matrix n n 𝕜) : fval P (ρ - σ) = fval P ρ - fval P σ := by
  simp [fval, Matrix.mul_sub, trace_sub]

/-- A quadratic form value of a Hermitian matrix with zero real part is zero. -/
theorem quad_eq_zero {P : Matrix n n 𝕜} (hP : P.IsHermitian) {v : n → 𝕜}
    (h : RCLike.re (star v ⬝ᵥ P *ᵥ v) = 0) : star v ⬝ᵥ P *ᵥ v = 0 :=
  RCLike.ext (by simpa using h) (by simpa using hP.im_star_dotProduct_mulVec_self v)

/-- **Trace pairing of positive matrices.** `Re tr (P ρ) ≥ 0`, with equality only when
`P ρ = 0`. -/
theorem fval_nonneg_zero {P ρ : Matrix n n 𝕜} (hP : P.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ fval P ρ ∧ (fval P ρ = 0 → P * ρ = 0) := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hρ
  have hnn : ∀ i, 0 ≤ RCLike.re (star (v i) ⬝ᵥ P *ᵥ v i) := fun i => hP.re_dotProduct_nonneg _
  have hterm : ∀ i, fval P (vecMulVec (v i) (star (v i))) = RCLike.re (star (v i) ⬝ᵥ P *ᵥ v i) :=
    fun i => fval_pure P (v i)
  rw [fval_sum]; simp only [hterm]
  refine ⟨Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 h0
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [mul_vecMulVec, hP.dotProduct_mulVec_zero_iff.1 (quad_eq_zero hP.isHermitian (hz i hi)),
    zero_vecMulVec]

theorem fval_nonneg {P ρ : Matrix n n 𝕜} (hP : P.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ fval P ρ := (fval_nonneg_zero hP hρ).1

theorem fval_eq_zero_iff {P ρ : Matrix n n 𝕜} (hP : P.PosSemidef) (hρ : ρ.PosSemidef) :
    fval P ρ = 0 ↔ P * ρ = 0 :=
  ⟨(fval_nonneg_zero hP hρ).2, fun h => by simp [fval, h]⟩

/-! ### Pure states -/

theorem pure_posSemidef (v : n → 𝕜) : (pure v).PosSemidef := posSemidef_vecMulVec_self_star v

theorem trace_pure (v : n → 𝕜) : (pure v).trace = star v ⬝ᵥ v := by
  rw [pure, trace_vecMulVec, dotProduct_comm]

theorem pure_mem {v : n → 𝕜} (hv : star v ⬝ᵥ v = 1) : pure v ∈ states 𝕜 n :=
  ⟨pure_posSemidef v, by rw [trace_pure, hv]⟩

theorem pure_mulVec (v w : n → 𝕜) : pure v *ᵥ w = (star v ⬝ᵥ w) • v := by
  rw [pure, vecMulVec_mulVec, op_smul_eq_smul]

theorem mul_pure (M : Matrix n n 𝕜) (v : n → 𝕜) : M * pure v = vecMulVec (M *ᵥ v) (star v) :=
  mul_vecMulVec _ _ _

theorem pure_conjTranspose (v : n → 𝕜) : (pure v)ᴴ = pure v := by
  rw [pure, conjTranspose_vecMulVec, star_star]

theorem pure_mul_pure {v : n → 𝕜} (hv : star v ⬝ᵥ v = 1) : pure v * pure v = pure v := by
  rw [mul_pure, pure_mulVec, hv, one_smul]; rfl

/-- The complementary projection, which exposes the pure state. -/
def compl (v : n → 𝕜) : Matrix n n 𝕜 := 1 - pure v

theorem compl_posSemidef {v : n → 𝕜} (hv : star v ⬝ᵥ v = 1) : (compl v).PosSemidef := by
  have hH : (compl v)ᴴ = compl v := by rw [compl, conjTranspose_sub, conjTranspose_one,
    pure_conjTranspose]
  have hsq : (compl v)ᴴ * compl v = compl v := by
    rw [hH, compl, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, pure_mul_pure hv]
    abel
  rw [← hsq]; exact posSemidef_conjTranspose_mul_self _

/-- The only state annihilated by `1 - v v*` is `v v*`. -/
theorem eq_pure_of_compl {v : n → 𝕜} (hv : star v ⬝ᵥ v = 1) {ρ : Matrix n n 𝕜}
    (hρ : ρ ∈ states 𝕜 n) (h : compl v * ρ = 0) : ρ = pure v := by
  have h1 : ρ = pure v * ρ := by
    rw [compl, sub_mul, one_mul, sub_eq_zero] at h; exact h
  have h2 : ρ = ρ * pure v := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, pure_conjTranspose, hρ.1.isHermitian.eq] at this
  have h3 : ρ = vecMulVec (((star v ᵥ* ρ) ⬝ᵥ v) • v) (star v) := by
    conv_lhs => rw [h2, h1]
    rw [pure, vecMulVec_mul, mul_vecMulVec, vecMulVec_mulVec, op_smul_eq_smul]
  have htr : (star v ᵥ* ρ) ⬝ᵥ v = 1 := by
    have := hρ.2
    rw [h3, smul_vecMulVec, show vecMulVec v (star v) = pure v from rfl, trace_smul, trace_pure,
      hv, smul_eq_mul, mul_one] at this
    exact this
  rw [h3, htr, one_smul]; rfl

/-- **Pure states are extreme points.** -/
theorem pure_extreme {v : n → 𝕜} (hv : star v ⬝ᵥ v = 1) :
    pure v ∈ (states 𝕜 n).extremePoints ℝ := by
  refine ⟨pure_mem hv, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hx⟩ := hseg
  have hC := compl_posSemidef hv
  have h0 : fval (compl v) (pure v) = 0 := by
    rw [fval, compl, sub_mul, one_mul, pure_mul_pure hv, sub_self]; simp
  rw [← hx, fval_add, fval_smul, fval_smul] at h0
  have n1 := fval_nonneg hC hx₁.1
  have n2 := fval_nonneg hC hx₂.1
  have z1 : fval (compl v) x₁ = 0 := by nlinarith
  exact eq_pure_of_compl hv hx₁ ((fval_eq_zero_iff hC hx₁.1).1 z1)

/-! ### Extreme points are pure -/

theorem star_dot_self_eq (v : n → 𝕜) :
    star v ⬝ᵥ v = ((RCLike.re (star v ⬝ᵥ v) : ℝ) : 𝕜) := by
  have h := (isHermitian_one (n := n) (α := 𝕜)).im_star_dotProduct_mulVec_self v
  rw [one_mulVec] at h
  exact (RCLike.re_add_im (star v ⬝ᵥ v)).symm.trans (by rw [h]; simp)

theorem re_star_dot_self_pos {v : n → 𝕜} (hv : v ≠ 0) : 0 < RCLike.re (star v ⬝ᵥ v) := by
  have := (PosDef.one : (1 : Matrix n n 𝕜).PosDef).re_dotProduct_pos hv
  rwa [one_mulVec] at this

theorem trace_eq_re {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    ρ.trace = ((RCLike.re ρ.trace : ℝ) : 𝕜) := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hρ
  simp only [trace_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.algebraMap_eq_ofReal, ← pure, trace_pure]; exact star_dot_self_eq _

/-- **Extreme points of the state space are pure.** -/
theorem extreme_pure {ρ : Matrix n n 𝕜} (hρ : ρ ∈ (states 𝕜 n).extremePoints ℝ) :
    ∃ v : n → 𝕜, star v ⬝ᵥ v = 1 ∧ ρ = pure v := by
  obtain ⟨⟨hpsd, htr⟩, hext⟩ := hρ
  obtain ⟨m, v, hsum⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hpsd
  -- some summand is nonzero
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hall; push Not at hall
    rw [hsum] at htr; simp [hall] at htr
  set t := RCLike.re (star (v i) ⬝ᵥ v i) with ht
  have htpos : 0 < t := re_star_dot_self_pos hi
  set A := t⁻¹ • pure (v i) with hA
  set R := ρ - pure (v i) with hR
  have hRsum : R = ∑ j ∈ Finset.univ.erase i, pure (v j) := by
    rw [hR, hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp [pure]
  have hRpsd : R.PosSemidef := by
    rw [hRsum]; exact posSemidef_sum _ fun j _ => pure_posSemidef _
  have htrR : RCLike.re R.trace = 1 - t := by
    rw [hR, trace_sub, htr, trace_pure, map_sub]; simp [ht]
  have hAmem : A ∈ states 𝕜 n := by
    refine ⟨(pure_posSemidef _).smul (inv_nonneg.2 htpos.le), ?_⟩
    rw [hA, trace_smul, trace_pure, star_dot_self_eq, ← ht]
    rw [RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul, inv_mul_cancel₀ htpos.ne',
      RCLike.ofReal_one]
  have hρA : ρ = A := by
    have hle : t ≤ 1 := by
      have := (RCLike.nonneg_iff.1 hRpsd.trace_nonneg).1
      linarith
    rcases hle.lt_or_eq with hlt | heq
    · have hB : (1 - t)⁻¹ • R ∈ states 𝕜 n := by
        refine ⟨hRpsd.smul (inv_nonneg.2 (by linarith)), ?_⟩
        rw [trace_smul, trace_eq_re hRpsd, htrR, RCLike.real_smul_eq_coe_mul,
          ← RCLike.ofReal_mul, inv_mul_cancel₀ (by linarith), RCLike.ofReal_one]
      have hseg : ρ ∈ openSegment ℝ A ((1 - t)⁻¹ • R) := by
        refine ⟨t, 1 - t, htpos, by linarith, by ring, ?_⟩
        rw [hA, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul, smul_smul,
          mul_inv_cancel₀ (by linarith : (1 - t) ≠ 0), one_smul, hR]
        abel
      exact (hext hAmem hB hseg).symm
    · have hR0 : R = 0 := by
        rw [← hRpsd.trace_eq_zero_iff, trace_eq_re hRpsd, htrR, heq]; simp
      rw [hA, heq, inv_one, one_smul]
      rw [hR, sub_eq_zero] at hR0; exact hR0
  refine ⟨((Real.sqrt t)⁻¹ : ℝ) • v i, ?_, ?_⟩
  · rw [star_smul, star_trivial ((√t)⁻¹ : ℝ), smul_dotProduct, dotProduct_smul, star_dot_self_eq, ← ht,
      smul_smul, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul]
    rw [← mul_inv, Real.mul_self_sqrt htpos.le, inv_mul_cancel₀ htpos.ne', RCLike.ofReal_one]
  · rw [hρA, hA, pure, pure, star_smul, star_trivial ((√t)⁻¹ : ℝ), smul_vecMulVec, vecMulVec_smul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt htpos.le]

end ProjectiveFaces.OrderFourExample
