module

public import ProjectiveFaces.OrderFourExample.Four
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The four-by-four support family as matrices of rank one or two

For a positive semidefinite `N × N` matrix `P` over `ℝ` or `ℂ` with trace `N`, the kernel
contains an orthonormal pair exactly when its dimension is at least two, that is, by rank and
nullity, exactly when `rank P ≤ N - 2`. For `N = 4` the family `E` of normalized supports with
two distinct extreme zeros (`famE`) is therefore the set of positive semidefinite matrices of
trace four and rank one or two; rank zero is excluded by the trace. This is the description
printed in the example of the four-by-four state spaces.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open Matrix Module
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Rank plus nullity for a square matrix acting on column vectors. -/
theorem rank_add_finrank_ker (P : Matrix n n 𝕜) :
    P.rank + finrank 𝕜 (LinearMap.ker P.mulVecLin) = Fintype.card n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

omit [DecidableEq n] in
/-- An orthonormal pair in the kernel forces nullity at least two. -/
theorem two_le_finrank_ker_of_pair {P : Matrix n n 𝕜} {u w : n → 𝕜} (hu : star u ⬝ᵥ u = 1)
    (hw : star w ⬝ᵥ w = 1) (huw : star u ⬝ᵥ w = 0) (hPu : P *ᵥ u = 0) (hPw : P *ᵥ w = 0) :
    2 ≤ finrank 𝕜 (LinearMap.ker P.mulVecLin) := by
  set K := LinearMap.ker P.mulVecLin with hK
  have huK : u ∈ K := by rw [hK, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hPu
  have hwK : w ∈ K := by rw [hK, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hPw
  have hwu : star w ⬝ᵥ u = 0 := by rw [star_dotProduct, huw, star_zero]
  have hli : LinearIndependent 𝕜 ![u, w] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (fun x => star u ⬝ᵥ x) hst
    have h2 := congrArg (fun x => star w ⬝ᵥ x) hst
    simp only [dotProduct_add, dotProduct_smul, hu, hw, huw, hwu, smul_eq_mul, mul_one,
      mul_zero, add_zero, zero_add, dotProduct_zero] at h1 h2
    exact ⟨h1, h2⟩
  let v : Fin 2 → K := ![⟨u, huK⟩, ⟨w, hwK⟩]
  have hv : LinearIndependent 𝕜 v := by
    apply LinearIndependent.of_comp K.subtype
    convert hli using 1
    ext i : 1
    fin_cases i <;> rfl
  simpa using hv.fintype_card_le_finrank

/-- Nullity at least two gives an orthonormal pair in the kernel (one Gram–Schmidt step). -/
theorem pair_of_two_le_finrank_ker {P : Matrix n n 𝕜}
    (h : 2 ≤ finrank 𝕜 (LinearMap.ker P.mulVecLin)) :
    ∃ u w : n → 𝕜, star u ⬝ᵥ u = 1 ∧ star w ⬝ᵥ w = 1 ∧ star u ⬝ᵥ w = 0 ∧
      P *ᵥ u = 0 ∧ P *ᵥ w = 0 := by
  set K := LinearMap.ker P.mulVecLin with hK
  have hKne : K ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at h; omega
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  have hPx : P *ᵥ x = 0 := by
    rw [hK, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hxK; exact hxK
  obtain ⟨u, hu, hxu⟩ := normalize hx0
  have hsx : 0 < Real.sqrt (RCLike.re (star x ⬝ᵥ x)) :=
    Real.sqrt_pos.2 (re_star_dot_self_pos hx0)
  have hPu : P *ᵥ u = 0 := by
    rw [hxu, mulVec_smul] at hPx
    exact (smul_eq_zero.1 hPx).resolve_left hsx.ne'
  let M : Matrix (Fin 1) n 𝕜 := Matrix.of ![star u]
  have hker : LinearMap.ker (M.mulVecLin.domRestrict K) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hyu : star u ⬝ᵥ (y : n → 𝕜) = 0 := congrFun (LinearMap.mem_ker.1 hy) 0
  have hy0' : (y : n → 𝕜) ≠ 0 := fun h0 => hy0 (Subtype.ext h0)
  have hPy : P *ᵥ (y : n → 𝕜) = 0 := by
    exact LinearMap.mem_ker.1 y.2
  obtain ⟨w, hw, hyw⟩ := normalize hy0'
  have hsy : 0 < Real.sqrt (RCLike.re (star (y : n → 𝕜) ⬝ᵥ (y : n → 𝕜))) :=
    Real.sqrt_pos.2 (re_star_dot_self_pos hy0')
  refine ⟨u, w, hu, hw, ?_, hPu, ?_⟩
  · rw [hyw, dotProduct_smul] at hyu
    exact (smul_eq_zero.1 hyu).resolve_left hsy.ne'
  · rw [hyw, mulVec_smul] at hPy
    exact (smul_eq_zero.1 hPy).resolve_left hsy.ne'

/-- A nonzero square matrix has rank at least one. -/
theorem one_le_rank_of_ne_zero {P : Matrix n n 𝕜} (hP : P ≠ 0) : 1 ≤ P.rank := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  have hrk := rank_add_finrank_ker P
  have htop : LinearMap.ker P.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fintype_fun_eq_card]; omega)
  apply hP
  ext i j
  have hj : P *ᵥ Pi.single j 1 = 0 := by
    have hmem : (Pi.single j (1 : 𝕜) : n → 𝕜) ∈ LinearMap.ker P.mulVecLin :=
      htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem; exact hmem
  have := congrFun hj i
  simpa [mulVec, dotProduct, Pi.single_apply] using this

/-- **General size.** For `P` positive semidefinite with real trace `N` (the size), `P` lies in
the family `E` exactly when `rank P + 2 ≤ N`. -/
theorem mem_famE_iff_rank {P : Matrix n n 𝕜} (hP : P.PosSemidef)
    (htr : RCLike.re P.trace = Fintype.card n) :
    P ∈ famE 𝕜 n ↔ P.rank + 2 ≤ Fintype.card n := by
  rw [famE_eq]
  have hrk := rank_add_finrank_ker P
  constructor
  · rintro ⟨-, -, u, w, hu, hw, huw, hPu, hPw⟩
    have := two_le_finrank_ker_of_pair hu hw huw hPu hPw
    omega
  · intro h
    exact ⟨hP, htr, pair_of_two_le_finrank_ker (by omega)⟩

/-- **Example 8.7, rank form.** For a positive semidefinite `4 × 4` matrix `P` over `ℝ` or `ℂ`
with trace `4`, `P` belongs to the family `E` (normalized supports at `I/4` with two distinct
extreme zeros) exactly when `P` has rank one or two. -/
theorem famE_iff_rank {P : Matrix (Fin 4) (Fin 4) 𝕜} (hP : P.PosSemidef) (htr : P.trace = 4) :
    P ∈ famE 𝕜 (Fin 4) ↔ 1 ≤ P.rank ∧ P.rank ≤ 2 := by
  have hre : RCLike.re P.trace = Fintype.card (Fin 4) := by rw [htr]; simp
  have hne : P ≠ 0 := by
    rintro rfl; simp at htr
  rw [mem_famE_iff_rank hP hre, Fintype.card_fin]
  have := one_le_rank_of_ne_zero hne
  omega

/-- **Example 8.7, set form.** The family `E` for `4 × 4` matrices over `ℝ` or `ℂ` is the set of
positive semidefinite matrices of trace `4` and rank one or two. -/
theorem famE_eq_rank :
    famE 𝕜 (Fin 4) =
      {P : Matrix (Fin 4) (Fin 4) 𝕜 | P.PosSemidef ∧ P.trace = 4 ∧ 1 ≤ P.rank ∧ P.rank ≤ 2} := by
  ext P
  constructor
  · intro hE
    have hE' := hE
    rw [famE_eq] at hE'
    obtain ⟨hP, htr, -⟩ := hE'
    have htr4 : P.trace = 4 := by
      rw [trace_eq_re hP, htr]; norm_num [Fintype.card_fin, RCLike.ofReal_ofNat]
    exact ⟨hP, htr4, (famE_iff_rank hP htr4).1 hE⟩
  · rintro ⟨hP, htr, hr⟩
    exact (famE_iff_rank hP htr).2 hr

/-! Non-vacuity and junk checks. -/

/-- The scaled pure state `4 e₀ e₀*` lies in `E`, so it has rank one or two. -/
example : 1 ≤ (P₁ : Matrix (Fin 4) (Fin 4) ℂ).rank ∧ (P₁ : Matrix (Fin 4) (Fin 4) ℂ).rank ≤ 2 := by
  have h := (P₁_mem : (P₁ : Matrix (Fin 4) (Fin 4) ℂ) ∈ famE ℂ (Fin 4))
  rw [famE_eq_rank] at h
  exact h.2.2

/-- The identity is positive semidefinite of trace four and rank four, hence not in `E`. -/
example : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∉ famE ℝ (Fin 4) := by
  intro h
  have h4 : (1 : Matrix (Fin 4) (Fin 4) ℝ).trace = 4 := by
    rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  have := (famE_iff_rank Matrix.PosSemidef.one h4).1 h
  rw [Matrix.rank_one, Fintype.card_fin] at this
  omega

end ProjectiveFaces.OrderFourExample
