module

public import ProjectiveFaces.OrderFourExample.Four
public import ProjectiveFaces.Atlas.GraphParam
public import Mathlib.Data.Matrix.Basis

/-!
# The rank-one members: a smooth compact real projective space

The rank-one members `N ψ ψ*` of the family form a compact set (the image of the unit sphere),
and every pair of distinct extreme points is a pair of zeros of one of them. Over `ℝ` in order
four they form an embedded smooth `3`-manifold, the real projective space `ℝP³` in its
Veronese-type embedding `[ψ] ↦ 4 ψ ψᵀ`: in the affine chart `ψ_k = 1` the map
`s ↦ 4 v vᵀ / |v|²` (with `v_k = 1` and the other entries `s`) has the smooth left inverse
`P ↦ (P_{ik} / P_{kk})_{i ≠ k}`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets Matrix Set
open scoped ComplexOrder ContDiff

/-! ### Compactness and pairs, over `ℝ` or `ℂ` -/

section General

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

theorem isCompact_unitSphere : IsCompact {ψ : n → 𝕜 | star ψ ⬝ᵥ ψ = 1} := by
  have hV : IsCompact (univ.pi fun _ : n => Metric.closedBall (0 : 𝕜) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hV.of_isClosed_subset (isClosed_eq (continuous_star.dotProduct continuous_id)
    continuous_const) fun ψ hψ l _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]; exact unit_entry hψ l

theorem rankOneFam_eq_image :
    rankOneFam 𝕜 n = (fun ψ : n → 𝕜 => (Fintype.card n : ℝ) • pure ψ) ''
      {ψ | star ψ ⬝ᵥ ψ = 1} := by
  ext P; constructor
  · rintro ⟨ψ, hψ, rfl⟩; exact ⟨ψ, hψ, rfl⟩
  · rintro ⟨ψ, hψ, rfl⟩; exact ⟨ψ, hψ, rfl⟩

/-- **The rank-one members form a compact set.** -/
theorem isCompact_rankOneFam : IsCompact (rankOneFam 𝕜 n) := by
  rw [rankOneFam_eq_image]
  refine isCompact_unitSphere.image ?_
  have : Continuous fun ψ : n → 𝕜 => pure ψ :=
    continuous_id.matrix_vecMulVec (continuous_star : Continuous fun ψ : n → 𝕜 => star ψ)
  exact this.const_smul (Fintype.card n : ℝ)

end General

/-! ### The smooth structure over `ℝ` in order four -/

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The entry functional. -/
def entry (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X => X a b
      map_add' := fun X Y => rfl
      map_smul' := fun r X => rfl } 1
    fun X => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul]
      exact Matrix.norm_apply_le_norm X

theorem entry_apply (a b : Fin 4) (X : Matrix (Fin 4) (Fin 4) ℝ) : entry a b X = X a b := rfl

/-- The affine chart vector `v` with `v k = 1`. -/
def chartVec (k : Fin 4) (s : U 3) : Fin 4 → ℝ :=
  Pi.single k 1 + ∑ i, s i • Pi.single (k.succAbove i) 1

theorem chartVec_self (k : Fin 4) (s : U 3) : chartVec k s k = 1 := by
  simp [chartVec, Pi.single_apply, Fin.succAbove_ne]

theorem chartVec_succAbove (k : Fin 4) (s : U 3) (j : Fin 3) :
    chartVec k s (k.succAbove j) = s j := by
  simp [chartVec, Pi.single_apply, Fin.succAbove_ne, Fin.succAbove_right_inj]

theorem chartVec_dot_pos (k : Fin 4) (s : U 3) : 0 < chartVec k s ⬝ᵥ chartVec k s := by
  have h := Finset.single_le_sum (f := fun l => chartVec k s l * chartVec k s l)
    (fun l _ => mul_self_nonneg _) (Finset.mem_univ k)
  simp only [chartVec_self, mul_one] at h
  exact lt_of_lt_of_le one_pos h

/-- The chart map `s ↦ 4 v vᵀ / |v|²`. -/
def chartMap (k : Fin 4) (s : U 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  (4 / (chartVec k s ⬝ᵥ chartVec k s)) • pure (chartVec k s)

theorem chartMap_apply (k : Fin 4) (s : U 3) (a b : Fin 4) :
    chartMap k s a b = 4 / (chartVec k s ⬝ᵥ chartVec k s) * (chartVec k s a * chartVec k s b) := by
  simp [chartMap, pure, vecMulVec_apply]

/-- The left inverse `P ↦ (P_{ik} / P_{kk})_{i ≠ k}`. -/
def chartInv (k : Fin 4) (P : Matrix (Fin 4) (Fin 4) ℝ) : U 3 := fun j => P (k.succAbove j) k / P k k

theorem contDiff_chartVec_apply (k : Fin 4) (l : Fin 4) :
    ContDiff ℝ ∞ fun s : U 3 => chartVec k s l := by
  simp only [chartVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem contDiff_chartMap (k : Fin 4) : ContDiff ℝ ∞ (chartMap k) := by
  have hden : ContDiff ℝ ∞ fun s : U 3 => chartVec k s ⬝ᵥ chartVec k s := by
    simp only [dotProduct]
    exact ContDiff.sum fun l _ => (contDiff_chartVec_apply k l).mul (contDiff_chartVec_apply k l)
  have hent : ∀ a b, ContDiff ℝ ∞ fun s => chartMap k s a b := fun a b => by
    simp only [chartMap_apply]
    exact (contDiff_const.div hden fun s => (chartVec_dot_pos k s).ne').mul
      ((contDiff_chartVec_apply k a).mul (contDiff_chartVec_apply k b))
  have hsum : chartMap k = fun s => ∑ a, ∑ b, chartMap k s a b • single a b (1 : ℝ) := by
    funext s
    conv_lhs => rw [matrix_eq_sum_single (chartMap k s)]
    simp only [smul_single, smul_eq_mul, mul_one]
  rw [hsum]
  exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => (hent a b).smul contDiff_const

/-- The chart domain `P_{kk} ≠ 0`. -/
def chartDom (k : Fin 4) : Set (Matrix (Fin 4) (Fin 4) ℝ) := {P | P k k ≠ 0}

theorem isOpen_chartDom (k : Fin 4) : IsOpen (chartDom k) :=
  isOpen_ne_fun (entry k k).continuous continuous_const

theorem contDiffOn_chartInv (k : Fin 4) : ContDiffOn ℝ ∞ (chartInv k) (chartDom k) := by
  refine contDiffOn_pi.2 fun j => ?_
  exact ((entry (k.succAbove j) k).contDiff.contDiffOn).div (entry k k).contDiff.contDiffOn
    fun P hP => hP

theorem chartMap_kk (k : Fin 4) (s : U 3) : chartMap k s k k ≠ 0 := by
  rw [chartMap_apply, chartVec_self, mul_one, mul_one]
  exact div_ne_zero four_ne_zero (chartVec_dot_pos k s).ne'

theorem chartInv_chartMap (k : Fin 4) (s : U 3) : chartInv k (chartMap k s) = s := by
  funext j
  simp only [chartInv, chartMap_apply, chartVec_self, chartVec_succAbove, mul_one]
  have := (chartVec_dot_pos k s).ne'
  field_simp

theorem chartMap_mem (k : Fin 4) (s : U 3) : chartMap k s ∈ rankOneFam ℝ (Fin 4) := by
  have hv : chartVec k s ≠ 0 := fun h => by
    have := chartVec_self k s; rw [h] at this; simp at this
  obtain ⟨w, hw, hvw⟩ := normalize hv
  refine ⟨w, hw, ?_⟩
  have ht : 0 < RCLike.re (star (chartVec k s) ⬝ᵥ chartVec k s) := re_star_dot_self_pos hv
  have hdot : chartVec k s ⬝ᵥ chartVec k s = RCLike.re (star (chartVec k s) ⬝ᵥ chartVec k s) := by
    simp
  rw [chartMap, hvw, pure_real_smul, smul_smul, ← hvw, hdot, Real.mul_self_sqrt ht.le,
    div_mul_cancel₀ _ ht.ne']
  simp

/-- The rank-one members in a chart domain are exactly the chart image. -/
theorem chart_image (k : Fin 4) :
    rankOneFam ℝ (Fin 4) ∩ chartDom k = chartMap k '' univ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨ψ, hψ, rfl⟩, hk⟩
    have hψk : ψ k ≠ 0 := by
      intro h0; apply hk; simp [pure, vecMulVec_apply, h0]
    refine ⟨fun j => ψ (k.succAbove j) / ψ k, trivial, ?_⟩
    have hv : chartVec k (fun j => ψ (k.succAbove j) / ψ k) = (ψ k)⁻¹ • ψ := by
      funext l
      rcases eq_or_ne l k with rfl | hl
      · rw [chartVec_self]; simp [hψk]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hl
        rw [chartVec_succAbove]; simp [div_eq_inv_mul]
    have hψ' : ψ ⬝ᵥ ψ = 1 := by simpa using hψ
    rw [chartMap, hv, pure_real_smul, smul_smul, dotProduct_smul, smul_dotProduct, hψ']
    simp only [smul_eq_mul, mul_one, Fintype.card_fin]
    congr 1
    field_simp
    norm_num
  · rintro _ ⟨s, -, rfl⟩
    exact ⟨chartMap_mem k s, chartMap_kk k s⟩

/-- **Over `ℝ` the rank-one members form an embedded smooth `3`-manifold** (a copy of `ℝP³`). -/
theorem rankOneFam_embedded : Embedded ∞ (rankOneFam ℝ (Fin 4)) 3 := by
  rintro _ ⟨ψ, hψ, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, ψ k ≠ 0 := by
    by_contra h; push Not at h
    have : ψ = 0 := funext h
    simp [this] at hψ
  have hmem : (Fintype.card (Fin 4) : ℝ) • pure ψ ∈ rankOneFam ℝ (Fin 4) ∩ chartDom k := by
    refine ⟨⟨ψ, hψ, rfl⟩, ?_⟩
    simp [chartDom, pure, vecMulVec_apply, hk]
  rw [chart_image k] at hmem
  obtain ⟨s, -, hs⟩ := hmem
  rw [← hs]
  exact Atlas.graphOfParam (by simp) (by simp) isOpen_univ (isOpen_chartDom k)
    (contDiff_chartMap k).contDiffOn (contDiffOn_chartInv k)
    (fun s _ => chartMap_kk k s) (fun s _ => chartInv_chartMap k s) (chart_image k) trivial

end ProjectiveFaces.OrderFourExample
