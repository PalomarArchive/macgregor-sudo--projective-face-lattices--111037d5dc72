module

public import ProjectiveFaces.OrderFourExample.Compact
public import ProjectiveFaces.Canonical.Local
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Normed

/-!
# A boundary point of the family

A set that contains a segment `p + [0, 1] D` and on which a linear functional `φ` is
nonnegative, with `φ(p) = 0 < φ(D)`, is not a `C¹` graph without boundary at `p`: along a
graph chart the direction `D` would be tangent, so `-D` would be tangent as well, and `φ` would
take negative values on the set. For the family of the state space of order four, `p = 4 e₀ e₀*`,
`D = 4 e₁ e₁* - 4 e₀ e₀*` and `φ(X) = Re X₁₁` give this.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets Set Filter Topology

/-- **A half-segment with a one-sided functional blocks a `C¹` graph chart.** -/
theorem not_graphAt_of_halfSegment {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Set X} {p D : X} (φ : X →L[ℝ] ℝ) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • D ∈ M)
    (hφ : ∀ x ∈ M, 0 ≤ φ x) (hp : φ p = 0) (hD : 0 < φ D) {j : WithTop ℕ∞} (hj : 1 ≤ j)
    {m b : ℕ} (f : U m → U b) : ¬ GraphAt j M p m b f := by
  rintro ⟨A, Ω, W, hΩ, h0, hf, hf0, hDf, hW, hpW, hMW⟩
  have hj0 : j ≠ 0 := by intro h; rw [h] at hj; exact absurd hj (by simp)
  have hfd : HasFDerivAt f (0 : U m →L[ℝ] U b) 0 := by
    rw [← hDf]
    exact ((hf.contDiffAt (hΩ.mem_nhds h0)).differentiableAt hj0).hasFDerivAt
  set a : U m := (A D).1
  set L : U m × U b →L[ℝ] ℝ := φ.comp (A.symm : U m × U b →L[ℝ] X)
  let k : ℝ → ℝ := fun t => L (t • a, f (t • a))
  have hk0 : k 0 = 0 := by
    show L ((0 : ℝ) • a, f ((0 : ℝ) • a)) = 0
    simp only [zero_smul, hf0]; exact map_zero L
  have hg : HasDerivAt (fun t : ℝ => (t • a, f (t • a))) (a, 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • a) a 0 := by
      have := HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) a
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => f (t • a)) ((0 : U m →L[ℝ] U b) a) 0 :=
      hfd.comp_hasDerivAt_of_eq 0 h1 (zero_smul ℝ a).symm
    have := h1.prodMk h2
    simpa using this
  have hk : HasDerivAt k (L (a, 0)) 0 := L.hasFDerivAt.comp_hasDerivAt 0 hg
  -- from the right, `k t = t φ(D)`
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (k (0 + t) - k 0) = φ D := by
    have hc : Tendsto (fun t : ℝ => p + t • D) (𝓝[>] 0) (𝓝 p) := by
      have : Continuous fun t : ℝ => p + t • D := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hc (hW.mem_nhds hpW), Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)]
      with t htW ht
    have hM : p + t • D ∈ M ∩ W := ⟨hseg t ⟨ht.1.le, ht.2.le⟩, htW⟩
    rw [hMW] at hM
    obtain ⟨s, hs, hsx⟩ := hM
    have hA : (s, f s) = t • A D := by
      have := congrArg A (add_left_cancel hsx)
      simpa using this
    have hs' : s = t • a := by simpa using congrArg Prod.fst hA
    have hks : k t = t * φ D := by
      have : k t = φ (A.symm (s, f s)) := by simp only [k, L, hs']; rfl
      rw [this, add_left_cancel hsx, map_smul, smul_eq_mul]
    rw [zero_add, hk0, sub_zero, hks, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
  have hα : L (a, 0) = φ D :=
    tendsto_nhds_unique hk.tendsto_slope_zero_right
      (tendsto_const_nhds.congr' (hright.mono fun _ h => h.symm))
  -- from the left, `k t ≥ 0`
  have hleft : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ • (k (0 + t) - k 0) ≤ 0 := by
    have hc : Tendsto (fun t : ℝ => t • a) (𝓝[<] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t • a := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hc (hΩ.mem_nhds h0), self_mem_nhdsWithin] with t htΩ ht
    have hmem : p + A.symm (t • a, f (t • a)) ∈ M :=
      (hMW.symm ▸ (mem_image_of_mem (fun s => p + A.symm (s, f s)) htΩ) : _ ∈ M ∩ W).1
    have hnn : 0 ≤ k t := by
      have := hφ _ hmem
      rwa [map_add, hp, zero_add] at this
    rw [zero_add, hk0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 (le_of_lt ht)) hnn
  have hle : L (a, 0) ≤ 0 := le_of_tendsto hk.tendsto_slope_zero_left hleft
  linarith

end ProjectiveFaces.OrderFourExample
