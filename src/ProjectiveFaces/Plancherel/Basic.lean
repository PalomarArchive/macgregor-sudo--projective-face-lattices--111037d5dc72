module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Plancherel's theorem for integrable square-integrable functions

Mathlib defines the Fourier transform on `L²` as the continuous extension of the Fourier transform
on Schwartz functions. This file identifies it with the classical Fourier integral on
`L¹ ∩ L²`, by comparing both as tempered distributions, and deduces Plancherel's identity
`‖𝓕 f‖₂ = ‖f‖₂` for every integrable, square-integrable `f`.

Reference: M. Plancherel, *Contribution à l'étude de la représentation d'une fonction arbitraire
par des intégrales définies*, Rend. Circ. Mat. Palermo 30 (1910); see also E. M. Stein and
G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter I, Theorem 2.1.
-/

@[expose] public section

open MeasureTheory FourierTransform SchwartzMap
open scoped ENNReal ContDiff

noncomputable section

namespace ProjectiveFaces.Plancherel

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- On `L¹ ∩ L²` the `L²` Fourier transform agrees almost everywhere with the Fourier integral. -/
theorem fourierL2_ae_eq {f : V → F} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f) : Lp F 2 (volume : Measure V)) : V → F) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1).locallyIntegrable
  · intro g hg hgc
    have hG1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
    have hG2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
    set G := hG1.toSchwartzMap hG2
    have key := congrArg (fun T => T G) (Lp.fourier_toTemperedDistribution_eq (hf2.toLp f))
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at key
    have hflip : (innerₗ V).flip = innerₗ V := by
      ext x y; simp
    have hdual : ∫ x, (𝓕 (G : V → ℂ)) x • f x = ∫ ξ, G ξ • 𝓕 f ξ := by
      have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure V))
        (ν := (volume : Measure V)) (e := Real.fourierChar) (L := innerₗ V) (f := (G : V → ℂ))
        (g := f) Real.continuous_fourierChar (innerSL ℝ).continuous₂ G.integrable hf1
      rw [hflip] at this
      exact this
    have hu : ∫ x, (𝓕 G) x • ((hf2.toLp f : Lp F 2 (volume : Measure V)) : V → F) x =
        ∫ x, (𝓕 (G : V → ℂ)) x • f x := by
      rw [SchwartzMap.fourier_coe]
      apply integral_congr_ae
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hx]
    have hreal : ∀ (y : V → F), (fun x => g x • y x) = fun x => G x • y x := by
      intro y; funext x
      simp [G, HasCompactSupport.toSchwartzMap_toFun, Complex.coe_smul]
    rw [hreal, hreal, ← key, hu, hdual]

/-- The Fourier integral of an integrable, square-integrable function is square-integrable. -/
theorem memLp_fourier {f : V → F} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 :=
  (Lp.memLp (𝓕 (hf2.toLp f) : Lp F 2 (volume : Measure V))).ae_eq (fourierL2_ae_eq hf1 hf2)

/-- **Plancherel's theorem** on `L¹ ∩ L²`: the Fourier integral preserves the `L²` norm. -/
theorem eLpNorm_fourier_eq {f : V → F} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  set u : Lp F 2 (volume : Measure V) := hf2.toLp f
  have h1 : eLpNorm (𝓕 f) 2 volume = eLpNorm ((𝓕 u : Lp F 2 (volume : Measure V)) : V → F) 2 volume :=
    eLpNorm_congr_ae (fourierL2_ae_eq hf1 hf2).symm
  have h2 : eLpNorm f 2 volume = eLpNorm (u : V → F) 2 volume :=
    eLpNorm_congr_ae hf2.coeFn_toLp.symm
  rw [h1, h2]
  have h3 : ‖(𝓕 u : Lp F 2 (volume : Measure V))‖ = ‖u‖ := Lp.norm_fourier_eq u
  rw [Lp.norm_def, Lp.norm_def] at h3
  exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).1 h3

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- For a square-integrable function, the integral of the squared norm is the square of the
`L²` norm. -/
theorem integral_norm_sq_eq {g : V → F} (hg : MemLp g 2) :
    ∫ x, ‖g x‖ ^ 2 = (eLpNorm g 2 volume).toReal ^ 2 := by
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have h0 : 0 ≤ ∫ x, ‖g x‖ ^ (2 : ℝ) := integral_nonneg fun x => by positivity
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- **Plancherel's theorem** on `L¹ ∩ L²`, integral form. -/
theorem integral_norm_sq_fourier {f : V → F} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_norm_sq_eq (memLp_fourier hf1 hf2), integral_norm_sq_eq hf2,
    eLpNorm_fourier_eq hf1 hf2]

end ProjectiveFaces.Plancherel
