module

public import ProjectiveFaces.SecondCentre.Main
public import ProjectiveFaces.Quadric.Examples

/-!
# The hypotheses of `secondCentre` and `localRayEquiv` are satisfiable

For `D = ℝ`, the exact model `f(s) = J(s)` on `ℝ² → Herm₂(ℝ)` with `P` the whole graph satisfies
every hypothesis: the polarization `β` of `det` is nondegenerate and vanishes on all projections
(`Quadric.Examples.model_hypotheses`), `det J(s) = 0` and `J(s)♯ s = 0`, and every nonempty
relatively open part of the graph spans `V = ℝ × ℝ² × Herm₂(ℝ)` (a quadratic polynomial
vanishing near a point has zero coefficients).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.SecondCentre.Examples

open CompositionAlgebra ProjectiveFaces.SpinBasic ProjectiveFaces.Quadric
open ProjectiveFaces.Quadric.Examples ProjectiveFacesTargets ProjectiveFaces.Scalar
open ProjectiveFaces.Minors Filter Set
open scoped _root_.Topology

/-- The model graph. -/
def Pm : Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ × ℝ)) := Set.range (fun s : ℝ × ℝ => ((1 : ℝ), s, fJ s))

/-- `β` is nondegenerate on `Herm₂(ℝ)`. -/
theorem betaB_nondeg (x : ℝ × ℝ × ℝ) (hx : ∀ y, betaB x y = 0) : x = 0 := by
  have h1 := hx (0, 1, 0)
  have h2 := hx (1, 0, 0)
  have h3 := hx (0, 0, x.2.2)
  simp only [betaB_apply, beta] at h1 h2 h3
  have e3 : nf x.2.2 = 0 := by simp [nf, ip] at h3 ⊢; linarith
  rw [nf_eq_zero_iff] at e3
  simp [ip] at h1 h2
  ext <;> simp_all

/-- Every nonempty relatively open part of the model graph spans `V`. -/
theorem span_model (O : Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ × ℝ))) (hO : IsOpen O) (hne : (O ∩ Pm).Nonempty) :
    Submodule.span ℝ (O ∩ Pm) = ⊤ := by
  by_contra htop
  obtain ⟨ψ, hψ0, hψ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 htop)
  obtain ⟨_, hv0O, s0, rfl⟩ := hne
  have hgc : Continuous (fun s : ℝ × ℝ => ((1 : ℝ), s, fJ s)) :=
    continuous_const.prodMk (continuous_id.prodMk
      (jB.continuous₂.comp (continuous_id.prodMk continuous_id)))
  have hF : ∀ s, ((1 : ℝ), s, fJ s) ∈ O → ψ ((1 : ℝ), s, J s) = 0 := by
    intro s hs
    have := hψ (Submodule.subset_span ⟨hs, s, rfl⟩)
    rwa [LinearMap.mem_ker, fJ_eq] at this
  -- the expansion along a line
  have hexp : ∀ (u : ℝ × ℝ) (t : ℝ), ψ ((1 : ℝ), s0 + t • u, J (s0 + t • u)) =
      ψ ((1 : ℝ), s0, J s0) + t * ψ (0, u, (2 : ℝ) • Jpair s0 u) + t ^ 2 * ψ (0, 0, J u) := by
    intro u t
    have hJ : J (s0 + t • u) = J s0 + t • ((2 : ℝ) • Jpair s0 u) + t ^ 2 • J u := by
      rw [J_add, Jpair_smul_right, J_smul, smul_smul, smul_smul, mul_comm]
    have : ((1 : ℝ), s0 + t • u, J (s0 + t • u)) = ((1 : ℝ), s0, J s0) +
        t • ((0 : ℝ), u, (2 : ℝ) • Jpair s0 u) + t ^ 2 • ((0 : ℝ), (0 : ℝ × ℝ), J u) := by
      rw [hJ]; ext <;> simp
    rw [this, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  -- for each direction a small symmetric pair of points lies in `O`
  have hpair : ∀ u : ℝ × ℝ, ∃ t : ℝ, t ≠ 0 ∧ ((1 : ℝ), s0 + t • u, fJ (s0 + t • u)) ∈ O ∧
      ((1 : ℝ), s0 + (-t) • u, fJ (s0 + (-t) • u)) ∈ O := by
    intro u
    have hc : Continuous (fun t : ℝ => ((1 : ℝ), s0 + t • u, fJ (s0 + t • u))) :=
      hgc.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hc' : Continuous (fun t : ℝ => ((1 : ℝ), s0 + (-t) • u, fJ (s0 + (-t) • u))) :=
      hgc.comp (continuous_const.add (continuous_neg.smul continuous_const))
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ((1 : ℝ), s0 + t • u, fJ (s0 + t • u)) ∈ O :=
      hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (by simpa using hv0O))
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ((1 : ℝ), s0 + (-t) • u, fJ (s0 + (-t) • u)) ∈ O :=
      hc'.continuousAt.preimage_mem_nhds (hO.mem_nhds (by simpa using hv0O))
    obtain ⟨t, ht, h1t, h2t⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).and
      ((h1.and h2).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t, ht, h1t, h2t⟩
  have hF0 : ψ ((1 : ℝ), s0, J s0) = 0 := hF s0 hv0O
  have hquad : ∀ u : ℝ × ℝ, ψ (0, 0, J u) = 0 ∧ ψ (0, u, (2 : ℝ) • Jpair s0 u) = 0 := by
    intro u
    obtain ⟨t, ht, h1, h2⟩ := hpair u
    have e1 := hF _ h1
    have e2 := hF _ h2
    rw [hexp, hF0] at e1 e2
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    constructor
    · have : t ^ 2 * ψ (0, 0, J u) = 0 := by linear_combination (e1 + e2) / 2
      exact (mul_eq_zero.1 this).resolve_left ht2
    · have : t * ψ (0, u, (2 : ℝ) • Jpair s0 u) = 0 := by linear_combination (e1 - e2) / 2
      exact (mul_eq_zero.1 this).resolve_left ht
  -- `ψ` vanishes on the vertical part
  have hN : ∀ n : ℝ × ℝ × ℝ, ψ (0, 0, n) = 0 := by
    let ψN : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ := ψ.comp ((LinearMap.inr ℝ ℝ _).comp (LinearMap.inr ℝ (ℝ × ℝ) _))
    have hle : Submodule.span ℝ (Set.range (J (C := ℝ))) ≤ LinearMap.ker ψN := by
      rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      exact (hquad u).1
    rw [span_range_J, top_le_iff, LinearMap.ker_eq_top] at hle
    intro n
    exact LinearMap.congr_fun hle n
  have hS : ∀ u : ℝ × ℝ, ψ (0, u, 0) = 0 := by
    intro u
    have h := (hquad u).2
    have : ((0 : ℝ), u, (2 : ℝ) • Jpair s0 u) = (0, u, 0) + (0, 0, (2 : ℝ) • Jpair s0 u) := by
      ext <;> simp
    rw [this, map_add, hN, add_zero] at h
    exact h
  have h1 : ψ (1, 0, 0) = 0 := by
    have : ((1 : ℝ), s0, J s0) = (1, 0, 0) + (0, s0, 0) + (0, 0, J s0) := by ext <;> simp
    rw [this, map_add, map_add, hS, hN, add_zero, add_zero] at hF0
    exact hF0
  apply hψ0
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, s, H⟩ := v
  have : ((w, s, H) : ℝ × (ℝ × ℝ) × (ℝ × ℝ × ℝ)) = w • (1, 0, 0) + (0, s, 0) + (0, 0, H) := by
    ext <;> simp
  rw [this, map_add, map_add, map_smul, h1, hS, hN]
  simp

/-- The model satisfies the hypotheses with nondegenerate forms. -/
theorem model_nondeg : ∀ a ∈ (Set.univ : Set (ℝ × ℝ)), ∃ Q : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
    (∀ x y, Q x y = Q y x) ∧ (∀ x, (∀ y, Q x y = 0) → x = 0) ∧
      ∀ v ∈ Pm, Q (piQ fJ a v) (piQ fJ a v) = 0 := by
  intro a _
  refine ⟨betaB, fun x y => by simp [betaB_apply, beta_symm], betaB_nondeg, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hπ : piQ fJ a ((1 : ℝ), s, fJ s) = J (s - a) := by
    rw [piQ_apply, fderiv_fJ]
    simp only [one_smul, add_apply, ContinuousLinearMap.flip_apply,
      jB_apply, fJ_eq]
    have := J_add a (s - a)
    rw [add_sub_cancel] at this
    rw [this, Jpair_symm (s - a) a]
    module
  rw [hπ, betaB_apply, beta_self, det_J]

theorem allowed31 : Allowed 3 1 := Or.inl ⟨by norm_num, Or.inl rfl⟩

/-- Non-vacuity of `secondCentre` (after the shear the model needs none: `τ = 0`). -/
example : ∃ w' : (ℝ × (ℝ × ℝ) × (ℝ × ℝ × ℝ)) →ₗ[ℝ] ℝ, w' ((1 : ℝ), (0 : ℝ × ℝ), (0 : ℝ × ℝ × ℝ)) = 1 ∧
    ∀ v ∈ Pm, v.2.2.2.1 * w' v = nf v.2.1.2 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := model_hypotheses
  exact secondCentre (C := ℝ) (LinearEquiv.refl ℝ (ℝ × ℝ)) (LinearEquiv.refl ℝ (Herm2 ℝ))
    isOpen_univ (Set.mem_univ 0) h1 h2 h3 h4 (P := Pm) (fun s _ => ⟨s, rfl⟩)
    (by
      rintro _ ⟨s, rfl⟩
      simp only [LinearEquiv.refl_apply, fJ_eq]
      exact ⟨det_J s, act_sharp_J_self s⟩)
    model_nondeg

/-- Non-vacuity of `localRayEquiv`. -/
example : ∃ Φ : (ℝ × (ℝ × ℝ) × (ℝ × ℝ × ℝ)) ≃ₗ[ℝ] ProjectiveFaces.Herm.hermSub 3 1,
    (∀ v ∈ Pm, (Φ v : Mat 3) ∈ rankOne 3 1) ∧
    (Φ ((1 : ℝ), (0 : ℝ × ℝ), (0 : ℝ × ℝ × ℝ)) : Mat 3) = !![0, 0, 0; 0, 0, 0; 0, 0, cone] := by
  obtain ⟨h1, h2, h3, h4, -⟩ := model_hypotheses
  exact localRayEquiv (C := ℝ) allowed31 embReal (LinearEquiv.refl ℝ (ℝ × ℝ))
    (LinearEquiv.refl ℝ (Herm2 ℝ)) isOpen_univ (Set.mem_univ 0) h1 h2 h3 h4 (P := Pm)
    (fun s _ => ⟨s, rfl⟩) span_model model_nondeg

end ProjectiveFaces.SecondCentre.Examples
