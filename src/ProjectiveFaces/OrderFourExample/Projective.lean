module

public import ProjectiveFaces.OrderFourExample.OrderFour

/-!
# The rank-one subfamily is a copy of the real projective three-space

The real projective space `ℝP³` is the unit sphere of `ℝ⁴` modulo `ψ ~ -ψ`, with the quotient
topology. The map `ψ ↦ 4 ψ ψᵀ` is continuous on the sphere and identifies exactly `ψ` and `-ψ`; the
sphere is compact and the matrices are Hausdorff, so the induced map from `ℝP³` onto the rank-one
matrices is a homeomorphism. Composing with the coefficient map `Ξ`, injective on symmetric
matrices, gives the same for the rank-one members of the support family of an affine copy of
`S₄(ℝ)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets ProjectiveFaces.SupportBase Set Matrix

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The unit sphere of `ℝ⁴`. -/
abbrev Sphere3 := {ψ : Fin 4 → ℝ // star ψ ⬝ᵥ ψ = 1}

/-- Antipodal points of the sphere. -/
def antipodal : Setoid Sphere3 where
  r ψ φ := φ.1 = ψ.1 ∨ φ.1 = -ψ.1
  iseqv := ⟨fun _ => Or.inl rfl, fun {ψ φ} h => by
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg]), fun {ψ φ χ} h h' => by
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h'.trans h)
    · exact Or.inr (by rw [h', h])
    · exact Or.inr (by rw [h', h])
    · exact Or.inl (by rw [h', h, neg_neg])⟩

/-- **The real projective three-space**: the unit sphere of `ℝ⁴` modulo antipodes. -/
abbrev RP3 := Quotient antipodal

instance : CompactSpace Sphere3 := isCompact_iff_compactSpace.1 isCompact_unitSphere

theorem pure_eq_iff {ψ φ : Fin 4 → ℝ} (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) :
    pure ψ = pure φ ↔ φ = ψ ∨ φ = -ψ := by
  constructor
  · intro h
    have h1 : pure ψ *ᵥ φ = φ := by rw [h, pure_mulVec, hφ, one_smul]
    rw [pure_mulVec] at h1
    set t := star ψ ⬝ᵥ φ
    have ht : t * t = 1 := by
      have := hφ
      rw [← h1, star_smul, smul_dotProduct, dotProduct_smul, hψ] at this
      simpa [star_trivial] using this
    have : t = 1 ∨ t = -1 := by
      have : (t - 1) * (t + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases this with h2 | h2
    · left; rw [← h1, h2, one_smul]
    · right; rw [← h1, h2, neg_one_smul]
  · rintro (rfl | rfl)
    · rfl
    · simp [pure]

/-- A continuous map of the sphere into a Hausdorff space identifying exactly antipodes induces a
homeomorphism of `ℝP³` onto its range. -/
theorem rp3_homeo {Y : Type*} [TopologicalSpace Y] [T2Space Y] (h : Sphere3 → Y)
    (hc : Continuous h) (hfib : ∀ ψ φ : Sphere3, h ψ = h φ ↔ (φ.1 = ψ.1 ∨ φ.1 = -ψ.1)) :
    ∃ Φ : RP3 ≃ₜ range h, ∀ ψ : Sphere3, (Φ (Quotient.mk antipodal ψ) : Y) = h ψ := by
  let F : RP3 → range h :=
    Quotient.lift (fun ψ => ⟨h ψ, mem_range_self ψ⟩) fun ψ φ hr => Subtype.ext ((hfib ψ φ).2 hr)
  have hinj : Function.Injective F := by
    intro x y hxy
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound ((hfib _ _).1 (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective F := by
    rintro ⟨_, ψ, rfl⟩; exact ⟨Quotient.mk _ ψ, rfl⟩
  have hcont : Continuous F := Continuous.quotient_lift (hc.subtype_mk _) _
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩), fun ψ => rfl⟩

theorem scaled_pure_eq_iff (ψ φ : Sphere3) :
    (4 : ℝ) • pure ψ.1 = (4 : ℝ) • pure φ.1 ↔ (φ.1 = ψ.1 ∨ φ.1 = -ψ.1) := by
  rw [← pure_eq_iff ψ.2 φ.2]
  exact ⟨fun h => smul_right_injective _ (by norm_num) h, fun h => by rw [h]⟩

theorem continuous_scaled_pure : Continuous fun ψ : Sphere3 => (4 : ℝ) • pure ψ.1 := by
  refine Continuous.const_smul ?_ (4 : ℝ)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [pure, vecMulVec_apply, star_trivial]
  exact ((continuous_apply i).comp continuous_subtype_val).mul
    ((continuous_apply j).comp continuous_subtype_val)

theorem range_scaled_pure :
    range (fun ψ : Sphere3 => (4 : ℝ) • pure ψ.1) = rankOneFam ℝ (Fin 4) := by
  ext P; constructor
  · rintro ⟨ψ, rfl⟩; exact ⟨ψ.1, ψ.2, by simp⟩
  · rintro ⟨ψ, hψ, rfl⟩; exact ⟨⟨ψ, hψ⟩, by simp⟩

/-- **The rank-one matrices `4ψψᵀ` form a copy of `ℝP³`.** -/
theorem rankOneFam_rp3 :
    ∃ Φ : RP3 ≃ₜ rankOneFam ℝ (Fin 4),
      ∀ ψ : Sphere3, (Φ (Quotient.mk antipodal ψ) : Matrix (Fin 4) (Fin 4) ℝ) = (4 : ℝ) • pure ψ.1 := by
  obtain ⟨Φ, hΦ⟩ := rp3_homeo _ continuous_scaled_pure scaled_pure_eq_iff
  exact ⟨Φ.trans (Homeomorph.setCongr range_scaled_pure), fun ψ => hΦ ψ⟩

namespace Coords

variable {d N : ℕ} {K : Set (U N)}

/-- **The rank-one members of the support family of an affine copy of `S₄(ℝ)` form a copy of
`ℝP³`.** -/
theorem rankOne_rp3 (C : Coords ℝ d N K) :
    ∃ Φ : RP3 ≃ₜ C.Ξ '' rankOneFam ℝ (Fin 4),
      ∀ ψ : Sphere3, (Φ (Quotient.mk antipodal ψ) : ℝ × U N) = C.Ξ ((4 : ℝ) • pure ψ.1) := by
  have hc : Continuous fun ψ : Sphere3 => C.Ξ ((4 : ℝ) • pure ψ.1) :=
    (LinearMap.continuous_of_finiteDimensional C.Ξ).comp continuous_scaled_pure
  have hfib : ∀ ψ φ : Sphere3, C.Ξ ((4 : ℝ) • pure ψ.1) = C.Ξ ((4 : ℝ) • pure φ.1) ↔
      (φ.1 = ψ.1 ∨ φ.1 = -ψ.1) := by
    intro ψ φ
    rw [← scaled_pure_eq_iff]
    constructor
    · intro h
      have := congrArg C.Ξinv h
      rwa [C.Ξinv_Ξ (by simpa using scaled_herm ψ.1), C.Ξinv_Ξ (by simpa using scaled_herm φ.1)]
        at this
    · intro h; rw [h]
  obtain ⟨Φ, hΦ⟩ := rp3_homeo _ hc hfib
  have hr : range (fun ψ : Sphere3 => C.Ξ ((4 : ℝ) • pure ψ.1)) = C.Ξ '' rankOneFam ℝ (Fin 4) := by
    rw [← range_scaled_pure, ← range_comp]; rfl
  exact ⟨Φ.trans (Homeomorph.setCongr hr), fun ψ => hΦ ψ⟩

end Coords

end ProjectiveFaces.OrderFourExample
