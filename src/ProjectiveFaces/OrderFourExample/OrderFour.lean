module

public import ProjectiveFaces.OrderFourExample.Coords

/-!
# Examples 8.7 and 8.8 for affine copies of `S₄(ℝ)` and `S₄(ℂ)`

For an affine copy `K ⊆ ℝ^N` of `S₄(D)` with full affine hull, in the density-matrix coordinates
`F`, `G`, `Ξ`: the centre `F(I/4)` is an interior point; the normalized nonnegative affine
functions are `Ξ P` with `P ⪰ 0` and `tr P = 4`; `Ξ P` vanishes at the extreme point `F(ξξ*)`
exactly when `P ξ = 0`, and on all mixtures of such points; the family `E` normalized at `F(I/4)` is
the image of the matrices of trace four with an orthonormal pair in the kernel, it is compact,
hypothesis (a) holds, and `E` is not a `C¹` manifold without boundary. The rank-one members form a
compact subfamily that already gives (a). The same holds (compactness, (a), failure of the
manifold condition) for the family normalized at any interior point.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.SupportBase Set Module Matrix
open scoped ComplexOrder ContDiff

set_option linter.unusedSectionVars false

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem contDiff_lin {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →ₗ[ℝ] Y)
    (n : WithTop ℕ∞) : ContDiff ℝ n L := by
  have := (LinearMap.toContinuousLinearMap L).contDiff (n := n)
  rwa [LinearMap.coe_toContinuousLinearMap'] at this

section

variable {𝕜 : Type*} [RCLike 𝕜] [ProjectiveFaces.Assoc.AssocScalar 𝕜] {d N : ℕ}
  {K : Set (U N)}

/-- A positive semidefinite matrix with `Re tr (P · I/4) = 0` is zero. -/
theorem psd_eq_zero {P : Matrix (Fin 4) (Fin 4) 𝕜} (hP : P.PosSemidef)
    (h : fval P (cen 𝕜 (Fin 4)) = 0) : P = 0 := by
  rw [fval_cen] at h
  have hre : RCLike.re P.trace = 0 := by simpa using h
  rw [← hP.trace_eq_zero_iff, trace_eq_re hP, hre]; simp

theorem scaled_herm (ψ : Fin 4 → 𝕜) : ((4 : ℝ) • pure ψ).IsHermitian := by
  have := (scaled_posSemidef (n := Fin 4) ψ).isHermitian
  simpa using this

namespace Coords

variable (C : Coords 𝕜 d N K)

theorem convex_K (C : Coords 𝕜 d N K) : Convex ℝ K := by
  rw [← C.image_F]; exact convex_states.affine_image C.F

/-- **The centre `F(I/4)` is an interior point of `K`.** -/
theorem cen_interior (C : Coords 𝕜 d N K) : C.F (cen 𝕜 (Fin 4)) ∈ interior K := by
  set c₀ := C.F (cen 𝕜 (Fin 4))
  have hconv := C.convex_K
  by_contra hnot
  have hne : (interior K).Nonempty := (hconv.interior_nonempty_iff_affineSpan_eq_top).2 C.hfull
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hnot
  have hcl : K ⊆ closure (interior K) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]; exact subset_closure
  have hle : ∀ x ∈ K, f x ≤ f c₀ := fun x hx =>
    closure_minimal (fun y hy => (hf y hy).le) (isClosed_le f.continuous continuous_const)
      (hcl hx)
  let e : ℝ × U N := (f c₀, fun i => -f (Pi.single i 1))
  have hfe : ∀ x : U N, affEval e x = f c₀ - f x := by
    intro x
    have : f x = ∑ i, x i * f (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ x]
      simp only [map_sum, map_smul, smul_eq_mul]
      congr 1; ext i; congr 2; ext j; simp [Pi.single_apply, eq_comm]
    simp [affEval, e, this, mul_comm]; ring
  obtain ⟨Q, hQ, hQe⟩ := C.exists_herm e
  have hpsd : Q.PosSemidef := posSemidef_of_nonneg hQ fun ρ hρ => by
    rw [← C.affEval_Ξ_F Q hρ, hQe, hfe]; linarith [hle _ (C.F_mem hρ)]
  have hQ0 : Q = 0 := psd_eq_zero hpsd (by rw [← C.affEval_Ξ_F Q cen_mem, hQe, hfe, sub_self])
  obtain ⟨x, hx⟩ := hne
  have h1 := hf x hx
  have h2 : affEval e x = 0 := by rw [← hQe, hQ0, map_zero]; simp [affEval]
  rw [hfe] at h2; linarith

/-- **The family normalized at the centre**, in matrix terms. -/
theorem family_eq (C : Coords 𝕜 d N K) :
    supportFamily K (C.F (cen 𝕜 (Fin 4))) = C.Ξ '' famE 𝕜 (Fin 4) := by
  ext e; constructor
  · rintro ⟨hnn, h1, p, hp, q, hq, hpq, hp0, hq0⟩
    refine ⟨C.Ξinv e, ⟨C.Ξinv_herm e, fun ρ hρ => ?_, ?_, ?_⟩, C.Ξ_Ξinv e⟩
    · rw [← C.affEval_Ξ_F _ hρ, C.Ξ_Ξinv]; exact hnn _ (C.F_mem hρ)
    · rw [← C.affEval_Ξ_F _ cen_mem, C.Ξ_Ξinv]; exact h1
    · rw [C.ext_eq'] at hp hq
      obtain ⟨p', hp', rfl⟩ := hp
      obtain ⟨q', hq', rfl⟩ := hq
      refine ⟨p', hp', q', hq', fun h => hpq (by rw [h]), ?_, ?_⟩
      · rw [← C.affEval_Ξ_F _ hp'.1, C.Ξ_Ξinv]; exact hp0
      · rw [← C.affEval_Ξ_F _ hq'.1, C.Ξ_Ξinv]; exact hq0
  · rintro ⟨Q, ⟨hH, hnn, h1, p, hp, q, hq, hpq, hp0, hq0⟩, rfl⟩
    refine ⟨fun x hx => ?_, by rw [C.affEval_Ξ_F _ cen_mem]; exact h1, C.F p, ?_, C.F q, ?_,
      fun h => hpq (C.F_injOn hp.1 hq.1 h), by rw [C.affEval_Ξ_F _ hp.1]; exact hp0,
      by rw [C.affEval_Ξ_F _ hq.1]; exact hq0⟩
    · rw [C.affEval_Ξ]; exact hnn _ (C.G_mem_FG hx).1
    · rw [C.ext_eq']; exact mem_image_of_mem _ hp
    · rw [C.ext_eq']; exact mem_image_of_mem _ hq

/-- **Normalized nonnegative affine functions are `Ξ P`, `P ⪰ 0`, `tr P = 4`.** -/
theorem normalized_iff' (C : Coords 𝕜 d N K) (e : ℝ × U N) :
    ((∀ x ∈ K, 0 ≤ affEval e x) ∧ affEval e (C.F (cen 𝕜 (Fin 4))) = 1) ↔
      ∃ P : Matrix (Fin 4) (Fin 4) 𝕜, P.PosSemidef ∧ RCLike.re P.trace = 4 ∧ C.Ξ P = e := by
  constructor
  · rintro ⟨hnn, h1⟩
    have h := (normalized_iff (C.Ξinv_herm e)).1 ⟨fun ρ hρ => by
      rw [← C.affEval_Ξ_F _ hρ, C.Ξ_Ξinv]; exact hnn _ (C.F_mem hρ),
      by rw [← C.affEval_Ξ_F _ cen_mem, C.Ξ_Ξinv]; exact h1⟩
    exact ⟨C.Ξinv e, h.1, h.2, C.Ξ_Ξinv e⟩
  · rintro ⟨P, hP, htr, rfl⟩
    have h := (normalized_iff hP.isHermitian).2 ⟨hP, htr⟩
    refine ⟨fun x hx => ?_, by rw [C.affEval_Ξ_F _ cen_mem]; exact h.2⟩
    rw [C.affEval_Ξ]; exact h.1 _ (C.G_mem_FG hx).1

theorem zero_iff (C : Coords 𝕜 d N K) {P : Matrix (Fin 4) (Fin 4) 𝕜} (hP : P.PosSemidef)
    {ξ : Fin 4 → 𝕜} (hξ : star ξ ⬝ᵥ ξ = 1) :
    affEval (C.Ξ P) (C.F (pure ξ)) = 0 ↔ P *ᵥ ξ = 0 := by
  rw [C.affEval_Ξ_F _ (pure_mem hξ)]; exact (rankBoundary 𝕜).2.1 P hP ξ hξ

theorem posDef_pos' (C : Coords 𝕜 d N K) {P : Matrix (Fin 4) (Fin 4) 𝕜} (hP : P.PosDef)
    {x : U N} (hx : x ∈ K) : 0 < affEval (C.Ξ P) x := by
  rw [C.affEval_Ξ]; exact posDef_pos hP (C.G_mem_FG hx).1

/-- A singular `P` vanishes on all mixtures of the pure states of its kernel. -/
theorem mixtures (C : Coords 𝕜 d N K) {P : Matrix (Fin 4) (Fin 4) 𝕜} {ρ : Matrix (Fin 4) (Fin 4) 𝕜}
    (hρ : ρ ∈ convexHull ℝ {σ | ∃ ξ : Fin 4 → 𝕜, star ξ ⬝ᵥ ξ = 1 ∧ P *ᵥ ξ = 0 ∧ σ = pure ξ}) :
    affEval (C.Ξ P) (C.F ρ) = 0 := by
  have hsub : convexHull ℝ {σ | ∃ ξ : Fin 4 → 𝕜, star ξ ⬝ᵥ ξ = 1 ∧ P *ᵥ ξ = 0 ∧ σ = pure ξ} ⊆
      states 𝕜 (Fin 4) ∩ {σ | fval P σ = 0} := by
    refine convexHull_min ?_ (convex_states.inter ?_)
    · rintro _ ⟨ξ, hξ, hP, rfl⟩; exact ⟨pure_mem hξ, fval_pure_of_mulVec hP⟩
    · exact (convex_singleton (0 : ℝ)).linear_preimage (fvalL P)
  obtain ⟨hs, hz⟩ := hsub hρ
  rw [C.affEval_Ξ_F _ hs]; exact hz

theorem family_compact (C : Coords 𝕜 d N K) :
    IsCompact (supportFamily K (C.F (cen 𝕜 (Fin 4)))) := by
  rw [C.family_eq]
  exact isCompact_famE.image (LinearMap.continuous_of_finiteDimensional C.Ξ)

/-- **Hypothesis (a)**: two extreme points are zeros of `Ξ(4ψψ*)` for a unit `ψ` orthogonal to
both. -/
theorem shared (C : Coords 𝕜 d N K) {p q : U N} (hp : p ∈ extremePoints ℝ K)
    (hq : q ∈ extremePoints ℝ K) (hpq : p ≠ q) :
    ∃ ψ : Fin 4 → 𝕜, star ψ ⬝ᵥ ψ = 1 ∧
      C.Ξ ((4 : ℝ) • pure ψ) ∈ supportFamily K (C.F (cen 𝕜 (Fin 4))) ∧
      affEval (C.Ξ ((4 : ℝ) • pure ψ)) p = 0 ∧ affEval (C.Ξ ((4 : ℝ) • pure ψ)) q = 0 := by
  rw [C.ext_eq'] at hp hq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  obtain ⟨ψ, hψ, hmem, h1, h2⟩ := common_zero (by simp) hp' hq' (fun h => hpq (by rw [h]))
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hmem h1 h2
  refine ⟨ψ, hψ, ?_, by rw [C.affEval_Ξ_F _ hp'.1]; exact h1, by rw [C.affEval_Ξ_F _ hq'.1]; exact h2⟩
  rw [C.family_eq]; exact mem_image_of_mem _ hmem

/-- **The family is not a `C¹` manifold without boundary.** -/
theorem family_not_embedded (C : Coords 𝕜 d N K) {j : WithTop ℕ∞} (hj : 1 ≤ j) (m : ℕ) :
    ¬ Embedded j (supportFamily K (C.F (cen 𝕜 (Fin 4)))) m := by
  intro h
  have h2 := embedded_image (D := univ) (D' := univ) hj isOpen_univ (R := C.Ξinv) (S := C.Ξ)
    (contDiff_lin _ j).contDiffOn (contDiff_lin _ j).contDiffOn (subset_univ _)
    (fun _ _ => mem_univ _) (fun y _ => C.Ξ_Ξinv y) h
  have himg : C.Ξinv '' supportFamily K (C.F (cen 𝕜 (Fin 4))) = famE 𝕜 (Fin 4) := by
    rw [C.family_eq, image_image]
    conv_rhs => rw [← image_id (famE 𝕜 (Fin 4))]
    exact image_congr fun Q hQ => C.Ξinv_Ξ hQ.1
  rw [himg] at h2
  exact not_embedded hj m h2

/-- The rank-one members form a compact subfamily which already gives hypothesis (a). -/
theorem rankOne (C : Coords 𝕜 d N K) :
    C.Ξ '' rankOneFam 𝕜 (Fin 4) ⊆ supportFamily K (C.F (cen 𝕜 (Fin 4))) ∧
    IsCompact (C.Ξ '' rankOneFam 𝕜 (Fin 4)) ∧
    ∀ p ∈ extremePoints ℝ K, ∀ q ∈ extremePoints ℝ K, p ≠ q →
      ∃ e ∈ C.Ξ '' rankOneFam 𝕜 (Fin 4), affEval e p = 0 ∧ affEval e q = 0 := by
  refine ⟨?_, isCompact_rankOneFam.image (LinearMap.continuous_of_finiteDimensional C.Ξ), ?_⟩
  · rw [C.family_eq]; exact image_mono (rankOneFam_subset (by simp))
  · intro p hp q hq hpq
    obtain ⟨ψ, hψ, -, h1, h2⟩ := C.shared hp hq hpq
    exact ⟨_, ⟨_, ⟨ψ, hψ, by simp⟩, rfl⟩, h1, h2⟩

/-- **At every interior point**: the family is compact, every two distinct extreme points share
a support, and the family is not a `C¹` manifold without boundary. -/
theorem any_centre (C : Coords 𝕜 d N K) {c : U N} (hc : c ∈ interior K) :
    IsCompact (supportFamily K c) ∧
    (∀ p ∈ extremePoints ℝ K, ∀ q ∈ extremePoints ℝ K, p ≠ q → SharedSupport K c p q) ∧
    ∀ j : WithTop ℕ∞, 1 ≤ j → ∀ m : ℕ, ¬ Embedded j (supportFamily K c) m := by
  have h0 := C.cen_interior
  obtain ⟨-, -, -, -, hsub, -, himg, hemb⟩ := renorm_diffeo h0 hc
  refine ⟨?_, fun p hp q hq hpq => ?_, fun j hj m h => ?_⟩
  · rw [← himg]
    exact C.family_compact.image_of_continuousOn
      ((contDiffOn_renormAt c 0).continuousOn.mono fun e he => (hsub he).2)
  · obtain ⟨ψ, -, hmem, h1, h2⟩ := C.shared hp hq hpq
    exact (sharedSupport_change h0 hc).1 ⟨_, hmem, h1, h2⟩
  · exact C.family_not_embedded hj m ((hemb j hj m).2 h)

/-- Over `ℝ` the rank-one subfamily is an embedded smooth three-dimensional submanifold. -/
theorem rankOne_embedded {K : Set (U N)} (C : Coords ℝ d N K) :
    Embedded ∞ (C.Ξ '' rankOneFam ℝ (Fin 4)) 3 :=
  embedded_image (D := univ) (D' := univ) (by simp) isOpen_univ (R := C.Ξ) (S := C.Ξinv)
    (contDiff_lin _ _).contDiffOn (contDiff_lin _ _).contDiffOn (subset_univ _)
    (fun _ _ => mem_univ _) (fun y hy => by
      obtain ⟨ψ, -, rfl⟩ := hy
      exact C.Ξinv_Ξ (by simpa using scaled_herm ψ)) rankOneFam_embedded

end Coords

end

end ProjectiveFaces.OrderFourExample
