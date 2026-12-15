module

public import ProjectiveFaces.ModelFaces.Plane

/-!
# Supporting functionals with one common zero, in the models of order three

Proposition "supporting functionals with one common zero" of the paper, converse part for
`St 3 d` (`d = 1, 2, 4, 8`). Fix `c ∈ St 3 d` positive definite (pairing positively with every
trace-one idempotent; these are the relative interior points). A *normalized supporting
functional* is a real-linear functional `ℓ` on `Herm 3 d` with `ℓ ≥ 0` on `St 3 d` and
`ℓ c = 1`; its zeros are the trace-one idempotents (extreme points) where it vanishes; `E` is the
set of those with two distinct zeros. Then (i) any two distinct extreme points are common zeros of
some member of `E`, and (ii) two distinct members of `E` have exactly one common zero
(`commonZeroModel`). The members of `E` are exactly `A ↦ ⟨A, R⟩/⟨c, R⟩` for trace-one idempotents
`R` (`support_eq`).

Reference: the paper's proposition on supporting functionals with one common zero (Proposition 5.5).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.ModelFaces

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors ProjectiveFaces.Incidence

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- `ℓ` is a supporting functional of `St 3 d` normalized at `c`. -/
def IsNormSupport (c : hermSub 3 d) (ℓ : Module.Dual ℝ (hermSub 3 d)) : Prop :=
  (∀ A : hermSub 3 d, (A : Mat 3) ∈ St 3 d → 0 ≤ ℓ A) ∧ ℓ c = 1

/-- The zeros of `ℓ` among the extreme points (trace-one idempotents). -/
def zeroIdem (ℓ : Module.Dual ℝ (hermSub 3 d)) : Set (hermSub 3 d) :=
  {P | (P : Mat 3) ∈ Idem 3 d ∧ ℓ P = 0}

/-- The class `E`: normalized supporting functionals with two distinct zeros. -/
def suppE (c : hermSub 3 d) : Set (Module.Dual ℝ (hermSub 3 d)) :=
  {ℓ | IsNormSupport c ℓ ∧ ∃ P ∈ zeroIdem ℓ, ∃ Q ∈ zeroIdem ℓ, P ≠ Q}

/-- The pairing with a fixed matrix, as a functional on `Herm 3 d`. -/
def pairWith (R : Mat 3) : Module.Dual ℝ (hermSub 3 d) :=
  (hinnerBil 3).flip R ∘ₗ (hermSub 3 d).subtype

theorem pairWith_apply (R : Mat 3) (A : hermSub 3 d) : pairWith R A = hinner (A : Mat 3) R := rfl

/-- Every functional on `Herm 3 d` is a pairing with an element of `Herm 3 d`. -/
theorem exists_rep (ℓ : Module.Dual ℝ (hermSub 3 d)) :
    ∃ Y : hermSub 3 d, ∀ A : hermSub 3 d, ℓ A = hinner (A : Mat 3) Y := by
  let B : LinearMap.BilinForm ℝ (hermSub 3 d) :=
    (hinnerBil 3).compl₁₂ (hermSub 3 d).subtype (hermSub 3 d).subtype
  have hB : B.Nondegenerate :=
    ⟨fun m hm => Subtype.ext (hinner_self_eq_zero.1 (hm m)),
      fun m hm => Subtype.ext (hinner_self_eq_zero.1 (hm m))⟩
  refine ⟨(B.toDual hB).symm ℓ, fun A => ?_⟩
  have := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) ℓ A
  rw [← this, hinner_comm]; rfl

/-- **The members of `E` are the normalized pairings with trace-one idempotents.** -/
theorem support_eq (h : Allowed 3 d) {c : hermSub 3 d} (hc : (c : Mat 3) ∈ St 3 d)
    {ℓ : Module.Dual ℝ (hermSub 3 d)} (hℓ : ℓ ∈ suppE c) :
    ∃ R ∈ Idem 3 d, ∀ A : hermSub 3 d, ℓ A = hinner (A : Mat 3) R / hinner (c : Mat 3) R := by
  have pkg := allowedPackage h
  obtain ⟨⟨hnn, hc1⟩, P, ⟨hPi, hP0⟩, Q, ⟨hQi, hQ0⟩, hPQ⟩ := hℓ
  obtain ⟨Y, hY⟩ := exists_rep ℓ
  have hPQ' : (P : Mat 3) ≠ Q := fun e => hPQ (Subtype.ext e)
  obtain ⟨R, hR, -, -, hu⟩ := join h hPi hQi hPQ'
  -- `Y` is positive
  have hYst : ∀ A ∈ St 3 d, 0 ≤ hinner A Y := fun A hA => by
    have := hnn ⟨A, hA.1.1⟩ hA; rwa [hY] at this
  have hYpos : (Y : Mat 3) ∈ PosCone 3 d := by
    refine (pkg.mem_posCone_iff_dual Y.2).2 fun B hB => ?_
    rw [hinner_comm]
    by_cases h0 : htr B = 0
    · rw [pkg.eq_zero_of_htr_eq_zero hB h0, hinner_comm, ← hinnerBil_apply, map_zero]
    · have hBst : (htr B)⁻¹ • B ∈ St 3 d :=
        ⟨pkg.smul_mem _ (inv_nonneg.2 (pkg.htr_nonneg hB)) _ hB, by
          rw [htr_smul, inv_mul_cancel₀ h0]⟩
      have := hYst _ hBst
      rw [hinner_smul_left] at this
      exact nonneg_of_mul_nonneg_right (by linarith) (inv_pos.2
        (lt_of_le_of_ne (pkg.htr_nonneg hB) (Ne.symm h0)))
  -- the zero set of `Y` on `St 3 d` is a proper face containing `P, Q`
  set Z := {A | A ∈ St 3 d ∧ hinner A Y = 0} with hZ
  have hZf : IsFaceOf (St 3 d) Z := isFaceOf_zeroSet h hYst
  have hcY : hinner (c : Mat 3) Y = 1 := by rw [← hY]; exact hc1
  have hZS : Z ≠ St 3 d := fun e => by
    have : (c : Mat 3) ∈ Z := e ▸ hc
    rw [this.2] at hcY; exact zero_ne_one hcY
  have hPZ : (P : Mat 3) ∈ Z := ⟨pkg.idem_subset_st hPi, by rw [← hY]; exact hP0⟩
  have hQZ : (Q : Mat 3) ∈ Z := ⟨pkg.idem_subset_st hQi, by rw [← hY]; exact hQ0⟩
  have hhalf := half_compl_mem h hZf hZS hPZ hQZ hPi hQi hu
  have h1 : hinner (hone 3 - R) Y = 0 := by
    have := hhalf.2
    rw [hinner_smul_left] at this
    linarith
  obtain ⟨t, -, hYt⟩ := ((idempotentExtreme h hR).2.2.1 _ hYpos).1 h1
  have hcR : hinner (c : Mat 3) Y = t * hinner (c : Mat 3) R := by
    rw [hYt, hinner_smul_right]
  refine ⟨R, hR, fun A => ?_⟩
  have hne : hinner (c : Mat 3) R ≠ 0 := fun e => by
    rw [e, mul_zero] at hcR; rw [hcR] at hcY; exact zero_ne_one hcY
  rw [hY, hYt, hinner_smul_right, eq_div_iff hne]
  rw [hcY] at hcR
  rw [mul_assoc, mul_comm (hinner (A : Mat 3) R), ← mul_assoc, ← hcR, one_mul]

/-- **Common zeros of supporting functionals in the models of order three** (`d = 1, 2, 4, 8`):
for a positive definite normalization point `c`, (i) any two distinct extreme points are common
zeros of a member of `E`, and (ii) two distinct members of `E` have exactly one common zero. -/
theorem commonZeroModel (h : Allowed 3 d) (c : hermSub 3 d) (hc : (c : Mat 3) ∈ St 3 d)
    (hcpos : ∀ R ∈ Idem 3 d, 0 < hinner (c : Mat 3) R) :
    (∀ P Q : hermSub 3 d, (P : Mat 3) ∈ Idem 3 d → (Q : Mat 3) ∈ Idem 3 d → P ≠ Q →
      ∃ ℓ ∈ suppE c, P ∈ zeroIdem ℓ ∧ Q ∈ zeroIdem ℓ) ∧
    (∀ ℓ ∈ suppE c, ∀ f ∈ suppE c, ℓ ≠ f → ∃! P, P ∈ zeroIdem ℓ ∧ P ∈ zeroIdem f) := by
  have pkg := allowedPackage h
  refine ⟨fun P Q hP hQ hPQ => ?_, fun ℓ hℓ f hf hℓf => ?_⟩
  · have hPQ' : (P : Mat 3) ≠ Q := fun e => hPQ (Subtype.ext e)
    obtain ⟨R, hR, hRP, hRQ, -⟩ := join h hP hQ hPQ'
    have hcR := hcpos R hR
    set ℓ : Module.Dual ℝ (hermSub 3 d) := (hinner (c : Mat 3) R)⁻¹ • pairWith R
    have hℓ : ∀ A : hermSub 3 d, ℓ A = (hinner (c : Mat 3) R)⁻¹ * hinner (A : Mat 3) R :=
      fun A => rfl
    have hz : ∀ X : hermSub 3 d, (X : Mat 3) ∈ Idem 3 d → hinner R X = 0 → X ∈ zeroIdem ℓ :=
      fun X hX hXR => ⟨hX, by rw [hℓ, hinner_comm (X : Mat 3) R, hXR, mul_zero]⟩
    refine ⟨ℓ, ⟨⟨fun A hA => ?_, ?_⟩, P, hz P hP hRP, Q, hz Q hQ hRQ, hPQ⟩, hz P hP hRP,
      hz Q hQ hRQ⟩
    · rw [hℓ]; exact mul_nonneg (inv_nonneg.2 hcR.le) (hinner_nonneg_st h hR hA)
    · rw [hℓ, inv_mul_cancel₀ hcR.ne']
  · obtain ⟨R, hR, hℓR⟩ := support_eq h hc hℓ
    obtain ⟨R', hR', hfR⟩ := support_eq h hc hf
    have hRR : R ≠ R' := fun e => hℓf (LinearMap.ext fun A => by rw [hℓR, hfR, e])
    obtain ⟨X, hX, hXR, hXR', hu⟩ := join h hR hR' hRR
    have hz : ∀ {g : Module.Dual ℝ (hermSub 3 d)} {S : Mat 3},
        (∀ A : hermSub 3 d, g A = hinner (A : Mat 3) S / hinner (c : Mat 3) S) →
        0 < hinner (c : Mat 3) S → ∀ A : hermSub 3 d, g A = 0 ↔ hinner (A : Mat 3) S = 0 :=
      fun hg hS A => by rw [hg, div_eq_zero_iff, or_iff_left hS.ne']
    have hpos := hcpos R hR
    have hpos' := hcpos R' hR'
    refine ⟨⟨X, hX.1⟩, ⟨⟨hX, (hz hℓR hpos _).2 hXR⟩,
      ⟨hX, (hz hfR hpos' _).2 hXR'⟩⟩, fun Y ⟨hY1, hY2⟩ => ?_⟩
    have e := hu _ hY1.1 ((hz hℓR hpos _).1 hY1.2) ((hz hfR hpos' _).1 hY2.2)
    exact Subtype.ext e

end ProjectiveFaces.ModelFaces
