module

public import ProjectiveFaces.Glue.Coords

/-!
# Extreme rays of the positive cone

Two facts used in the proof of Theorem 5.2. The positive cone of an allowed model is closed under
sums and nonnegative multiples and contains the trace-one idempotents (Lemma 2.7(i), from
`ProjectiveFaces.Spectral.coneByIdempotents`). A linear equivalence carrying the cone over a convex
set `K` onto the positive cone sends the lift of every extreme point of `K` to a real multiple of a
trace-one idempotent (`rankOne_of_extreme`): the lift spans an extreme ray of the cone over `K`, and
every summand of a spectral decomposition is dominated by the whole.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Glue

open Set Module
open ProjectiveFacesTargets (Mat Herm PosCone Idem htr Allowed)
open ProjectiveFaces.Homogeneous ProjectiveFaces.Herm ProjectiveFaces.Minors
open ProjectiveFaces.Projection (spanLift)

section PosCone

variable {n d : ℕ}

theorem posCone_smul (h : Allowed n d) {A : Mat n} (hA : A ∈ PosCone n d) {c : ℝ}
    (hc : 0 ≤ c) : c • A ∈ PosCone n d := by
  have hpc := (ProjectiveFaces.Spectral.coneByIdempotents h).2.1
  rw [hpc] at hA ⊢
  obtain ⟨m, w, Q, hw, hQ, rfl⟩ := hA
  exact ⟨m, fun k => c * w k, Q, fun k => mul_nonneg hc (hw k), hQ, by
    simp [Finset.smul_sum, mul_smul]⟩

theorem posCone_add (h : Allowed n d) {A B : Mat n} (hA : A ∈ PosCone n d)
    (hB : B ∈ PosCone n d) : A + B ∈ PosCone n d := by
  have hcv := (ProjectiveFaces.Spectral.coneByIdempotents h).2.2.1.2
  have := hcv hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h2 := posCone_smul h this (by norm_num : (0 : ℝ) ≤ 2)
  rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
    one_smul] at h2

theorem posCone_zero (h : Allowed n d) : (0 : Mat n) ∈ PosCone n d := by
  rw [(ProjectiveFaces.Spectral.coneByIdempotents h).2.1]
  exact ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by simp⟩

theorem posCone_sum (h : Allowed n d) {ι : Type*} (s : Finset ι) (A : ι → Mat n)
    (hA : ∀ i ∈ s, A i ∈ PosCone n d) : ∑ i ∈ s, A i ∈ PosCone n d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using posCone_zero h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact posCone_add h (hA i (Finset.mem_insert_self _ _))
      (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

theorem idem_mem_posCone (h : Allowed n d) {A : Mat n} (hA : A ∈ Idem n d) : A ∈ PosCone n d := by
  rw [(ProjectiveFaces.Spectral.coneByIdempotents h).2.1]
  exact ⟨1, fun _ => 1, fun _ => A, fun _ => zero_le_one, fun _ => hA, by simp⟩

end PosCone

section Ray

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}

/-- The lift of an extreme point spans an extreme ray of the cone over `K`. -/
theorem ray_of_extreme (hcv : Convex ℝ K) {x : V} (hx : x ∈ K.extremePoints ℝ) {w₁ w₂ : ℝ × V}
    (h₁ : w₁ ∈ liftCone K) (h₂ : w₂ ∈ liftCone K) (hs : w₁ + w₂ = liftPt x) :
    ∃ s : ℝ, w₁ = s • liftPt x := by
  rcases (mem_liftCone hcv).1 h₁ with rfl | ⟨t₁, ht₁, x₁, hx₁, rfl⟩
  · exact ⟨0, by simp⟩
  rcases (mem_liftCone hcv).1 h₂ with rfl | ⟨t₂, ht₂, x₂, hx₂, rfl⟩
  · exact ⟨1, by rw [one_smul, ← hs, add_zero]⟩
  have hf := congrArg Prod.fst hs
  have hsn := congrArg Prod.snd hs
  simp only [liftPt, Prod.fst_add, Prod.smul_mk, smul_eq_mul, mul_one, Prod.snd_add] at hf hsn
  have hseg : x ∈ openSegment ℝ x₁ x₂ := ⟨t₁, t₂, ht₁, ht₂, hf, hsn⟩
  obtain ⟨h1, -⟩ := hx.2 hx₁ hx₂ hseg
  exact ⟨t₁, rfl⟩

/-- **Extreme points go to rank-one matrices.** If a linear equivalence `Φ` of the lifted span
`E_K` onto `Herm_m(D)` carries the cone over `K` onto the positive cone, the image of the lift of
an extreme point of `K` is a real multiple of a trace-one idempotent. -/
theorem rankOne_of_extreme (hcv : Convex ℝ K) {m d : ℕ} (h : Allowed m d)
    (Φ : spanLift K ≃ₗ[ℝ] hermSub m d)
    (hC : ∀ v : spanLift K, (v : ℝ × V) ∈ liftCone K ↔ (Φ v : Mat m) ∈ PosCone m d)
    {x : V} (hx : x ∈ K.extremePoints ℝ) (hxs : liftPt x ∈ spanLift K) :
    (Φ ⟨liftPt x, hxs⟩ : Mat m) ∈ rankOne m d := by
  classical
  set A := Φ ⟨liftPt x, hxs⟩
  have hApos : (A : Mat m) ∈ PosCone m d := (hC _).1 (liftPt_mem_liftCone hx.1)
  obtain ⟨t, Q, hQ, horth, -, hsum, hAe⟩ := ProjectiveFaces.Spectral.spectral h A.2
  have hfr : ProjectiveFaces.Spectral.IsFrame m d Q := ⟨hQ, horth, hsum⟩
  have ht : ∀ i, 0 ≤ t i :=
    ((ProjectiveFaces.Spectral.coneByIdempotents h).1 t Q hfr).1 (hAe ▸ hApos)
  have hA0 : A ≠ 0 := by
    intro h0
    have : (⟨liftPt x, hxs⟩ : spanLift K) = 0 := Φ.injective (by rw [map_zero]; exact h0)
    have := congrArg (fun v : spanLift K => (v : ℝ × V).1) this
    simp [liftPt] at this
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hA0
    apply Subtype.ext
    rw [hAe]; simp [hcon]
  have hB : t i • Q i ∈ PosCone m d := posCone_smul h (idem_mem_posCone h (hQ i)) (ht i)
  have hBr : (A : Mat m) - t i • Q i ∈ PosCone m d := by
    have : (A : Mat m) - t i • Q i = ∑ j ∈ Finset.univ.erase i, t j • Q j := by
      rw [hAe, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    rw [this]
    exact posCone_sum h _ _ fun j _ => posCone_smul h (idem_mem_posCone h (hQ j)) (ht j)
  have hBH : t i • Q i ∈ hermSub m d := hB.1
  have hBrH : (A : Mat m) - t i • Q i ∈ hermSub m d := hBr.1
  set w₁ := Φ.symm ⟨_, hBH⟩
  set w₂ := Φ.symm ⟨_, hBrH⟩
  have hw₁ : (w₁ : ℝ × V) ∈ liftCone K := (hC w₁).2 (by simpa [w₁] using hB)
  have hw₂ : (w₂ : ℝ × V) ∈ liftCone K := (hC w₂).2 (by simpa [w₂] using hBr)
  have hsum' : w₁ + w₂ = ⟨liftPt x, hxs⟩ := by
    apply Φ.injective
    rw [map_add]
    apply Subtype.ext
    simp [w₁, w₂, A]
  obtain ⟨s, hs⟩ := ray_of_extreme hcv hx hw₁ hw₂ (congrArg Subtype.val hsum')
  have hw₁' : w₁ = s • (⟨liftPt x, hxs⟩ : spanLift K) := Subtype.ext hs
  have hBs : t i • Q i = s • (A : Mat m) := by
    have h1 := congrArg (fun v => ((Φ v : hermSub m d) : Mat m)) hw₁'
    simp only [map_smul, Submodule.coe_smul] at h1
    have h2 : ((Φ w₁ : hermSub m d) : Mat m) = t i • Q i := by simp [w₁]
    rw [← h2, h1]
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, smul_eq_zero] at hBs
    rcases hBs with h' | h'
    · exact hi h'
    · have := (hQ i).2.2; rw [h'] at this; simp [ProjectiveFacesTargets.htr] at this
  refine ⟨s⁻¹ * t i, Q i, hQ i, ?_⟩
  rw [mul_smul, hBs, smul_smul, inv_mul_cancel₀ hs0, one_smul]

end Ray

end ProjectiveFaces.Glue
