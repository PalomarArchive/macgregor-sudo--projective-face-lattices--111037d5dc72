module

public import ProjectiveFaces.JoinODE.Linear
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linear differential systems on a compact interval

For a continuous family `A(t)` of bounded operators on a Banach space and a compact interval
`[a, b]`, the linear system `z' = A(t) z` has a solution with any initial value at `a`
(`linear_exists`), and two solutions that agree at one time agree throughout (`linear_unique`).
Existence glues finitely many local solutions given by the Picard–Lindelöf theorem
(E. Lindelöf, *Sur l'application de la méthode des approximations successives aux équations
différentielles ordinaires du premier ordre*, C. R. Acad. Sci. Paris 118 (1894), 454–457), in
the form `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀` of Mathlib, on intervals of
a fixed length on which the operators are uniformly small. Uniqueness is Grönwall's inequality in
the form `JoinODE.eqOn_zero_of_norm_deriv_le`.

`frame_lower_bound`: a continuous family of frames, linearly independent at every time of a
compact interval, has coefficients bounded uniformly by the vectors they produce.
-/

@[expose] public section

open Set Metric

noncomputable section

namespace ProjectiveFaces.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local existence on a short interval: if `‖A(t)‖ ≤ M` on `[c, c']` and `M (c' - c) ≤ 1/2`. -/
theorem linear_local [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {c c' M : ℝ} (hcc : c ≤ c')
    (hM0 : 0 ≤ M) (hA : ContinuousOn A (Icc c c')) (hAM : ∀ t ∈ Icc c c', ‖A t‖ ≤ M)
    (hδ : M * (c' - c) ≤ 1 / 2) (x₀ : E) :
    ∃ z : ℝ → E, z c = x₀ ∧ ∀ t ∈ Icc c c', HasDerivWithinAt z (A t (z t)) (Icc c c') t := by
  set R : ℝ := ‖x₀‖ + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hL0 : 0 ≤ M * (2 * ‖x₀‖ + 1) := by positivity
  have hPL : IsPicardLindelof (fun t x => A t x) (⟨c, left_mem_Icc.2 hcc⟩ : Icc c c') x₀
      ⟨R, hR0⟩ 0 ⟨M * (2 * ‖x₀‖ + 1), hL0⟩ ⟨M, hM0⟩ := by
    refine ⟨fun t ht => ?_, fun x _ => ?_, fun t ht x hx => ?_, ?_⟩
    · refine ((A t).lipschitzWith.weaken ?_).lipschitzOnWith
      change ‖A t‖ ≤ M
      exact hAM t ht
    · exact hA.clm_apply continuousOn_const
    · have hx' : ‖x‖ ≤ 2 * ‖x₀‖ + 1 := by
        have h2 : ‖x‖ ≤ ‖x₀‖ + R := norm_le_of_mem_closedBall hx
        linarith
      change ‖A t x‖ ≤ M * (2 * ‖x₀‖ + 1)
      calc ‖A t x‖ ≤ ‖A t‖ * ‖x‖ := (A t).le_opNorm x
        _ ≤ M * (2 * ‖x₀‖ + 1) :=
          mul_le_mul (hAM t ht) hx' (norm_nonneg _) hM0
    · change M * (2 * ‖x₀‖ + 1) * max (c' - c) (c - c) ≤ R - 0
      rw [sub_self, sub_zero, max_eq_left (by linarith)]
      have : M * (2 * ‖x₀‖ + 1) * (c' - c) = (2 * ‖x₀‖ + 1) * (M * (c' - c)) := by ring
      rw [this]
      calc (2 * ‖x₀‖ + 1) * (M * (c' - c)) ≤ (2 * ‖x₀‖ + 1) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hδ (by positivity)
        _ ≤ R := by rw [hR]; linarith [norm_nonneg x₀]
  obtain ⟨z, hz0, hz⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨z, hz0, hz⟩

/-- Gluing two solutions of a linear system at a common time. -/
theorem linear_glue {A : ℝ → E →L[ℝ] E} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {z₁ z₂ : ℝ → E}
    (h₁ : ∀ t ∈ Icc a c, HasDerivWithinAt z₁ (A t (z₁ t)) (Icc a c) t)
    (h₂ : ∀ t ∈ Icc c b, HasDerivWithinAt z₂ (A t (z₂ t)) (Icc c b) t) (hc : z₂ c = z₁ c) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => if t ≤ c then z₁ t else z₂ t)
      (A t (if t ≤ c then z₁ t else z₂ t)) (Icc a b) t := by
  intro t ht
  set z : ℝ → E := fun t => if t ≤ c then z₁ t else z₂ t with hzdef
  have e₁ : ∀ x ∈ Icc a c, z x = z₁ x := fun x hx => by simp [hzdef, hx.2]
  have e₂ : ∀ x ∈ Icc c b, z x = z₂ x := by
    intro x hx
    by_cases hxc : x ≤ c
    · have : x = c := le_antisymm hxc hx.1
      subst this; simp [hzdef, hc]
    · simp [hzdef, hxc]
  rw [← Icc_union_Icc_eq_Icc hac hcb]
  change HasDerivWithinAt z (A t (z t)) (Icc a c ∪ Icc c b) t
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases htc : t ∈ Icc a c
    · rw [e₁ t htc]
      exact (h₁ t htc).congr_of_mem e₁ htc
    · refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_notMem_closure ?_)
      rwa [closure_Icc]
  · by_cases htc : t ∈ Icc c b
    · rw [e₂ t htc]
      exact (h₂ t htc).congr_of_mem e₂ htc
    · refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_notMem_closure ?_)
      rwa [closure_Icc]

/-- Existence for a linear system with continuous coefficients on a compact interval. -/
theorem linear_exists [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (x₀ : E) :
    ∃ z : ℝ → E, z a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt z (A t (z t)) (Icc a b) t := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hAM : ∀ t ∈ Icc a b, ‖A t‖ ≤ M := fun t ht => (hM₀ t ht).trans (le_max_left _ _)
  set δ : ℝ := 1 / (2 * (M + 1))
  have hδ0 : 0 < δ := by positivity
  have hMδ : M * δ ≤ 1 / 2 := by
    have : M * δ = (1 / 2) * (M / (M + 1)) := by
      simp only [δ]; field_simp
    rw [this]
    have : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  -- endpoints `e n = min b (a + (n + 1) δ)`
  set e : ℕ → ℝ := fun n => min b (a + (n + 1) * δ)
  have hae : ∀ n, a ≤ e n := fun n => le_min hab (by
    have : (0 : ℝ) ≤ (n + 1) * δ := by positivity
    linarith)
  have heb : ∀ n, e n ≤ b := fun n => min_le_left _ _
  have P : ∀ n : ℕ, ∀ x : E, ∃ z : ℝ → E, z a = x ∧
      ∀ t ∈ Icc a (e n), HasDerivWithinAt z (A t (z t)) (Icc a (e n)) t := by
    intro n
    induction n with
    | zero =>
      intro x
      refine linear_local (hae 0) hM0 (hA.mono (Icc_subset_Icc le_rfl (heb 0)))
        (fun t ht => hAM t ⟨ht.1, ht.2.trans (heb 0)⟩) ?_ x
      have : e 0 - a ≤ δ := by
        have := min_le_right b (a + ((0 : ℕ) + 1) * δ)
        simp only [e]; push_cast at this ⊢; linarith
      calc M * (e 0 - a) ≤ M * δ := mul_le_mul_of_nonneg_left this hM0
        _ ≤ 1 / 2 := hMδ
    | succ n ih =>
      intro x
      obtain ⟨z₁, hz₁0, hz₁⟩ := ih x
      have hle : e n ≤ e (n + 1) := by
        simp only [e]; push_cast
        exact min_le_min le_rfl (by nlinarith)
      have hdiff : e (n + 1) - e n ≤ δ := by
        simp only [e]; push_cast
        rcases le_total b (a + (n + 1) * δ) with h | h
        · rw [min_eq_left h, min_eq_left (by nlinarith)]; simp; linarith
        · rw [min_eq_right h]
          have := min_le_right b (a + (n + 1 + 1) * δ)
          linarith
      obtain ⟨z₂, hz₂0, hz₂⟩ := linear_local hle hM0
        (hA.mono (Icc_subset_Icc (hae n) (heb _)))
        (fun t ht => hAM t ⟨(hae n).trans ht.1, ht.2.trans (heb _)⟩)
        ((mul_le_mul_of_nonneg_left hdiff hM0).trans hMδ) (z₁ (e n))
      refine ⟨fun t => if t ≤ e n then z₁ t else z₂ t, by simp [hae n, hz₁0], ?_⟩
      exact linear_glue (hae n) hle hz₁ hz₂ hz₂0
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have heN : e N = b := by
    simp only [e]
    refine min_eq_left ?_
    have : b - a < N * δ := (div_lt_iff₀ hδ0).1 hN
    nlinarith
  obtain ⟨z, hz0, hz⟩ := P N x₀
  rw [heN] at hz
  exact ⟨z, hz0, hz⟩

/-- Uniqueness for a linear system with continuous coefficients on a compact interval. -/
theorem linear_unique {A : ℝ → E →L[ℝ] E} {a b t₀ : ℝ} (hA : ContinuousOn A (Icc a b))
    {z₁ z₂ : ℝ → E}
    (h₁ : ∀ t ∈ Icc a b, HasDerivWithinAt z₁ (A t (z₁ t)) (Icc a b) t)
    (h₂ : ∀ t ∈ Icc a b, HasDerivWithinAt z₂ (A t (z₂ t)) (Icc a b) t)
    (ht₀ : t₀ ∈ Icc a b) (h0 : z₁ t₀ = z₂ t₀) : ∀ t ∈ Icc a b, z₁ t = z₂ t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have key := JoinODE.eqOn_zero_of_norm_deriv_le (z := fun t => z₁ t - z₂ t)
    (z' := fun t => A t (z₁ t) - A t (z₂ t)) (K := M)
    (fun t ht => (h₁ t ht).sub (h₂ t ht))
    (fun t ht => by
      rw [← map_sub]
      exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _)))
    ht₀ (by simp [h0])
  intro t ht
  exact sub_eq_zero.1 (key t ht)

/-- A continuous family of linearly independent frames on a compact interval: coefficients are
bounded by the vectors they produce, uniformly in time. -/
theorem frame_lower_bound [FiniteDimensional ℝ E] {k : ℕ} {z : Fin k → ℝ → E} {a b : ℝ}
    (hz : ∀ i, ContinuousOn (z i) (Icc a b))
    (hli : ∀ t ∈ Icc a b, LinearIndependent ℝ (fun i => z i t)) :
    ∃ μ > 0, ∀ t ∈ Icc a b, ∀ c : Fin k → ℝ, μ * ‖c‖ ≤ ‖∑ i, c i • z i t‖ := by
  set S : Set (ℝ × (Fin k → ℝ)) := Icc a b ×ˢ sphere 0 1
  set F : ℝ × (Fin k → ℝ) → ℝ := fun p => ‖∑ i, p.2 i • z i p.1‖
  have hcomb : ∀ t ∈ Icc a b, ∀ c : Fin k → ℝ, c ≠ 0 →
      ‖∑ i, c i • z i t‖ = ‖c‖ * F (t, ‖c‖⁻¹ • c) := by
    intro t _ c hc
    have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
    simp only [F, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, norm_smul, norm_inv, norm_norm, ← mul_assoc,
      mul_inv_cancel₀ hn, one_mul]
  by_cases hS : S.Nonempty
  · have hSc : IsCompact S := isCompact_Icc.prod (isCompact_sphere 0 1)
    have hFc : ContinuousOn F S := by
      refine ContinuousOn.norm ?_
      refine continuousOn_finsetSum _ fun i _ => ?_
      refine ContinuousOn.smul ((continuous_apply i).comp continuous_snd).continuousOn ?_
      exact (hz i).comp continuous_fst.continuousOn fun p hp => hp.1
    obtain ⟨p, hpS, hpmin⟩ := hSc.exists_isMinOn hS hFc
    have hpos : 0 < F p := by
      refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm ?_)
      intro h0
      have h0' : ∑ i, p.2 i • z i p.1 = 0 := norm_eq_zero.1 h0
      have hzero := (Fintype.linearIndependent_iff.1 (hli p.1 hpS.1)) p.2 h0'
      have : p.2 = 0 := funext hzero
      have h1 := hpS.2
      rw [mem_sphere_zero_iff_norm, this, norm_zero] at h1
      exact zero_ne_one h1
    refine ⟨F p, hpos, fun t ht c => ?_⟩
    by_cases hc : c = 0
    · simp [hc]
    · rw [hcomb t ht c hc, mul_comm]
      refine mul_le_mul_of_nonneg_left (hpmin ⟨ht, ?_⟩) (norm_nonneg _)
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]
  · refine ⟨1, one_pos, fun t ht c => ?_⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      refine hS ⟨(t, ‖c‖⁻¹ • c), ht, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]

end ProjectiveFaces.Connection
