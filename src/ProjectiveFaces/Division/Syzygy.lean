module

public import ProjectiveFaces.SpinBasic.Cone
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Quadratic maps vanishing on the null cone

Two consequences of the divisibility of polynomials vanishing on the null cone by `det`,
proved here directly by expanding along the identity matrix (the time direction of the
Lorentz coordinates `u = tr n / 2`):

* a real quadratic form on `Herm₂(C)` vanishing at every `J(s)` is a multiple of `det`;
* **the syzygy**: a homogeneous quadratic map `R : Herm₂(C) → C²` with `J(s) R(J(s)) = 0` for
  all `s` has the form `R(n) = n♯ τ(n)` for a real linear map `τ`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Division

open CompositionAlgebra ProjectiveFaces.SpinBasic

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

/-- Expansion of a quadratic map along a line. -/
theorem quadratic_expand {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℝ M]
    [Module ℝ N] (Q : QuadraticMap ℝ M N) (ε : ℝ) (a v : M) :
    Q (ε • a + v) = (ε ^ 2) • Q a + ε • QuadraticMap.polar Q a v + Q v := by
  rw [QuadraticMap.map_add (⇑Q) (ε • a) v, QuadraticMap.map_smul, QuadraticMap.polar_smul_left, sq]
  abel

/-- The traceless part `n - (tr n / 2) I`. -/
def vpart (n : Herm2 C) : Herm2 C := n - (tr n / 2) • one

theorem vpart_decomp (n : Herm2 C) : n = (tr n / 2) • one + vpart n := by
  simp [vpart]

theorem tr_vpart (n : Herm2 C) : tr (vpart n) = 0 := by
  simp only [vpart, sub_eq_add_neg, tr_add, tr_neg, tr_smul, tr_one]; ring

theorem det_smul_one_add (ε : ℝ) (v : Herm2 C) :
    det (ε • one + v) = det v + ε * tr v + ε ^ 2 := by
  rw [add_comm, det_add_smul_one]

theorem det_nonpos_of_tr_eq_zero {v : Herm2 C} (h : tr v = 0) : det v ≤ 0 := by
  obtain ⟨a, b, z⟩ := v
  simp only [tr, det] at h ⊢
  have := nf_nonneg z
  have hb : b = -a := by linarith
  subst hb
  nlinarith [sq_nonneg a]

theorem eq_zero_of_tr_det {v : Herm2 C} (ht : tr v = 0) (h : det v = 0) : v = 0 := by
  obtain ⟨a, b, z⟩ := v
  simp only [tr, det] at h ht
  have hz := nf_nonneg z
  have hb : b = -a := by linarith
  subst hb
  have ha : a = 0 := by nlinarith
  subst ha
  have hz0 : z = 0 := nf_eq_zero_iff.mp (by linarith)
  subst hz0
  simp

/-- The points `± √(-det v) I + v` with `tr v = 0` lie on the null cone. -/
theorem det_null_point {v : Herm2 C} (ht : tr v = 0) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    det ((σ * √(-det v)) • one + v) = 0 := by
  rw [det_smul_one_add, ht, mul_pow, hσ, Real.sq_sqrt (by linarith [det_nonpos_of_tr_eq_zero ht])]
  ring

/-- A quadratic form vanishing at every `J(s)` vanishes on the whole null cone. -/
theorem quadratic_zero_of_null [Nontrivial C] {N : Type*} [AddCommGroup N] [Module ℝ N]
    (Q : QuadraticMap ℝ (Herm2 C) N) (hQ : ∀ s, Q (J s) = 0) {m : Herm2 C} (hm : det m = 0) :
    Q m = 0 := by
  obtain ⟨s, rfl | rfl⟩ := (nullParam m).mp hm
  · exact hQ s
  · rw [QuadraticMap.map_neg, hQ s]

/-- A real quadratic form on `Herm₂(C)` vanishing at every `J(s)` is a multiple of `det`. -/
theorem nullQuadratic [Nontrivial C] (Q : QuadraticMap ℝ (Herm2 C) ℝ)
    (hQ : ∀ s, Q (J s) = 0) : ∀ n, Q n = Q one * det n := by
  intro n
  have hdec := vpart_decomp n
  have htr := tr_vpart n
  generalize vpart n = v at hdec htr
  set ρ := √(-det v) with hρ
  have hρsq : ρ ^ 2 = -det v := Real.sq_sqrt (by linarith [det_nonpos_of_tr_eq_zero htr])
  have hp := quadratic_zero_of_null Q hQ (det_null_point htr 1 (by norm_num))
  have hm := quadratic_zero_of_null Q hQ (det_null_point htr (-1) (by norm_num))
  rw [one_mul, ← hρ, quadratic_expand] at hp
  rw [← hρ, quadratic_expand] at hm
  simp only [smul_eq_mul] at hp hm
  have hP : ρ * QuadraticMap.polar Q one v = 0 := by linear_combination (hp - hm) / 2
  have hQv : Q v = det v * Q one := by linear_combination (hp + hm) / 2 - Q one * hρsq
  have hP0 : QuadraticMap.polar Q one v = 0 := by
    rcases eq_or_ne ρ 0 with h0 | h0
    · have : det v = 0 := by nlinarith
      rw [eq_zero_of_tr_det htr this, QuadraticMap.polar_zero_right]
    · exact (mul_eq_zero.mp hP).resolve_left h0
  rw [hdec, quadratic_expand, hP0, hQv, det_smul_one_add, htr]
  simp only [smul_eq_mul]
  ring

/-- `n ↦ act n X` as a real linear map. -/
def actLeft (X : C × C) : Herm2 C →ₗ[ℝ] C × C where
  toFun n := act n X
  map_add' n m := act_add_left n m X
  map_smul' r n := act_smul_left r n X

/-- The traceless part as a real linear map. -/
def vpartL : Herm2 C →ₗ[ℝ] Herm2 C where
  toFun := vpart
  map_add' n m := by
    simp only [vpart, tr_add, add_div, add_smul]; abel
  map_smul' r n := by
    simp only [vpart, tr_smul, smul_sub, smul_smul, RingHom.id_apply]; congr 2; ring

/-- The linear factor of the syzygy. -/
def tauL (R : QuadraticMap ℝ (Herm2 C) (C × C)) : Herm2 C →ₗ[ℝ] C × C :=
  ((1 / 2 : ℝ) • trL.smulRight (R one))
    + (QuadraticMap.polarBilin R one + actLeft (R one)) ∘ₗ vpartL

theorem tauL_apply (R : QuadraticMap ℝ (Herm2 C) (C × C)) (n : Herm2 C) :
    tauL R n = (tr n / 2) • R one + QuadraticMap.polar R one (vpart n) + act (vpart n) (R one) := by
  simp only [tauL, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, QuadraticMap.polarBilin_apply_apply, smul_smul]
  simp [trL, actLeft, vpartL, add_assoc, div_eq_inv_mul]

/-- The cubic `n R(n)` equals `det(n) τ(n)` when it vanishes on the null cone. -/
theorem act_R_eq [Nontrivial C] (R : QuadraticMap ℝ (Herm2 C) (C × C))
    (hR : ∀ s, act (J s) (R (J s)) = 0) (n : Herm2 C) :
    act n (R n) = det n • tauL R n := by
  -- vanishing on the whole null cone
  have hnull : ∀ m : Herm2 C, det m = 0 → act m (R m) = 0 := by
    intro m hm
    obtain ⟨s, rfl | rfl⟩ := (nullParam m).mp hm
    · exact hR s
    · rw [QuadraticMap.map_neg, act_neg_left, hR s, neg_zero]
  have hdec := vpart_decomp n
  have htr := tr_vpart n
  rw [tauL_apply]
  generalize vpart n = v at hdec htr ⊢
  set A := R one
  set P := QuadraticMap.polar R one v
  have hexp : ∀ ε : ℝ, act (ε • one + v) (R (ε • one + v)) =
      (ε ^ 3) • A + (ε ^ 2) • (P + act v A) + ε • (R v + act v P) + act v (R v) := by
    intro ε
    rw [quadratic_expand, act_add_left, act_smul_left, act_one]
    simp only [act_add_right, act_smul_right, smul_add, smul_smul]
    module
  set ρ := √(-det v) with hρ
  have hρsq : ρ ^ 2 = -det v := Real.sq_sqrt (by linarith [det_nonpos_of_tr_eq_zero htr])
  have hp := hnull _ (det_null_point htr 1 (by norm_num))
  have hm := hnull _ (det_null_point htr (-1) (by norm_num))
  rw [one_mul, ← hρ, hexp] at hp
  rw [← hρ, hexp] at hm
  have hD : act v (R v) = (-ρ ^ 2) • (P + act v A) := by
    linear_combination (norm := module) ((1 / 2 : ℝ) • hp + (1 / 2 : ℝ) • hm)
  have hC : R v + act v P = (-ρ ^ 2) • A := by
    rcases eq_or_ne ρ 0 with h0 | h0
    · have : det v = 0 := by nlinarith
      have hv : v = 0 := eq_zero_of_tr_det htr this
      rw [h0]
      simp [hv, P]
    · have h1 : ρ • (R v + act v P + ρ ^ 2 • A) = 0 := by
        linear_combination (norm := module) ((1 / 2 : ℝ) • hp - (1 / 2 : ℝ) • hm)
      have := (smul_eq_zero.mp h1).resolve_left h0
      linear_combination (norm := module) this
  have hdet : det n = (tr n / 2) ^ 2 - ρ ^ 2 := by
    conv_lhs => rw [hdec, det_smul_one_add]
    rw [htr, hρsq]; ring
  rw [hdet]
  conv_lhs => rw [hdec, hexp]
  rw [hD, hC]
  module

/-- **The syzygy.** A homogeneous quadratic map `R : Herm₂(C) → C²` with `J(s) R(J(s)) = 0`
for all `s` has the form `R(n) = n♯ τ(n)` for a real linear map `τ`. -/
theorem linearSyzygy [Nontrivial C] (R : QuadraticMap ℝ (Herm2 C) (C × C))
    (hR : ∀ s, act (J s) (R (J s)) = 0) :
    ∃ τ : Herm2 C →ₗ[ℝ] C × C, ∀ n, R n = act (sharp n) (τ n) := by
  refine ⟨tauL R, ?_⟩
  -- `G(m) = R m - m♯ τ m` is killed by `det m`
  set G : Herm2 C → C × C := fun m => R m - act (sharp m) (tauL R m) with hG
  have hkill : ∀ m, det m • G m = 0 := by
    intro m
    have h1 := act_sharp_act m (R m)
    rw [act_R_eq R hR m, act_smul_right] at h1
    simp only [hG, smul_sub, ← h1, sub_self]
  have hzero : ∀ m, det m ≠ 0 → G m = 0 := fun m hm =>
    (smul_eq_zero.mp (hkill m)).resolve_left hm
  intro n
  suffices G n = 0 from sub_eq_zero.mp this
  rcases ne_or_eq (det n) 0 with hn | hn
  · exact hzero n hn
  -- move off the null cone along the identity
  have hexp : ∀ ε : ℝ, G (n + ε • one) = G n
      + ε • (QuadraticMap.polar R n one - act (sharp n) (tauL R one) - tauL R n)
      + (ε ^ 2) • (R one - tauL R one) := by
    intro ε
    simp only [hG]
    rw [add_comm n, quadratic_expand, sharp_add, sharp_smul, sharp_one, map_add, map_smul,
      act_add_left, act_smul_left, act_one, act_add_right, act_smul_right,
      QuadraticMap.polar_comm]
    module
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 ≤ σ * tr n := by
    rcases le_total 0 (tr n) with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have hoff : ∀ k : ℝ, 0 < k → G (n + (k * σ) • one) = 0 := by
    intro k hk
    apply hzero
    rw [det_add_smul_one, hn, mul_pow, hσ]
    have : 0 ≤ k * σ * tr n := by rw [mul_assoc]; exact mul_nonneg hk.le hσt
    nlinarith
  have h1 := hoff 1 one_pos
  have h2 := hoff 2 two_pos
  have h3 := hoff 3 three_pos
  rw [hexp] at h1 h2 h3
  linear_combination (norm := module) (3 : ℝ) • h1 - (3 : ℝ) • h2 + h3

end ProjectiveFaces.Division

end
