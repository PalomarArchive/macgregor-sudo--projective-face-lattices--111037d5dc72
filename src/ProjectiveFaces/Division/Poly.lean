module

public import ProjectiveFaces.SpinBasic.Defs
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Polynomials vanishing on the null cone are divisible by the determinant

Fix a real basis `b` of the composition algebra `C`. A real polynomial on `Herm₂(C)` is a
polynomial in the coordinates `a`, `b` (the diagonal entries) and the `b`-coordinates of the
off-diagonal entry `z`; in these coordinates the determinant is the quadratic polynomial
`detPoly = a b - Σᵢⱼ ⟨bᵢ, bⱼ⟩ zᵢ zⱼ`.

**Theorem.** A polynomial vanishing on the null cone `{det = 0}` is divisible by `detPoly`.

Proof: pass to Lorentz coordinates `a = u + w`, `b = u - w`, in which the determinant is
`u² - (w² + |z|²)`, monic of degree two in the time variable `u`. Divide by it as a polynomial
in `u`; the remainder `r₀ + r₁ u` vanishes at `u = ±√(w² + |z|²)`, hence (as `w² + |z|² > 0`
off the origin) `r₀` and `r₁` vanish off the origin, hence everywhere by continuity.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Division

open CompositionAlgebra ProjectiveFaces.SpinBasic MvPolynomial

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

variable {ι : Type*} [Fintype ι] (bC : Module.Basis ι ℝ C)

/-- Coordinates of `n = (a, b, z) ∈ Herm₂(C)`: `inl 0 ↦ a`, `inl 1 ↦ b`, `inr i ↦ zᵢ`. -/
def hcoord (n : Herm2 C) : Fin 2 ⊕ ι → ℝ := Sum.elim ![n.1, n.2.1] (bC.repr n.2.2)

/-- The determinant as a polynomial in the coordinates `hcoord`. -/
def detPoly : MvPolynomial (Fin 2 ⊕ ι) ℝ :=
  X (Sum.inl 0) * X (Sum.inl 1)
    - ∑ i, ∑ j, MvPolynomial.C (ip (bC i) (bC j)) * X (Sum.inr i) * X (Sum.inr j)

/-- The norm form in coordinates. -/
theorem nf_sum (c : ι → ℝ) :
    nf (∑ i, c i • bC i) = ∑ i, ∑ j, ip (bC i) (bC j) * c i * c j := by
  simp only [nf_eq_ip, ip, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem eval_detPoly (n : Herm2 C) : eval (hcoord bC n) (detPoly bC) = det n := by
  have h := nf_sum bC (bC.repr n.2.2)
  rw [bC.sum_repr] at h
  simp only [detPoly, hcoord, map_sub, map_mul, eval_X, map_sum, eval_C, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, det, h]

/-! ### Evaluation lemmas -/

theorem eval_aeval_eq {σ τ : Type*} (g : σ → MvPolynomial τ ℝ) (y : τ → ℝ)
    (p : MvPolynomial σ ℝ) : eval y (aeval g p) = eval (fun i => eval y (g i)) p := by
  have : (eval y).comp (aeval g).toRingHom = eval (fun i => eval y (g i)) :=
    ringHom_ext (fun r => by simp) (fun i => by simp)
  exact congrArg (fun f : MvPolynomial σ ℝ →+* ℝ => f p) this

theorem eval_optionEquivLeft {σ : Type*} (x : σ → ℝ) (u : ℝ)
    (P : MvPolynomial (Option σ) ℝ) :
    eval (fun l => Option.elim l u x) P
      = Polynomial.eval u (Polynomial.map (eval x) (optionEquivLeft ℝ σ P)) := by
  have : eval (fun l => Option.elim l u x)
      = (Polynomial.evalRingHom u).comp ((Polynomial.mapRingHom (eval x)).comp
          (optionEquivLeft ℝ σ).toRingEquiv.toRingHom) := by
    refine ringHom_ext (fun r => ?_) (fun l => ?_)
    · simp [optionEquivLeft_C]
    · cases l with
      | none => simp [optionEquivLeft_X_none]
      | some i => simp [optionEquivLeft_X_some]
  rw [this]; rfl

/-! ### Division in the Lorentz coordinates -/

/-- The squared spatial length `w² + |z|²` in the variables `none ↦ w`, `some i ↦ zᵢ`. -/
def spaceSq : MvPolynomial (Option ι) ℝ :=
  X none ^ 2 + ∑ i, ∑ j, MvPolynomial.C (ip (bC i) (bC j)) * X (some i) * X (some j)

/-- The Lorentz determinant `u² - w² - |z|²` in the variables `none ↦ u`, `some none ↦ w`,
`some (some i) ↦ zᵢ`. -/
def lorentzPoly : MvPolynomial (Option (Option ι)) ℝ :=
  X none ^ 2 - (X (some none) ^ 2
    + ∑ i, ∑ j, MvPolynomial.C (ip (bC i) (bC j)) * X (some (some i)) * X (some (some j)))

theorem optionEquivLeft_lorentzPoly :
    optionEquivLeft ℝ (Option ι) (lorentzPoly bC)
      = Polynomial.X ^ 2 - Polynomial.C (spaceSq bC) := by
  simp [lorentzPoly, spaceSq, optionEquivLeft_X_none, optionEquivLeft_X_some, optionEquivLeft_C,
    map_sum, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]

theorem eval_spaceSq (x : Option ι → ℝ) :
    eval x (spaceSq bC) = x none ^ 2 + nf (bC.equivFun.symm (fun i => x (some i))) := by
  rw [Module.Basis.equivFun_symm_apply, nf_sum]
  simp [spaceSq, map_sum]

theorem spaceSq_pos {x : Option ι → ℝ} (hx : x ≠ 0) : 0 < eval x (spaceSq bC) := by
  rw [eval_spaceSq]
  set z := bC.equivFun.symm (fun i => x (some i))
  rcases eq_or_ne (x none) 0 with hw | hw
  · have hz : z ≠ 0 := by
      intro hz
      apply hx
      funext l
      cases l with
      | none => exact hw
      | some i =>
        have := congrArg (fun v => bC.equivFun v i) hz
        simp only [z, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] at this
        exact this
    have := nf_pos hz
    positivity
  · have := nf_nonneg z
    have : 0 < x none ^ 2 := by positivity
    linarith

/-- Division by the monic `X² - c` over a real polynomial ring: if the polynomial vanishes at
both square roots of `c(x)` for every `x`, and `c > 0` off the origin, it is divisible. -/
theorem dvd_X_sq_sub_C {σ : Type*} [Fintype σ] [Nonempty σ] (c : MvPolynomial σ ℝ)
    (hc : ∀ x : σ → ℝ, x ≠ 0 → 0 < eval x c) (P : Polynomial (MvPolynomial σ ℝ))
    (hP : ∀ (x : σ → ℝ) (u : ℝ), u ^ 2 = eval x c →
      Polynomial.eval u (Polynomial.map (eval x) P) = 0) :
    (Polynomial.X ^ 2 - Polynomial.C c) ∣ P := by
  have hDm : (Polynomial.X ^ 2 - Polynomial.C c).Monic :=
    Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have hD1 : (Polynomial.X ^ 2 - Polynomial.C c) ≠ 1 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_one] at this
    exact two_ne_zero this
  have hdiv := Polynomial.modByMonic_add_div P (Polynomial.X ^ 2 - Polynomial.C c)
  have hdeg := Polynomial.natDegree_modByMonic_lt P hDm hD1
  rw [Polynomial.natDegree_X_pow_sub_C] at hdeg
  generalize P %ₘ (Polynomial.X ^ 2 - Polynomial.C c) = r at hdiv hdeg
  generalize P /ₘ (Polynomial.X ^ 2 - Polynomial.C c) = q at hdiv
  have hr := Polynomial.eq_X_add_C_of_natDegree_le_one (show r.natDegree ≤ 1 by omega)
  have hpt : ∀ x : σ → ℝ, ∀ u : ℝ, u ^ 2 = eval x c →
      eval x (r.coeff 1) * u + eval x (r.coeff 0) = 0 := by
    intro x u hu
    have h := hP x u hu
    rw [← hdiv, Polynomial.map_add, Polynomial.eval_add, Polynomial.map_mul,
      Polynomial.eval_mul, Polynomial.map_sub, Polynomial.eval_sub, Polynomial.map_pow,
      Polynomial.eval_pow, Polynomial.map_X, Polynomial.eval_X, Polynomial.map_C,
      Polynomial.eval_C, hu, sub_self, zero_mul, add_zero] at h
    rw [hr, Polynomial.map_add, Polynomial.eval_add, Polynomial.map_mul, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, Polynomial.map_X, Polynomial.eval_X,
      Polynomial.map_C, Polynomial.eval_C] at h
    exact h
  have hoff : ∀ x : σ → ℝ, x ≠ 0 → eval x (r.coeff 1) = 0 ∧ eval x (r.coeff 0) = 0 := by
    intro x hx
    have hpos := hc x hx
    have hρ : 0 < √(eval x c) := Real.sqrt_pos.mpr hpos
    have hsq : √(eval x c) ^ 2 = eval x c := Real.sq_sqrt hpos.le
    have h1 := hpt x _ hsq
    have h2 := hpt x (-√(eval x c)) (by rw [neg_sq, hsq])
    have e1 : eval x (r.coeff 1) = 0 := by
      have : (2 * √(eval x c)) * eval x (r.coeff 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    exact ⟨e1, by rw [e1] at h1; linarith⟩
  have hzero : ∀ d : MvPolynomial σ ℝ, (∀ x : σ → ℝ, x ≠ 0 → eval x d = 0) → d = 0 := by
    intro d hd
    apply MvPolynomial.funext
    intro x
    have : (fun x => eval x d) = fun _ => (0 : ℝ) :=
      Continuous.ext_on (dense_compl_singleton (0 : σ → ℝ)) (continuous_eval d)
        continuous_const (fun x hx => hd x hx)
    simpa using congrFun this x
  have hr1 : r.coeff 1 = 0 := hzero _ fun x hx => (hoff x hx).1
  have hr0 : r.coeff 0 = 0 := hzero _ fun x hx => (hoff x hx).2
  rw [hr, hr1, hr0, map_zero, zero_mul, zero_add] at hdiv
  exact ⟨q, by rw [← hdiv, zero_add]⟩

/-- A polynomial vanishing on the Lorentz null cone is divisible by the Lorentz determinant. -/
theorem lorentzPoly_dvd (P : MvPolynomial (Option (Option ι)) ℝ)
    (hP : ∀ (x : Option ι → ℝ) (u : ℝ), u ^ 2 = eval x (spaceSq bC) →
      eval (fun l => Option.elim l u x) P = 0) :
    lorentzPoly bC ∣ P := by
  have h := dvd_X_sq_sub_C (spaceSq bC) (fun x hx => spaceSq_pos bC hx)
    (optionEquivLeft ℝ (Option ι) P) (fun x u hu => by rw [← eval_optionEquivLeft]; exact hP x u hu)
  rw [← optionEquivLeft_lorentzPoly] at h
  obtain ⟨q, hq⟩ := h
  refine ⟨(optionEquivLeft ℝ (Option ι)).symm q, ?_⟩
  apply (optionEquivLeft ℝ (Option ι)).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, hq]

/-! ### Change of variables -/

/-- Substitution `a = u + w`, `b = u - w`, `zᵢ = zᵢ`. -/
def toLorentz : MvPolynomial (Fin 2 ⊕ ι) ℝ →ₐ[ℝ] MvPolynomial (Option (Option ι)) ℝ :=
  aeval (Sum.elim ![X none + X (some none), X none - X (some none)] (fun i => X (some (some i))))

/-- Substitution `u = (a + b)/2`, `w = (a - b)/2`, `zᵢ = zᵢ`. -/
def fromLorentz : MvPolynomial (Option (Option ι)) ℝ →ₐ[ℝ] MvPolynomial (Fin 2 ⊕ ι) ℝ :=
  aeval (fun l => Option.elim l (MvPolynomial.C (2⁻¹ : ℝ) * (X (Sum.inl 0) + X (Sum.inl 1)))
    (fun o => Option.elim o (MvPolynomial.C (2⁻¹ : ℝ) * (X (Sum.inl 0) - X (Sum.inl 1)))
      (fun i => X (Sum.inr i))))

theorem C_half_two {σ : Type*} : (MvPolynomial.C (2⁻¹ : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
  rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num

theorem fromLorentz_toLorentz (p : MvPolynomial (Fin 2 ⊕ ι) ℝ) :
    fromLorentz (toLorentz p) = p := by
  have : (fromLorentz (ι := ι)).comp toLorentz = AlgHom.id ℝ _ := by
    apply algHom_ext
    intro v
    rcases v with k | i
    · fin_cases k
      · simp [toLorentz, fromLorentz]
        linear_combination (X (Sum.inl 0) : MvPolynomial (Fin 2 ⊕ ι) ℝ) * C_half_two
      · simp [toLorentz, fromLorentz]
        linear_combination (X (Sum.inl 1) : MvPolynomial (Fin 2 ⊕ ι) ℝ) * C_half_two
    · simp [toLorentz, fromLorentz]
  exact congrArg (fun f : MvPolynomial (Fin 2 ⊕ ι) ℝ →ₐ[ℝ] _ => f p) this

theorem fromLorentz_lorentzPoly : fromLorentz (lorentzPoly bC) = detPoly bC := by
  have h2 : (MvPolynomial.C (2⁻¹ : ℝ) : MvPolynomial (Fin 2 ⊕ ι) ℝ) ^ 2 * 4 = 1 := by
    rw [← map_pow, ← map_ofNat MvPolynomial.C 4, ← map_mul]; norm_num
  simp only [lorentzPoly, detPoly, fromLorentz, map_sub, map_add, map_pow, map_sum, map_mul,
    aeval_X, aeval_C, Option.elim, algebraMap_eq]
  linear_combination ((X (Sum.inl 0) : MvPolynomial (Fin 2 ⊕ ι) ℝ) * X (Sum.inl 1)) * h2

/-- **Divisibility by the determinant.** A real polynomial in the coordinates of `Herm₂(C)` that
vanishes on the null cone `{det = 0}` is divisible by the determinant polynomial. -/
theorem nullDivides (p : MvPolynomial (Fin 2 ⊕ ι) ℝ)
    (hp : ∀ n : Herm2 C, det n = 0 → eval (hcoord bC n) p = 0) :
    detPoly bC ∣ p := by
  have hL : lorentzPoly bC ∣ toLorentz p := by
    apply lorentzPoly_dvd
    intro x u hu
    set z := bC.equivFun.symm (fun i => x (some i))
    let n : Herm2 C := (u + x none, u - x none, z)
    have hcoordn : (fun v => eval (fun l => Option.elim l u x)
        (Sum.elim ![X none + X (some none), X none - X (some none)]
          (fun i => X (some (some i))) v)) = hcoord bC n := by
      funext v
      rcases v with k | i
      · fin_cases k <;> simp [hcoord, n]
      · have : bC.repr z i = x (some i) := by
          rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
        simp [hcoord, n, this]
    rw [toLorentz, eval_aeval_eq, hcoordn]
    apply hp
    rw [eval_spaceSq] at hu
    simp only [det, n]
    nlinarith
  obtain ⟨q, hq⟩ := hL
  refine ⟨fromLorentz q, ?_⟩
  rw [← fromLorentz_toLorentz p, hq, map_mul, fromLorentz_lorentzPoly]

end ProjectiveFaces.Division

end
