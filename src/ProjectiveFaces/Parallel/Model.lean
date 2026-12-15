module

public import ProjectiveFaces.Symbol.Model
public import ProjectiveFaces.Division.Syzygy
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The shear operator in model coordinates

Let `C` be a real composition algebra, `J(s) = s s*` on `C²` with polarization `J(s, t)`, and
`β` the polarization of `det` on `Herm₂(C)`. For a real linear map `L : Herm₂(C) → C²` put
`Λ_J(L)(x, y, z) = J(x, L J(y, z)) + J(y, L J(z, x)) + J(z, L J(x, y))`, a symmetric trilinear
map (`shear`). This file proves the general algebraic facts used for the unique correction:

* `two_beta_shear`: `2 β(J(x), Λ_J(L)(x, x, y)) = ⟨y, J(x)♯ L(J(x))⟩`;
* `shear_injective`: `Λ_J(L) = 0` forces `L = 0` (division of a quadratic form vanishing on the
  null cone by the determinant, `Division.nullQuadratic`);
* the auxiliary lemmas: representation of linear functionals by the inner product of `C²`
  (finite dimension), polarization of symmetric trilinear maps, and coefficient extraction for
  real polynomial identities.

The two-by-two identities are those of `SpinBasic` (J. C. Baez, *The octonions*, Bull. AMS 39
(2002), §3.4).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Parallel

open CompositionAlgebra ProjectiveFaces.SpinBasic Module

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

/-! ### Small linearity lemmas -/

theorem Jpair_add_left (s s' t : C × C) : Jpair (s + s') t = Jpair s t + Jpair s' t := by
  rw [Jpair_symm, Jpair_add_right, Jpair_symm t, Jpair_symm t]

theorem Jpair_smul_left (r : ℝ) (s t : C × C) : Jpair (r • s) t = r • Jpair s t := by
  rw [Jpair_symm, Jpair_smul_right, Jpair_symm]

theorem beta_add_left (n n' m : Herm2 C) : beta (n + n') m = beta n m + beta n' m := by
  rw [beta_symm, beta_add_right, beta_symm m, beta_symm m]

theorem beta_smul_left (r : ℝ) (n m : Herm2 C) : beta (r • n) m = r * beta n m := by
  rw [beta_symm, beta_smul_right, beta_symm]

theorem beta_neg_right (n m : Herm2 C) : beta n (-m) = -beta n m := by
  have := beta_smul_right n m (-1)
  simpa using this

theorem beta_sub_right (n m m' : Herm2 C) : beta n (m - m') = beta n m - beta n m' := by
  rw [sub_eq_add_neg, beta_add_right, beta_neg_right, ← sub_eq_add_neg]

theorem beta_zero_right (n : Herm2 C) : beta n 0 = 0 := by
  have := beta_smul_right n 0 0
  simpa using this

theorem beta_zero_left (n : Herm2 C) : beta 0 n = 0 := by
  rw [beta_symm, beta_zero_right]

theorem ip2_neg_right (s t : C × C) : ip2 s (-t) = -ip2 s t := by
  have := ip2_smul_right (-1) s t
  simpa using this

/-- `n ↦ n w` as a real linear map. -/
def actAt (w : C × C) : Herm2 C →ₗ[ℝ] C × C where
  toFun n := act n w
  map_add' n m := act_add_left n m w
  map_smul' r n := act_smul_left r n w

@[simp] theorem actAt_apply (w : C × C) (n : Herm2 C) : actAt w n = act n w := rfl

/-! ### Representation of functionals by the inner product of `C²` -/

/-- `w ↦ ⟨·, w⟩` as a linear map into the dual of `C²`. -/
def ip2Dual : (C × C) →ₗ[ℝ] Dual ℝ (C × C) :=
  LinearMap.mk₂ ℝ (fun w y => ip2 y w) (fun w w' y => ip2_add_right y w w')
    (fun r w y => ip2_smul_right r y w) (fun w y y' => ip2_add_left y y' w)
    (fun r w y => ip2_smul_left r y w)

@[simp] theorem ip2Dual_apply (w y : C × C) : ip2Dual w y = ip2 y w := rfl

theorem ip2Dual_injective : Function.Injective (ip2Dual (C := C)) := by
  intro w w' h
  apply eq_of_ip2_eq
  intro y
  have := LinearMap.congr_fun h y
  simp only [ip2Dual_apply] at this
  rw [ip2_symm, this, ip2_symm]

theorem ip2Dual_bijective [FiniteDimensional ℝ C] :
    Function.Bijective (ip2Dual (C := C)) := by
  refine ⟨ip2Dual_injective, ?_⟩
  have hr : finrank ℝ (C × C) = finrank ℝ (Dual ℝ (C × C)) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := C × C)).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ip2Dual) hr).mp
    ip2Dual_injective

/-- The inner product of `C²` represents every linear functional (finite dimension). -/
def ip2Equiv [FiniteDimensional ℝ C] : (C × C) ≃ₗ[ℝ] Dual ℝ (C × C) :=
  LinearEquiv.ofBijective ip2Dual ip2Dual_bijective

theorem ip2_ip2Equiv_symm [FiniteDimensional ℝ C] (φ : Dual ℝ (C × C)) (y : C × C) :
    ip2 y ((ip2Equiv (C := C)).symm φ) = φ y := by
  have h : ip2Dual ((ip2Equiv (C := C)).symm φ) = φ := (ip2Equiv (C := C)).apply_symm_apply φ
  exact LinearMap.congr_fun h y

/-! ### Polarization and coefficient extraction -/

/-- A real trilinear map, symmetric under the transpositions of the first two and of the last
two arguments, vanishes if it vanishes on the diagonal. -/
theorem trilinear_eq_zero {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (T : M → M → M → N)
    (hadd : ∀ x x' y z, T (x + x') y z = T x y z + T x' y z)
    (hsmul : ∀ (r : ℝ) x y z, T (r • x) y z = r • T x y z)
    (h12 : ∀ x y z, T x y z = T y x z) (h23 : ∀ x y z, T x y z = T x z y)
    (h : ∀ x, T x x x = 0) : ∀ x y z, T x y z = 0 := by
  have hadd2 : ∀ x y y' z, T x (y + y') z = T x y z + T x y' z := by
    intro x y y' z; rw [h12, hadd, h12 y, h12 y']
  have hadd3 : ∀ x y z z', T x y (z + z') = T x y z + T x y z' := by
    intro x y z z'; rw [h23, hadd2, h23 x z, h23 x z']
  have hneg : ∀ x y z, T (-x) y z = -T x y z := by
    intro x y z; have := hsmul (-1) x y z; simpa using this
  have hneg2 : ∀ x y z, T x (-y) z = -T x y z := by
    intro x y z; rw [h12, hneg, h12]
  have hneg3 : ∀ x y z, T x y (-z) = -T x y z := by
    intro x y z; rw [h23, hneg2, h23]
  -- first: `T x x y = 0`
  have hxxy : ∀ x y, T x x y = 0 := by
    intro x y
    have e1 := h (x + y)
    have e2 := h (x + -y)
    simp only [hadd, hadd2, hadd3, hneg, hneg2, hneg3, neg_neg, h x, h y] at e1 e2
    have s1 : T x y x = T x x y := h23 x y x
    have s2 : T y x x = T x x y := by rw [h12, h23]
    have s3 : T y x y = T x y y := h12 y x y
    have s4 : T y y x = T x y y := by rw [h23, h12]
    rw [s1, s2, s3, s4] at e1 e2
    have e1' : (3 : ℝ) • T x x y + (3 : ℝ) • T x y y = 0 := by rw [← e1]; module
    have e2' : -(3 : ℝ) • T x x y + (3 : ℝ) • T x y y = 0 := by rw [← e2]; module
    have : (6 : ℝ) • T x x y = 0 := by
      have e3 : (6 : ℝ) • T x x y = ((3 : ℝ) • T x x y + (3 : ℝ) • T x y y)
          - (-(3 : ℝ) • T x x y + (3 : ℝ) • T x y y) := by module
      rw [e3, e1', e2', sub_zero]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  intro x y z
  have e := hxxy (x + y) z
  rw [hadd, hadd2, hadd2, hxxy x z, hxxy y z, zero_add, add_zero, h12 y x] at e
  have : (2 : ℝ) • T x y z = 0 := by rw [two_smul]; exact e
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

/-- Coefficient extraction for a real polynomial identity of degree at most five. -/
theorem coeffs_eq_zero_five (c : Fin 6 → ℝ)
    (h : ∀ s : ℝ, c 0 + c 1 * s + c 2 * s ^ 2 + c 3 * s ^ 3 + c 4 * s ^ 4 + c 5 * s ^ 5 = 0) :
    ∀ k, c k = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  have h5 := h 3
  norm_num at h0 h1 h2 h3 h4 h5
  intro k
  fin_cases k <;> simp <;> linarith

/-- Coefficient of degree one of a real polynomial identity of degree at most four without
constant term. -/
theorem coeff_one_eq_zero (e1 e2 e3 e4 : ℝ)
    (h : ∀ t : ℝ, e1 * t + e2 * t ^ 2 + e3 * t ^ 3 + e4 * t ^ 4 = 0) : e1 = 0 := by
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  norm_num at h1 h2 h3 h4
  linarith

/-! ### The shear operator -/

/-- `Λ_J(L)(x, y, z) = J(x, L J(y, z)) + J(y, L J(z, x)) + J(z, L J(x, y))`. -/
def shear (L : Herm2 C →ₗ[ℝ] C × C) (x y z : C × C) : Herm2 C :=
  Jpair x (L (Jpair y z)) + Jpair y (L (Jpair z x)) + Jpair z (L (Jpair x y))

theorem shear_add_left (L : Herm2 C →ₗ[ℝ] C × C) (x x' y z : C × C) :
    shear L (x + x') y z = shear L x y z + shear L x' y z := by
  simp only [shear, Jpair_add_left, Jpair_add_right, map_add]; abel

theorem shear_smul_left (L : Herm2 C →ₗ[ℝ] C × C) (r : ℝ) (x y z : C × C) :
    shear L (r • x) y z = r • shear L x y z := by
  simp only [shear, Jpair_smul_left, Jpair_smul_right, map_smul, smul_add]

theorem shear_swap12 (L : Herm2 C →ₗ[ℝ] C × C) (x y z : C × C) :
    shear L x y z = shear L y x z := by
  unfold shear; rw [Jpair_symm z x, Jpair_symm z y, Jpair_symm y x]; abel

theorem shear_swap23 (L : Herm2 C →ₗ[ℝ] C × C) (x y z : C × C) :
    shear L x y z = shear L x z y := by
  simp only [shear, Jpair_symm y z, Jpair_symm z x, Jpair_symm x y]; abel

theorem shear_add_right2 (L : Herm2 C →ₗ[ℝ] C × C) (x y y' z : C × C) :
    shear L x (y + y') z = shear L x y z + shear L x y' z := by
  rw [shear_swap12, shear_add_left, shear_swap12 L y, shear_swap12 L y']

theorem shear_smul_right2 (L : Herm2 C →ₗ[ℝ] C × C) (r : ℝ) (x y z : C × C) :
    shear L x (r • y) z = r • shear L x y z := by
  rw [shear_swap12, shear_smul_left, shear_swap12]

theorem shear_add_right3 (L : Herm2 C →ₗ[ℝ] C × C) (x y z z' : C × C) :
    shear L x y (z + z') = shear L x y z + shear L x y z' := by
  rw [shear_swap23, shear_add_right2, shear_swap23 L x z, shear_swap23 L x z']

theorem shear_smul_right3 (L : Herm2 C →ₗ[ℝ] C × C) (r : ℝ) (x y z : C × C) :
    shear L x y (r • z) = r • shear L x y z := by
  rw [shear_swap23, shear_smul_right2, shear_swap23]

theorem shear_add_map (L L' : Herm2 C →ₗ[ℝ] C × C) (x y z : C × C) :
    shear (L + L') x y z = shear L x y z + shear L' x y z := by
  simp only [shear, LinearMap.add_apply, Jpair_add_right]; abel

theorem shear_neg_map (L : Herm2 C →ₗ[ℝ] C × C) (x y z : C × C) :
    shear (-L) x y z = -shear L x y z := by
  have h : ∀ s t : C × C, Jpair s (-t) = -Jpair s t := by
    intro s t; have := Jpair_smul_right s t (-1); simpa using this
  simp only [shear, LinearMap.neg_apply, h]; abel

theorem shear_zero_map (x y z : C × C) : shear (0 : Herm2 C →ₗ[ℝ] C × C) x y z = 0 := by
  have h : ∀ s : C × C, Jpair s 0 = 0 := by
    intro s; have := Jpair_smul_right s 0 0; simpa using this
  simp [shear, h]

/-- `Λ_J(L)(x, x, y) = 2 J(x, L J(x, y)) + J(y, L J(x))`. -/
theorem shear_xxy (L : Herm2 C →ₗ[ℝ] C × C) (x y : C × C) :
    shear L x x y = (2 : ℝ) • Jpair x (L (Jpair x y)) + Jpair y (L (J x)) := by
  simp only [shear, Jpair_self, Jpair_symm y x, two_smul]

/-- `Λ_J(L)(x, x, x) = 3 J(x, L J(x))`. -/
theorem shear_xxx (L : Herm2 C →ₗ[ℝ] C × C) (x : C × C) :
    shear L x x x = (3 : ℝ) • Jpair x (L (J x)) := by
  simp only [shear, Jpair_self]; module

/-- **Pairing identity.** `2 β(J(x), Λ_J(L)(x, x, y)) = ⟨y, J(x)♯ L(J(x))⟩`. -/
theorem two_beta_shear [Nontrivial C] (L : Herm2 C →ₗ[ℝ] C × C) (x y : C × C) :
    2 * beta (J x) (shear L x x y) = ip2 y (act (sharp (J x)) (L (J x))) := by
  rw [shear_xxy, beta_add_right, beta_smul_right, mul_add]
  have h1 : 2 * beta (J x) (Jpair x (L (Jpair x y))) = 0 := by
    rw [two_beta_Jpair, act_sharp_J_self, ip2_zero_left]
  have h2 := two_beta_Jpair (J x) y (L (J x))
  rw [act_symm] at h2
  rw [mul_left_comm, h1, mul_zero, zero_add, h2]

/-- `Λ_J(n ↦ n w)(x, x, x) = 3 ⟨x, w⟩ J(x)`. -/
theorem shear_actAt_xxx [Nontrivial C] (w x : C × C) :
    shear (actAt w) x x x = (3 * ip2 x w) • J x := by
  rw [shear_xxx, actAt_apply, Jpair_act, smul_smul]

/-- **Uniqueness.** If `Λ_J(L) = 0` then `L = 0`. -/
theorem shear_injective [Nontrivial C] (L : Herm2 C →ₗ[ℝ] C × C)
    (h : ∀ x y z, shear L x y z = 0) : L = 0 := by
  -- `J(x)♯ L(J(x)) = 0` for every `x`
  have h0 : ∀ x : C × C, act (sharp (J x)) (L (J x)) = 0 := by
    intro x
    apply eq_of_ip2_eq
    intro y
    have := two_beta_shear L x y
    rw [h, beta_zero_right, mul_zero] at this
    rw [ip2_symm, ← this, ip2_zero_left]
  -- `n♯ L(n) = (det n) L(1)` for every `n`
  have h1 : ∀ n : Herm2 C, act (sharp n) (L n) = det n • L one := by
    intro n
    apply eq_of_ip2_eq
    intro t
    let Bt : LinearMap.BilinMap ℝ (Herm2 C) ℝ :=
      LinearMap.mk₂ ℝ (fun n m => ip2 t (act (sharp n) (L m)))
        (fun n n' m => by rw [sharp_add, act_add_left, ip2_add_right])
        (fun r n m => by rw [sharp_smul, act_smul_left, ip2_smul_right]; rfl)
        (fun n m m' => by rw [map_add, act_add_right, ip2_add_right])
        (fun r n m => by rw [map_smul, act_smul_right, ip2_smul_right]; rfl)
    have hQ := Division.nullQuadratic (LinearMap.BilinMap.toQuadraticMap Bt) (fun s => by
      simp only [LinearMap.BilinMap.toQuadraticMap_apply, Bt, LinearMap.mk₂_apply, h0,
        ip2_zero_right]) n
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, Bt, LinearMap.mk₂_apply, sharp_one,
      act_one] at hQ
    rw [ip2_symm, hQ, ip2_smul_left, ip2_symm, mul_comm]
  set w := L one with hw
  -- `L n = n w` for every `n`
  have h2 : ∀ n : Herm2 C, L n = act n w := by
    intro n
    set a := n.1; set b := n.2.1; set z := n.2.2
    set ε : ℝ := |a| + |b| + nf z + 1
    have hdet : det (n + ε • one) ≠ 0 := by
      rw [det_add_smul_one]
      have hz := nf_nonneg z
      have ha := le_abs_self a; have ha' := neg_abs_le a
      have hb := le_abs_self b; have hb' := neg_abs_le b
      have hd : det n + ε * tr n + ε ^ 2 = (a + ε) * (b + ε) - nf z := by
        simp only [det, tr]; ring
      rw [hd]
      have h1 : nf z + 1 ≤ a + ε := by simp only [ε]; linarith [abs_nonneg b]
      have h2 : nf z + 1 ≤ b + ε := by simp only [ε]; linarith [abs_nonneg a]
      nlinarith
    have e := h1 (n + ε • one)
    have e2 := congrArg (act (n + ε • one)) e
    rw [act_act_sharp, act_smul_right] at e2
    have e3 := smul_right_injective _ hdet e2
    simp only [map_add, map_smul, ← hw] at e3
    rw [act_add_left, act_smul_left, act_one] at e3
    exact add_right_cancel e3
  -- `w = 0`
  have hL : L = actAt w := LinearMap.ext h2
  have hw0 : w = 0 := by
    have e := h w w w
    rw [hL, shear_actAt_xxx] at e
    by_contra hne
    have hp := nsq_pos hne
    have hJ : J w ≠ 0 := fun h' => hne (J_eq_zero_iff.mp h')
    rcases smul_eq_zero.mp e with h' | h'
    · simp only [nsq] at hp; nlinarith
    · exact hJ h'
  rw [hL, hw0]
  refine LinearMap.ext fun n => ?_
  simp

end ProjectiveFaces.Parallel
