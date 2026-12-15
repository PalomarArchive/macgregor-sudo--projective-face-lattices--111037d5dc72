module

public import ProjectiveFaces.Parallel.Model

/-!
# Existence of the correction in model coordinates

Let `C` be a real composition algebra of dimension `d ≥ 2` and `P` a symmetric trilinear map
`C² × C² × C² → Herm₂(C)` such that `2 β(J(x), P(x, x, y))` is a quadratic form in `J(x)`
depending linearly on `y` (this is what differentiating `Q_B(B(x, x)) = 0` gives for the third
derivative of a graph whose Hessian stays of model type). Then `P + Λ_J(G) = 0` for a linear
`G : Herm₂(C) → C²` (`shear_exists`), unique by `shear_injective`.

The proof follows the paper's proof of the unique-correction lemma: the quadratic map `R`
representing the quadratic forms is orthogonal to the planes `Σ_n` (this uses `d ≥ 2`), hence
`R(n) = n♯ L(n)` by the syzygy `Division.linearSyzygy`; then `U = P - Λ_J(L)` satisfies
`U(x, x, x) = λ(x) J(x)`; `λ` is linear, shown here by comparing coefficients in the
scaling `(a, b) ↦ (a, s b)` (in place of the coprimality of `|x₁|²` and `|x₂|²`); and
`U = Λ_J(n ↦ n w)` for `λ(x) = 3⟨x, w⟩` by polarization.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Parallel

open CompositionAlgebra ProjectiveFaces.SpinBasic Module

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

/-- Expansion of a symmetric trilinear map on `a + s b`. -/
theorem cube_expand {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (T : M → M → M → N)
    (hadd : ∀ x x' y z, T (x + x') y z = T x y z + T x' y z)
    (hsmul : ∀ (r : ℝ) x y z, T (r • x) y z = r • T x y z)
    (h12 : ∀ x y z, T x y z = T y x z) (h23 : ∀ x y z, T x y z = T x z y) (a b : M) (s : ℝ) :
    T (a + s • b) (a + s • b) (a + s • b) =
      T a a a + (3 * s) • T a a b + (3 * s ^ 2) • T a b b + (s ^ 3) • T b b b := by
  have hadd2 : ∀ x y y' z, T x (y + y') z = T x y z + T x y' z := by
    intro x y y' z; rw [h12, hadd, h12 y, h12 y']
  have hadd3 : ∀ x y z z', T x y (z + z') = T x y z + T x y z' := by
    intro x y z z'; rw [h23, hadd2, h23 x z, h23 x z']
  have hsmul2 : ∀ (r : ℝ) x y z, T x (r • y) z = r • T x y z := by
    intro r x y z; rw [h12, hsmul, h12]
  have hsmul3 : ∀ (r : ℝ) x y z, T x y (r • z) = r • T x y z := by
    intro r x y z; rw [h23, hsmul2, h23]
  simp only [hadd, hadd2, hadd3, hsmul, hsmul2, hsmul3]
  have s1 : T a b a = T a a b := h23 a b a
  have s2 : T b a a = T a a b := by rw [h12, h23]
  have s3 : T b a b = T a b b := h12 b a b
  have s4 : T b b a = T a b b := by rw [h23, h12]
  rw [s1, s2, s3, s4]
  module

/-- **Existence in model coordinates.** If `P` is symmetric trilinear and
`2 β(J(x), P(x, x, y)) = S(J(x), J(x))(y)` for a bilinear map `S` with values in the dual of
`C²`, then `P + Λ_J(G) = 0` for some linear `G : Herm₂(C) → C²`. -/
theorem shear_exists (hC : 2 ≤ finrank ℝ C)
    (P : (C × C) →ₗ[ℝ] (C × C) →ₗ[ℝ] (C × C) →ₗ[ℝ] Herm2 C)
    (h12 : ∀ x y z, P x y z = P y x z) (h23 : ∀ x y z, P x y z = P x z y)
    (S : Herm2 C →ₗ[ℝ] Herm2 C →ₗ[ℝ] Dual ℝ (C × C))
    (hS : ∀ x y, 2 * beta (J x) (P x x y) = S (J x) (J x) y) :
    ∃ G : Herm2 C →ₗ[ℝ] C × C, ∀ x y z, P x y z + shear G x y z = 0 := by
  have := Symbol.nontrivial_of_two_le hC
  have : FiniteDimensional ℝ C := Module.finite_of_finrank_pos (R := ℝ) (by omega)
  have nsq_add : ∀ u v : C × C, nsq (u + v) = nsq u + 2 * ip2 u v + nsq v := by
    intro u v; unfold nsq; rw [ip2_add_left, ip2_add_right, ip2_add_right, ip2_symm v u]; ring
  have nsq_sub : ∀ u v : C × C, nsq (u - v) = nsq u - 2 * ip2 u v + nsq v := by
    intro u v
    have h := nsq_add u (-v)
    rw [← sub_eq_add_neg] at h
    rw [h, ip2_neg_right]
    unfold nsq
    rw [show -v = (-1 : ℝ) • v by simp, ip2_smul_left, ip2_smul_right]; ring
  /- Step 1: `S(n, n)` vanishes on `Σ_n` for every null `n = J(s)`. -/
  have hplane : ∀ s t : C × C, t ∈ plane (J s) → S (J s) (J s) t = 0 := by
    intro s t ht
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    obtain ⟨hd, htr⟩ := det_J_tr_J hs
    set n := J s with hn
    have key : ∀ u ∈ plane n, ∀ y, 2 * tr n * beta n (P u u y) = nsq u * S n n y := by
      intro u hu y
      have e := hS u y
      rw [J_of_mem_plane hd htr hu] at e
      simp only [beta_smul_left, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [nsq, beta_zero_right]
      have hc : nsq u / tr n ≠ 0 := div_ne_zero (nsq_pos hu0).ne' htr.ne'
      have e' : 2 * beta n (P u u y) = nsq u / tr n * S n n y := by
        apply mul_left_cancel₀ hc
        linear_combination e
      have : tr n * (nsq u / tr n) = nsq u := mul_div_cancel₀ _ htr.ne'
      linear_combination tr n * e' + S n n y * this
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    obtain ⟨x, hx0, hξ, r, hr, hJx⟩ := Symbol.exists_ker_mem_plane hC (ip2Dual t) hs
    rw [ip2Dual_apply] at hξ
    have hx : x ∈ plane n := (mem_plane_iff hd htr x).mpr ⟨r, hr.le, hJx⟩
    have k1 := key (x + t) (add_mem hx ht) x
    have k2 := key (x - t) (sub_mem hx ht) x
    have k3 := key x hx t
    have e1 : P (x + t) (x + t) x = P x x x + P x t x + P t x x + P t t x := by
      simp only [map_add, LinearMap.add_apply]; abel
    have e2 : P (x - t) (x - t) x = P x x x - P x t x - P t x x + P t t x := by
      simp only [map_sub, LinearMap.sub_apply]; abel
    have s1 : P x t x = P x x t := h23 x t x
    have s2 : P t x x = P x x t := by rw [h12, h23]
    rw [e1, s1, s2, nsq_add, hξ] at k1
    rw [e2, s1, s2, nsq_sub, hξ] at k2
    simp only [beta_add_right, beta_sub_right] at k1 k2
    have h8 : 8 * (tr n * beta n (P x x t)) = 0 := by linear_combination k1 - k2
    have hb : beta n (P x x t) = 0 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp h8).resolve_left (by norm_num)) with h | h
      · exact absurd h htr.ne'
      · exact h
    rw [hb, mul_zero] at k3
    exact (mul_eq_zero.mp k3.symm).resolve_left (nsq_pos hx0).ne'
  /- Step 2: the quadratic map `R` with `⟨y, R(n)⟩ = S(n, n)(y)` satisfies `J(s) R(J(s)) = 0`. -/
  let Rb : LinearMap.BilinMap ℝ (Herm2 C) (C × C) :=
    S.compr₂ (ip2Equiv (C := C)).symm.toLinearMap
  have hRb : ∀ n m y, ip2 y (Rb n m) = S n m y := by
    intro n m y
    simp only [Rb, LinearMap.compr₂_apply, LinearEquiv.coe_coe, ip2_ip2Equiv_symm]
  let R := LinearMap.BilinMap.toQuadraticMap Rb
  have hR : ∀ s, act (J s) (R (J s)) = 0 := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    obtain ⟨hd, htr⟩ := det_J_tr_J hs
    apply eq_of_ip2_eq
    intro u
    rw [act_symm, ip2_symm, ip2_zero_left]
    simp only [R, LinearMap.BilinMap.toQuadraticMap_apply, hRb]
    apply hplane
    rw [← range_eq_plane hd htr]
    exact ⟨u, rfl⟩
  obtain ⟨τ, hτ⟩ := Division.linearSyzygy R hR
  /- Step 3: `U = P - Λ_J(τ)` satisfies `β(J(x), U(x, x, y)) = 0`. -/
  let U : C × C → C × C → C × C → Herm2 C := fun x y z => P x y z - shear τ x y z
  have hUdef : ∀ x y z, U x y z = P x y z - shear τ x y z := fun _ _ _ => rfl
  clear_value U
  have Uadd : ∀ x x' y z, U (x + x') y z = U x y z + U x' y z := by
    intro x x' y z; simp only [hUdef, map_add, LinearMap.add_apply, shear_add_left]; abel
  have Usmul : ∀ (r : ℝ) x y z, U (r • x) y z = r • U x y z := by
    intro r x y z
    simp only [hUdef, map_smul, LinearMap.smul_apply, shear_smul_left, smul_sub]
  have U12 : ∀ x y z, U x y z = U y x z := by
    intro x y z; rw [hUdef, hUdef, h12, shear_swap12]
  have U23 : ∀ x y z, U x y z = U x z y := by
    intro x y z; rw [hUdef, hUdef, h23, shear_swap23]
  have Uadd2 : ∀ x y y' z, U x (y + y') z = U x y z + U x y' z := by
    intro x y y' z; rw [U12, Uadd, U12 y, U12 y']
  have Usmul2 : ∀ (r : ℝ) x y z, U x (r • y) z = r • U x y z := by
    intro r x y z; rw [U12, Usmul, U12]
  have Uadd3 : ∀ x y z z', U x y (z + z') = U x y z + U x y z' := by
    intro x y z z'; rw [U23, Uadd2, U23 x z, U23 x z']
  have Usmul3 : ∀ (r : ℝ) x y z, U x y (r • z) = r • U x y z := by
    intro r x y z; rw [U23, Usmul2, U23]
  have Uzero1 : ∀ y z, U 0 y z = 0 := by
    intro y z; have := Usmul 0 0 y z; simpa using this
  have Uzero2 : ∀ x z, U x 0 z = 0 := by intro x z; rw [U12, Uzero1]
  have Uzero3 : ∀ x y, U x y 0 = 0 := by intro x y; rw [U23, Uzero2]
  have hU : ∀ x y, beta (J x) (U x x y) = 0 := by
    intro x y
    have e1 := hS x y
    have e2 := two_beta_shear τ x y
    have e3 := hRb (J x) (J x) y
    have e4 : R (J x) = Rb (J x) (J x) := rfl
    rw [← e4, hτ] at e3
    rw [hUdef, beta_sub_right]
    linear_combination e1 / 2 - e2 / 2 - e3 / 2
  /- Step 4: `β(J(x, z), U(x, x, x)) = 0`, hence `U(x, x, x) ∈ ℝ J(x)`. -/
  have hJp : ∀ x z, beta (Jpair x z) (U x x x) = 0 := by
    intro x z
    have key : ∀ t : ℝ, beta (J (x + t • z)) (U (x + t • z) (x + t • z) x) = 0 :=
      fun t => hU (x + t • z) x
    have hxzx : beta (J x) (U x z x) = 0 := by rw [U23]; exact hU x z
    have hzxx : beta (J x) (U z x x) = 0 := by rw [U12, U23]; exact hU x z
    have h0 := hU x x
    have := coeff_one_eq_zero
      (beta (J x) (U x z x) + beta (J x) (U z x x) + 2 * beta (Jpair x z) (U x x x))
      (beta (J x) (U z z x) + 2 * beta (Jpair x z) (U x z x) +
        2 * beta (Jpair x z) (U z x x) + beta (J z) (U x x x))
      (2 * beta (Jpair x z) (U z z x) + beta (J z) (U x z x) + beta (J z) (U z x x))
      (beta (J z) (U z z x)) (fun t => by
        have e := key t
        simp only [J_add, J_smul, Jpair_smul_right, Uadd, Uadd2, Usmul, Usmul2, beta_add_left,
          beta_add_right, beta_smul_left, beta_smul_right] at e
        linear_combination e - h0)
    rw [hxzx, hzxx] at this
    linarith
  have hcx : ∀ x : C × C, x ≠ 0 → ∃ c : ℝ, U x x x = c • J x := by
    intro x hx
    exact (beta_Jpair_eq_zero_iff hx (U x x x)).mp (fun t => by rw [beta_symm]; exact hJp x t)
  /- Step 5: the multiplier is linear. -/
  have hcross : ∀ x : C × C, (U x x x).1 * nf x.2 = (U x x x).2.1 * nf x.1 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Uzero1]
    obtain ⟨c, hc⟩ := hcx x hx
    rw [hc]
    simp only [J, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  let ι1 : C → C × C := fun a => (a, 0)
  let ι2 : C → C × C := fun b => (0, b)
  have hcoef : ∀ a b : C,
      (U (ι1 a) (ι1 a) (ι2 b)).1 * nf b * 3 = (U (ι2 b) (ι2 b) (ι2 b)).2.1 * nf a ∧
      (U (ι1 a) (ι1 a) (ι1 a)).1 * nf b = 3 * (U (ι1 a) (ι2 b) (ι2 b)).2.1 * nf a ∧
      (U (ι1 a) (ι2 b) (ι2 b)).1 * nf b = 0 ∧ (U (ι2 b) (ι2 b) (ι2 b)).1 * nf b = 0 := by
    intro a b
    have hpoly := fun s : ℝ => hcross (ι1 a + s • ι2 b)
    have hc := coeffs_eq_zero_five
      ![-(U (ι1 a) (ι1 a) (ι1 a)).2.1 * nf a,
        -3 * (U (ι1 a) (ι1 a) (ι2 b)).2.1 * nf a,
        (U (ι1 a) (ι1 a) (ι1 a)).1 * nf b - 3 * (U (ι1 a) (ι2 b) (ι2 b)).2.1 * nf a,
        3 * (U (ι1 a) (ι1 a) (ι2 b)).1 * nf b - (U (ι2 b) (ι2 b) (ι2 b)).2.1 * nf a,
        3 * (U (ι1 a) (ι2 b) (ι2 b)).1 * nf b,
        (U (ι2 b) (ι2 b) (ι2 b)).1 * nf b] (fun s => by
        have e := hpoly s
        have hfst : (ι1 a + s • ι2 b).1 = a := by simp [ι1, ι2]
        have hsnd : (ι1 a + s • ι2 b).2 = s • b := by simp [ι1, ι2]
        rw [cube_expand U Uadd Usmul U12 U23, hfst, hsnd, nf_smul] at e
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination e)
    have c2 := hc 2; have c3 := hc 3; have c4 := hc 4; have c5 := hc 5
    simp only [Matrix.cons_val] at c2 c3 c4 c5
    refine ⟨by linear_combination c3, by linear_combination c2, by linear_combination c4 / 3,
      c5⟩
  have hnf1 : nf (1 : C) = 1 := nf_one
  have hι1add : ∀ a a', ι1 (a + a') = ι1 a + ι1 a' := by intro a a'; simp [ι1]
  have hι2add : ∀ b b', ι2 (b + b') = ι2 b + ι2 b' := by intro b b'; simp [ι2]
  have hι1smul : ∀ (r : ℝ) a, ι1 (r • a) = r • ι1 a := by intro r a; simp [ι1]
  have hι2smul : ∀ (r : ℝ) b, ι2 (r • b) = r • ι2 b := by intro r b; simp [ι2]
  have hι1zero : ι1 0 = 0 := rfl
  have hι2zero : ι2 0 = 0 := rfl
  have hsplit : ∀ x : C × C, x = ι1 x.1 + (1 : ℝ) • ι2 x.2 := by
    intro x; simp [ι1, ι2]
  -- the linear multiplier
  let ℓ : (C × C) →ₗ[ℝ] ℝ :=
    { toFun := fun x => 3 * (U (ι1 x.1) (ι2 1) (ι2 1)).2.1 + 3 * (U (ι1 1) (ι1 1) (ι2 x.2)).1
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, hι1add, hι2add, Uadd, Uadd3, Prod.fst_add,
          Prod.snd_add]
        ring
      map_smul' := fun r x => by
        simp only [Prod.smul_fst, Prod.smul_snd, hι1smul, hι2smul, Usmul, Usmul3,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring }
  have hℓ : ∀ x : C × C, ℓ x =
      3 * (U (ι1 x.1) (ι2 1) (ι2 1)).2.1 + 3 * (U (ι1 1) (ι1 1) (ι2 x.2)).1 := fun _ => rfl
  -- `B₁(a, b) = B₁(1, b) |a|²`
  have hB1 : ∀ a b : C, (U (ι1 a) (ι1 a) (ι2 b)).1 = (U (ι1 1) (ι1 1) (ι2 b)).1 * nf a := by
    intro a b
    rcases eq_or_ne b 0 with rfl | hb
    · rw [hι2zero, Uzero3, Uzero3]; simp
    have e1 := (hcoef a b).1
    have e2 := (hcoef 1 b).1
    rw [hnf1, mul_one] at e2
    have hb' := (nf_pos hb).ne'
    apply mul_right_cancel₀ hb'
    have : (U (ι1 a) (ι1 a) (ι2 b)).1 * nf b * 3 =
        (U (ι1 1) (ι1 1) (ι2 b)).1 * nf b * 3 * nf a := by rw [e1, ← e2]
    linear_combination this / 3
  have hC1 : ∀ a b : C, (U (ι1 a) (ι2 b) (ι2 b)).1 = 0 := by
    intro a b
    rcases eq_or_ne b 0 with rfl | hb
    · rw [hι2zero, Uzero3]; simp
    exact (mul_eq_zero.mp (hcoef a b).2.2.1).resolve_right (nf_pos hb).ne'
  have hD1 : ∀ b : C, (U (ι2 b) (ι2 b) (ι2 b)).1 = 0 := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb
    · rw [hι2zero, Uzero3]; simp
    exact (mul_eq_zero.mp (hcoef 0 b).2.2.2).resolve_right (nf_pos hb).ne'
  have hA1 : ∀ a : C, (U (ι1 a) (ι1 a) (ι1 a)).1 = 3 * (U (ι1 a) (ι2 1) (ι2 1)).2.1 * nf a := by
    intro a
    have := (hcoef a 1).2.1
    rwa [hnf1, mul_one] at this
  have hF : ∀ x : C × C, (U x x x).1 = ℓ x * nf x.1 := by
    intro x
    have e := congrArg (fun v => (U v v v).1) (hsplit x)
    rw [e, cube_expand U Uadd Usmul U12 U23]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hA1, hB1 x.1 x.2, hC1, hD1, hℓ]
    ring
  have hG : ∀ x : C × C, (U x x x).2.1 = ℓ x * nf x.2 := by
    intro x
    rcases eq_or_ne x.1 0 with ha | ha
    · have hx : x = ι2 x.2 := by ext <;> simp [ι2, ha]
      have e2 := (hcoef 1 x.2).1
      rw [hnf1, mul_one] at e2
      rw [hℓ, ha, hι1zero, Uzero1]
      conv_lhs => rw [hx]
      simp only [Prod.snd_zero, Prod.fst_zero]
      linear_combination -e2
    · have hc := hcross x
      rw [hF] at hc
      have ha' := (nf_pos ha).ne'
      apply mul_right_cancel₀ ha'
      linear_combination -hc
  have hUxxx : ∀ x : C × C, U x x x = ℓ x • J x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Uzero1]
    obtain ⟨c, hc⟩ := hcx x hx
    have h1 := hF x
    have h2 := hG x
    rw [hc] at h1 h2
    simp only [J, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have hpos : 0 < nf x.1 + nf x.2 := nsq_pos hx
    have hcl : c = ℓ x := by
      have : (c - ℓ x) * (nf x.1 + nf x.2) = 0 := by linear_combination h1 + h2
      have := (mul_eq_zero.mp this).resolve_right hpos.ne'
      linarith
    rw [hc, hcl]
  /- Step 6: `U = Λ_J(n ↦ n w)` with `ℓ(x) = 3 ⟨x, w⟩`. -/
  set w : C × C := (1 / 3 : ℝ) • (ip2Equiv (C := C)).symm ℓ with hw
  have hlw : ∀ x, ℓ x = 3 * ip2 x w := by
    intro x
    rw [hw, ip2_smul_right, ip2_ip2Equiv_symm]; ring
  have hV := trilinear_eq_zero (fun x y z => U x y z - shear (actAt w) x y z)
    (fun x x' y z => by simp only [Uadd, shear_add_left]; abel)
    (fun r x y z => by simp only [Usmul, shear_smul_left, smul_sub])
    (fun x y z => by simp only [U12 x y z, shear_swap12 _ x y z])
    (fun x y z => by simp only [U23 x y z, shear_swap23 _ x y z])
    (fun x => by simp only [hUxxx, shear_actAt_xxx, hlw, sub_self])
  refine ⟨-(τ + actAt w), fun x y z => ?_⟩
  have e := hV x y z
  rw [shear_neg_map, shear_add_map, ← sub_eq_add_neg]
  rw [hUdef] at e
  rw [← sub_sub, e]

end ProjectiveFaces.Parallel
