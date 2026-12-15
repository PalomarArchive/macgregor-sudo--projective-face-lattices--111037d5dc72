module

public import ProjectiveFaces.Reverse.Basic

/-!
# Affine copies of the order-three models: the family of supports

Keep the affine isomorphism `f, g` of `K ⊆ ℝ^N` (full affine hull) with `S₃(D)` and an interior
point `c`. For a trace-one idempotent `R` the affine function `x ↦ ⟨f x, R⟩ / ⟨f c, R⟩` is a
normalized supporting functional vanishing at the two other idempotents of a frame through `R`;
conversely every member of the family `E` is of this form (`ModelFaces.support_eq`). So `E` is the
image of the idempotents under the smooth map `Ψ`, with a smooth left inverse built from a linear
left inverse of `R ↦ ⟨f ·, R⟩` and the pivot inverse, which is invariant under positive scaling.
Two distinct extreme points share the support of the idempotent orthogonal to both
(`ModelFaces.join`).

Reference: the paper's converse part of Theorem 6.1, with Lemma 2.7(i)–(iii).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Reverse

open ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.Spectral
    ProjectiveFaces.AnalyticContinuation
  ProjectiveFaces.Atlas ProjectiveFaces.ModelFaces ProjectiveFaces.SupportBase Set

open scoped Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false

variable {d N : ℕ}

/-- The `i`-th standard basis vector, in the form used by `LinearMap.pi_apply_eq_sum_univ`. -/
def ub (i : Fin N) : U N := fun j => if i = j then 1 else 0

/-- A trace-one idempotent `R` has two distinct trace-one idempotents orthogonal to it. -/
theorem two_zeros (h : Allowed 3 d) {R : Mat 3} (hR : R ∈ Idem 3 d) :
    ∃ P ∈ Idem 3 d, ∃ Q ∈ Idem 3 d, P ≠ Q ∧ hinner P R = 0 ∧ hinner Q R = 0 := by
  have pkg := allowedPackage h
  obtain ⟨t, P, hP, hRe⟩ := pkg.spectral R hR.1
  have ht : ∀ j, hinner R (P j) = t j := fun j => by
    have := hP.hinner_sum_eq t j; rwa [← hRe] at this
  have ht' : ∀ j, hinner (P j) R = t j := fun j => by rw [hinner_comm]; exact ht j
  have hnn : ∀ j, 0 ≤ t j := fun j => by
    rw [← ht]; exact hinner_nonneg_st h (hP.1 j) (pkg.idem_subset_st hR)
  have hsum : ∑ i, t i = 1 := by
    have := hP.htr_sum_eq t; rw [← hRe, hR.2.2] at this; exact this.symm
  have hRR : hinner R R = 1 := by
    have := (idemExposed h hR).1 R hR
    rw [sub_self, (hinner_self_eq_zero (A := (0 : Mat 3))).2 rfl] at this
    linarith
  have hsq : ∑ i, t i * t i = 1 := by
    have := hinner_sum_left Finset.univ t P R
    rw [← hRe, hRR] at this
    rw [this]; exact Finset.sum_congr rfl fun i _ => by rw [ht']
  have hne : ∀ i j, i ≠ j → P i ≠ P j := fun i j hij hPij => by
    have h1 := hP.hinner_eq i j
    have h2 := hP.hinner_eq j j
    simp only [hij, ite_false] at h1; simp only [ite_true] at h2
    rw [hPij] at h1; linarith
  rw [Fin.sum_univ_three] at hsum hsq
  have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2
  have hab : t 0 * t 1 = 0 := by nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2]
  have hbc : t 1 * t 2 = 0 := by nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2]
  have hac : t 0 * t 2 = 0 := by nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2]
  rcases mul_eq_zero.1 hab with ha | hb
  · rcases mul_eq_zero.1 hbc with hb | hc
    · exact ⟨P 0, hP.1 0, P 1, hP.1 1, hne 0 1 (by decide), by rw [ht', ha], by rw [ht', hb]⟩
    · exact ⟨P 0, hP.1 0, P 2, hP.1 2, hne 0 2 (by decide), by rw [ht', ha], by rw [ht', hc]⟩
  · rcases mul_eq_zero.1 hac with ha | hc
    · exact ⟨P 0, hP.1 0, P 1, hP.1 1, hne 0 1 (by decide), by rw [ht', ha], by rw [ht', hb]⟩
    · exact ⟨P 1, hP.1 1, P 2, hP.1 2, hne 1 2 (by decide), by rw [ht', hb], by rw [ht', hc]⟩

variable {K : Set (U N)}

namespace Pres

variable (Pf : Pres d N K)
include Pf

/-- `R ↦` the coefficients of the affine function `x ↦ ⟨f x, R⟩` on `ℝ^N`. -/
def Λ : Mat 3 →ₗ[ℝ] ℝ × U N :=
  LinearMap.prod ((hinnerBil 3) (Pf.f 0))
    (LinearMap.pi fun i => (hinnerBil 3) (Pf.f.linear (ub i)))

theorem affEval_Λ (R : Mat 3) (x : U N) : affEval (Pf.Λ R) x = hinner (Pf.f x) R := by
  have hx : Pf.f x = Pf.f.linear x + Pf.f 0 := by
    have := congrFun Pf.f.decomp x; simpa using this
  have hlin : hinner (Pf.f.linear x) R = ∑ i, x i * hinner (Pf.f.linear (ub i)) R :=
    LinearMap.pi_apply_eq_sum_univ ((hinnerBil 3).flip R ∘ₗ Pf.f.linear) x
  rw [hx, hinner_add_left', hlin, affEval]
  simp only [Λ, LinearMap.prod_apply]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The normalized support attached to `R`: `x ↦ ⟨f x, R⟩ / ⟨f c, R⟩`. -/
def Ψ (c : U N) (R : Mat 3) : ℝ × U N := (affEval (Pf.Λ R) c)⁻¹ • Pf.Λ R

theorem affEval_Ψ (c : U N) (R : Mat 3) (x : U N) :
    affEval (Pf.Ψ c R) x = hinner (Pf.f x) R / hinner (Pf.f c) R := by
  rw [Ψ, affEval_smul_left, affEval_Λ, affEval_Λ, div_eq_inv_mul]

theorem idem_ne_zero {R : Mat 3} (hR : R ∈ Idem 3 d) : R ≠ 0 := by
  rintro rfl
  have := hR.2.2
  simp [htr] at this

/-- The denominator is positive at an interior point. -/
theorem den_pos (h : Allowed 3 d) {c : U N} (hc : c ∈ interior K) {R : Mat 3}
    (hR : R ∈ Idem 3 d) : 0 < hinner (Pf.f c) R := by
  have pkg := allowedPackage h
  rw [← affEval_Λ]
  refine pos_of_interior (fun x hx => ?_) hc ⟨Pf.g R, Pf.hg (pkg.idem_subset_st hR), ?_⟩
  · rw [affEval_Λ]; exact hinner_nonneg_st h hR (Pf.hf hx)
  · rw [affEval_Λ, Pf.hfg R (pkg.idem_subset_st hR)]
    exact (hinner_self_pos (idem_ne_zero Pf hR)).ne'

/-- The family of supports is the image of the trace-one idempotents under `Ψ`. -/
theorem family_eq (h : Allowed 3 d) (hfull : affineSpan ℝ K = ⊤) {c : U N}
    (hc : c ∈ interior K) : supportFamily K c = Pf.Ψ c '' Idem 3 d := by
  have pkg := allowedPackage h
  have hcK : c ∈ K := interior_subset hc
  ext e
  constructor
  · rintro ⟨hnn, hc1, p, hp, q, hq, hpq, hp0, hq0⟩
    -- the linear functional on Hermitian matrices
    let ℓ : Module.Dual ℝ (hermSub 3 d) :=
      (affEval e (Pf.g 0) • htrL 3 + (linForm e) ∘ₗ Pf.g.linear) ∘ₗ (hermSub 3 d).subtype
    have hℓ : ∀ A : hermSub 3 d, htr (A : Mat 3) = 1 → ℓ A = affEval e (Pf.g A) := by
      intro A hA
      simp only [ℓ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.add_apply, LinearMap.smul_apply, htrL_apply, hA, smul_eq_mul, mul_one,
        linForm_apply]
      have : Pf.g (A : Mat 3) = Pf.g.linear A + Pf.g 0 := by
        have := congrFun Pf.g.decomp (A : Mat 3); simpa using this
      rw [this, add_comm (Pf.g.linear A), affEval_add_vec]
    let cH : hermSub 3 d := ⟨Pf.f c, (Pf.hf hcK).1.1⟩
    have hsupp : ℓ ∈ suppE cH := by
      refine ⟨⟨fun A hA => ?_, ?_⟩, ?_⟩
      · rw [hℓ A hA.2]; exact hnn _ (Pf.hg hA)
      · rw [hℓ cH (Pf.hf hcK).2]; show affEval e (Pf.g (Pf.f c)) = 1
        rw [Pf.hgf c hcK]; exact hc1
      · have hP := Pf.ext_eq h hfull ▸ hp
        have hQ := Pf.ext_eq h hfull ▸ hq
        have hPI : Pf.f p ∈ Idem 3 d := by
          obtain ⟨P, hP, rfl⟩ := hP; rw [Pf.hfg P (pkg.idem_subset_st hP)]; exact hP
        have hQI : Pf.f q ∈ Idem 3 d := by
          obtain ⟨Q, hQ, rfl⟩ := hQ; rw [Pf.hfg Q (pkg.idem_subset_st hQ)]; exact hQ
        refine ⟨⟨Pf.f p, hPI.1⟩, ⟨hPI, ?_⟩, ⟨Pf.f q, hQI.1⟩, ⟨hQI, ?_⟩, ?_⟩
        · rw [hℓ _ hPI.2.2]; show affEval e (Pf.g (Pf.f p)) = 0; rw [Pf.gf_all hfull]; exact hp0
        · rw [hℓ _ hQI.2.2]; show affEval e (Pf.g (Pf.f q)) = 0; rw [Pf.gf_all hfull]; exact hq0
        · intro hEq
          apply hpq
          have := congrArg (fun A : hermSub 3 d => Pf.g (A : Mat 3)) hEq
          simpa [Pf.gf_all hfull] using this
    obtain ⟨R, hR, hrep⟩ := support_eq h (c := cH) (Pf.hf hcK) hsupp
    refine ⟨R, hR, affEval_ext fun x => ?_⟩
    rw [affEval_Ψ]
    obtain ⟨hxH, hx1⟩ := Pf.f_herm hfull x
    have := hrep ⟨Pf.f x, hxH⟩
    rw [hℓ _ hx1] at this
    simp only [Pf.gf_all hfull] at this
    rw [← this]
  · rintro ⟨R, hR, rfl⟩
    have hden := Pf.den_pos h hc hR
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rw [affEval_Ψ]; exact div_nonneg (hinner_nonneg_st h hR (Pf.hf hx)) hden.le
    · rw [affEval_Ψ]; exact div_self hden.ne'
    · obtain ⟨P, hP, Q, hQ, hPQ, hP0, hQ0⟩ := two_zeros h hR
      have hext := Pf.ext_eq h hfull
      refine ⟨Pf.g P, hext ▸ mem_image_of_mem _ hP, Pf.g Q, hext ▸ mem_image_of_mem _ hQ,
        fun hEq => hPQ ?_, ?_, ?_⟩
      · have := congrArg Pf.f hEq
        rwa [Pf.hfg P (pkg.idem_subset_st hP), Pf.hfg Q (pkg.idem_subset_st hQ)] at this
      · rw [affEval_Ψ, Pf.hfg P (pkg.idem_subset_st hP), hP0, zero_div]
      · rw [affEval_Ψ, Pf.hfg Q (pkg.idem_subset_st hQ), hQ0, zero_div]

/-- `Λ` is injective on the Hermitian matrices. -/
theorem ker_Λ (h : Allowed 3 d) :
    LinearMap.ker (Pf.Λ ∘ₗ (hermSub 3 d).subtype) = ⊥ := by
  have pkg := allowedPackage h
  rw [LinearMap.ker_eq_bot']
  intro R hR
  have h0 : ∀ x, hinner (Pf.f x) (R : Mat 3) = 0 := fun x => by
    rw [← affEval_Λ]
    have : Pf.Λ (R : Mat 3) = 0 := hR
    rw [this]; simp [affEval]
  have hI : Idem 3 d ∩ univ ⊆ LinearMap.ker ((hinnerBil 3).flip (R : Mat 3)) := by
    rintro A ⟨hA, -⟩
    show hinner A (R : Mat 3) = 0
    rw [← Pf.hfg A (pkg.idem_subset_st hA)]; exact h0 _
  have hne : (Idem 3 d ∩ univ).Nonempty := by
    obtain ⟨-, -, -, -, hk⟩ := Atlas.pivotAtlas h
    have : pivotParam (d := d) (0 : Fin 3) 0 ∈ chart 3 d 0 := (hk 0).2.1 ▸ mem_range_self _
    exact ⟨_, this.1, mem_univ _⟩
  have hspan := Submodule.span_le.2 hI
  rw [Atlas.openSpan h isOpen_univ hne] at hspan
  have hRR : hinner (R : Mat 3) (R : Mat 3) = 0 := hspan R.2
  exact Subtype.ext (hinner_self_eq_zero.1 hRR)

/-- A linear left inverse of `Λ` on the Hermitian matrices. -/
def Λinv (h : Allowed 3 d) : (ℝ × U N) →ₗ[ℝ] Mat 3 :=
  (hermSub 3 d).subtype ∘ₗ
    Classical.choose (LinearMap.exists_leftInverse_of_injective _ (Pf.ker_Λ h))

theorem Λinv_Λ (h : Allowed 3 d) {R : Mat 3} (hR : R ∈ Herm 3 d) : Pf.Λinv h (Pf.Λ R) = R := by
  have := congrArg (fun φ => φ (⟨R, hR⟩ : hermSub 3 d))
    (Classical.choose_spec (LinearMap.exists_leftInverse_of_injective _ (Pf.ker_Λ h)))
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.id_apply] at this
  simp only [Λinv, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, this]

end Pres

/-- The pivot inverse is unchanged by a nonzero scaling. -/
theorem pivotInv_smul (k : Fin 3) {t : ℝ} (ht : t ≠ 0) (x : Mat 3) :
    pivotInv (d := d) k (t • x) = pivotInv k x := by
  funext j
  simp only [pivotInv, Matrix.smul_apply, Prod.smul_fst, QuaternionAlgebra.re_smul, smul_eq_mul]
  rw [mul_inv, smul_smul]
  have e : ∀ a : ℝ, t⁻¹ * a * t = a := fun a => by
    rw [mul_comm t⁻¹ a, mul_assoc, inv_mul_cancel₀ ht, mul_one]
  rw [e]

namespace Pres

variable (Pf : Pres d N K)
include Pf

/-- The family of supports is an embedded `C^j` submanifold of dimension `2d`. -/
theorem embedded_family (h : Allowed 3 d) (hfull : affineSpan ℝ K = ⊤) {c : U N}
    (hc : c ∈ interior K) (j : WithTop ℕ∞) (hj : 1 ≤ j) :
    Embedded j (supportFamily K c) (2 * d) := by
  obtain ⟨-, -, -, hcov, hk⟩ := Atlas.pivotAtlas h
  have pkg := allowedPackage h
  rw [Pf.family_eq h hfull hc]
  rintro p ⟨P, hP, rfl⟩
  rw [hcov] at hP
  obtain ⟨k, hPk⟩ := mem_iUnion.1 hP
  obtain ⟨hfin, hrange, -, hpp, hinv, hleft⟩ := hk k
  rw [← hrange] at hPk
  obtain ⟨s, rfl⟩ := hPk
  have hmem : ∀ t : Param 3 d k, pivotParam k t ∈ Idem 3 d := fun t => by
    have : pivotParam k t ∈ chart 3 d k := hrange ▸ mem_range_self t
    exact this.1
  have hfin' : Module.finrank ℝ (Param 3 d k) = 2 * d := by rw [hfin]
  have hden : ∀ R ∈ Idem 3 d, affEval (Pf.Λ R) c ≠ 0 := fun R hR => by
    rw [affEval_Λ]; exact (Pf.den_pos h hc hR).ne'
  -- `Λinv (Ψ R) = den⁻¹ • R`
  have hinvΨ : ∀ R ∈ Idem 3 d, Pf.Λinv h (Pf.Ψ c R) = (affEval (Pf.Λ R) c)⁻¹ • R :=
    fun R hR => by rw [Ψ, map_smul, Pf.Λinv_Λ h hR.1]
  let Λc : Mat 3 →L[ℝ] ℝ × U N := LinearMap.toContinuousLinearMap Pf.Λ
  let Λic : (ℝ × U N) →L[ℝ] Mat 3 := LinearMap.toContinuousLinearMap (Pf.Λinv h)
  have hΛ : ContDiff ℝ j fun t : Param 3 d k => Pf.Λ (pivotParam k t) :=
    Λc.contDiff.comp (hpp j)
  have hφ : ContDiff ℝ j fun t : Param 3 d k => Pf.Ψ c (pivotParam k t) := by
    have hd : ContDiff ℝ j fun t : Param 3 d k => affEval (Pf.Λ (pivotParam k t)) c :=
      (evalAt c).contDiff.comp hΛ
    exact (hd.inv fun t => hden _ (hmem t)).smul hΛ
  have hO : IsOpen ((fun e => Pf.Λinv h e) ⁻¹' {x : Mat 3 | 0 < (x k k).1.re}) :=
    (isOpen_pivotOpen k).preimage Λic.continuous
  have hposO : ∀ R ∈ Idem 3 d, 0 < (R k k).1.re →
      Pf.Ψ c R ∈ (fun e => Pf.Λinv h e) ⁻¹' {x : Mat 3 | 0 < (x k k).1.re} := by
    intro R hR hRk
    show 0 < (Pf.Λinv h (Pf.Ψ c R) k k).1.re
    rw [hinvΨ R hR]
    simp only [Matrix.smul_apply, Prod.smul_fst, QuaternionAlgebra.re_smul, smul_eq_mul]
    rw [affEval_Λ]
    exact mul_pos (inv_pos.2 (Pf.den_pos h hc hR)) hRk
  have := graphOfParam (X := ℝ × U N) (E := Param 3 d k) hj hfin' (M := Pf.Ψ c '' Idem 3 d)
    (O := (fun e => Pf.Λinv h e) ⁻¹' {x : Mat 3 | 0 < (x k k).1.re}) (V := univ)
    (φ := fun t => Pf.Ψ c (pivotParam k t))
    (ψ := fun e => pivotInv (d := d) k (Pf.Λinv h e)) isOpen_univ hO hφ.contDiffOn
    ((hinv j).comp Λic.contDiff.contDiffOn (fun x hx => hx))
    (fun t _ => hposO _ (hmem t) (by
      have : pivotParam k t ∈ chart 3 d k := hrange ▸ mem_range_self t
      exact this.2))
    (fun t _ => by
      show pivotInv k (Pf.Λinv h (Pf.Ψ c (pivotParam k t))) = t
      rw [hinvΨ _ (hmem t), pivotInv_smul k (inv_ne_zero (hden _ (hmem t))), hleft])
    (by
      ext x
      constructor
      · rintro ⟨⟨Q, hQ, rfl⟩, hQO⟩
        have hQO' : 0 < (Q k k).1.re := by
          have h1 : 0 < (Pf.Λinv h (Pf.Ψ c Q) k k).1.re := hQO
          rw [hinvΨ Q hQ] at h1
          simp only [Matrix.smul_apply, Prod.smul_fst, QuaternionAlgebra.re_smul,
            smul_eq_mul] at h1
          rw [affEval_Λ] at h1
          exact pos_of_mul_pos_right h1 (inv_pos.2 (Pf.den_pos h hc hQ)).le
        have : Q ∈ range (pivotParam (d := d) k) := hrange ▸ ⟨hQ, hQO'⟩
        obtain ⟨t, rfl⟩ := this
        exact ⟨t, mem_univ _, rfl⟩
      · rintro ⟨t, -, rfl⟩
        refine ⟨⟨pivotParam k t, hmem t, rfl⟩, hposO _ (hmem t) ?_⟩
        have : pivotParam k t ∈ chart 3 d k := hrange ▸ mem_range_self t
        exact this.2) (mem_univ s)
  exact this

/-- The family of supports is compact and connected. -/
theorem family_compact_connected (h : Allowed 3 d) (hfull : affineSpan ℝ K = ⊤) {c : U N}
    (hc : c ∈ interior K) :
    IsCompact (supportFamily K c) ∧ IsConnected (supportFamily K c) := by
  obtain ⟨hcpt, hconn, -⟩ := Atlas.pivotAtlas h
  rw [Pf.family_eq h hfull hc]
  have hcont : ContinuousOn (Pf.Ψ c) (Idem 3 d) := by
    let Λc : Mat 3 →L[ℝ] ℝ × U N := LinearMap.toContinuousLinearMap Pf.Λ
    have hΛ : Continuous fun R => Pf.Λ R := Λc.continuous
    have hd : Continuous fun R => affEval (Pf.Λ R) c := (evalAt c).continuous.comp hΛ
    exact (hd.continuousOn.inv₀ fun R hR => by
      rw [affEval_Λ]; exact (Pf.den_pos h hc hR).ne').smul hΛ.continuousOn
  exact ⟨hcpt.image_of_continuousOn hcont, hconn.image _ hcont⟩

/-- Every two distinct extreme points of `K` share a member of the family. -/
theorem shared (h : Allowed 3 d) (hfull : affineSpan ℝ K = ⊤) {c : U N}
    (hc : c ∈ interior K) {p q : U N} (hp : p ∈ extremePoints ℝ K)
    (hq : q ∈ extremePoints ℝ K) (hpq : p ≠ q) :
    ∃ ε ∈ supportFamily K c, affEval ε p = 0 ∧ affEval ε q = 0 := by
  have pkg := allowedPackage h
  have hext := Pf.ext_eq h hfull
  rw [hext] at hp hq
  obtain ⟨P, hP, rfl⟩ := hp
  obtain ⟨Q, hQ, rfl⟩ := hq
  have hPQ : P ≠ Q := fun hEq => hpq (by rw [hEq])
  obtain ⟨R, hR, hRP, hRQ, -⟩ := join h hP hQ hPQ
  refine ⟨Pf.Ψ c R, Pf.family_eq h hfull hc ▸ mem_image_of_mem _ hR, ?_, ?_⟩
  · rw [affEval_Ψ, Pf.hfg P (pkg.idem_subset_st hP), hinner_comm, hRP, zero_div]
  · rw [affEval_Ψ, Pf.hfg Q (pkg.idem_subset_st hQ), hinner_comm, hRQ, zero_div]

end Pres

end ProjectiveFaces.Reverse
