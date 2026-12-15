module

public import ProjectiveFaces.Herm.Basic
public import ProjectiveFaces.SpinBasic.Defs
public import ProjectiveFaces.Canonical.Local

/-!
# Two-by-two Hermitian matrices and the rank-one map `J(s) = s s*`

* `rankRay`: for `d = 1, 2, 4, 8` and a column `s` of two entries in `coef d`, the matrix
  `Jmap s = s s*` (entries `sᵢ s̄ⱼ`) is positive, `Jmap s ∈ PosCone 2 d`, and for
  `|s₀|² + |s₁|² = 1` it is a trace-one idempotent, `Jmap s ∈ Idem 2 d`. The supporting
  identities hold in all of `Coef`: `Jmap s` is Hermitian, `Jmap s ∘ Jmap s = |s|² Jmap s`
  (`jprod_Jmap_self`) and `htr (Jmap s) = |s|²`.
* `herm2Equiv`: for an embedding `e : CoefEmb D d` of a composition algebra, the real-linear
  equivalence of the two-by-two carrier `Herm2 D = ℝ × ℝ × D`, `(a, b, z) ↦ [[a, z̄], [z, b]]`,
  with `Herm 2 d`. It carries `J` to `Jmap` (`toMat2_J`: the `(1,0)` entry of `Jmap` is
  `s₁ s̄₀`, matching `J (x, y) = (|x|², |y|², y x̄)`), the trace `tr` to `htr`, the pairing to
  `a a' + b b' + 2⟨z, z'⟩`, and satisfies `A² = (tr A) A - (det A) I` (`mmul_toMat2_self`).

Reference: J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. 39 (2002), §3.4 (the
two-by-two octonionic Hermitian matrices, the projector `s s*` for a unit column, and the
identification of `Herm₂(𝕆)` with a spin factor).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Herm

open ProjectiveFacesTargets ProjectiveFaces.Scalar CompositionAlgebra
open scoped Quaternion

set_option linter.unusedSectionVars false

/-! ### Small algebra -/

theorem cmul_smul_cone_left (r : ℝ) (x : Coef) : cmul (r • cone) x = r • x := by
  rw [cmul_smul_left, cmul_one_left]

theorem cmul_smul_cone_right (r : ℝ) (x : Coef) : cmul x (r • cone) = r • x := by
  rw [cmul_smul_right, cmul_one_right]

theorem mmul_smul_left {n : ℕ} (r : ℝ) (A B : Mat n) : mmul (r • A) B = r • mmul A B := by
  funext i j; simp [mmul, cmul_smul_left, Finset.smul_sum]

theorem mmul_smul_right {n : ℕ} (r : ℝ) (A B : Mat n) : mmul A (r • B) = r • mmul A B := by
  funext i j; simp [mmul, cmul_smul_right, Finset.smul_sum]

theorem jprod_smul {n : ℕ} (r : ℝ) (A : Mat n) : jprod (r • A) (r • A) = (r ^ 2) • jprod A A := by
  simp only [jprod, mmul_smul_left, mmul_smul_right, smul_add, smul_smul]
  congr 1 <;> ring_nf

theorem jprod_self {n : ℕ} (A : Mat n) : jprod A A = mmul A A := by
  simp only [jprod, ← two_smul ℝ (mmul A A), smul_smul]; norm_num

theorem cip_cconj (x y : Coef) : cip (cconj x) (cconj y) = cip x y := by
  simp [cip_eq, cconj]

theorem coef_mono {d d' : ℕ} (h : d ≤ d') {x : Coef} (hx : x ∈ coef d) : x ∈ coef d' :=
  fun i hi => hx i (le_trans h hi)

/-! ### `Jmap s` -/

theorem Jmap_mem_herm {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) {s : Fin 2 → Coef}
    (hs : s ∈ Col 2 d) : Jmap s ∈ Herm 2 d := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact (subalgebra hd).2.2.1 _ (hs i) _ ((subalgebra hd).2.2.2 _ (hs j))
  · simp only [Jmap, cconj_cmul, cconj_cconj]

theorem htr_Jmap (s : Fin 2 → Coef) : htr (Jmap s) = csq (s 0) + csq (s 1) := by
  simp [htr, Jmap, Fin.sum_univ_two, re_cmul_cconj, csq]

/-- `Jmap s ∘ Jmap s = |s|² Jmap s` for every column `s` of two octonions. -/
theorem jprod_Jmap_self (s : Fin 2 → Coef) :
    jprod (Jmap s) (Jmap s) = (csq (s 0) + csq (s 1)) • Jmap s := by
  rw [jprod_self]
  have h00 : cmul (s 0) (cconj (s 0)) = csq (s 0) • cone := (cmul_cconj_self _).1
  have h11 : cmul (s 1) (cconj (s 1)) = csq (s 1) • cone := (cmul_cconj_self _).1
  have hc : cmul (s 1) (cconj (s 0)) = cconj (cmul (s 0) (cconj (s 1))) := by
    rw [cconj_cmul, cconj_cconj]
  have hc' : cmul (s 0) (cconj (s 1)) = cconj (cmul (s 1) (cconj (s 0))) := by
    rw [cconj_cmul, cconj_cconj]
  have hn : csq (cmul (s 0) (cconj (s 1))) = csq (s 0) * csq (s 1) := by
    rw [normMul, csq_cconj]
  have hn' : csq (cmul (s 1) (cconj (s 0))) = csq (s 1) * csq (s 0) := by
    rw [normMul, csq_cconj]
  have hx : cmul (cmul (s 0) (cconj (s 1))) (cmul (s 1) (cconj (s 0))) =
      (csq (s 0) * csq (s 1)) • cone := by rw [hc, (cmul_cconj_self _).1, hn]
  have hx' : cmul (cmul (s 1) (cconj (s 0))) (cmul (s 0) (cconj (s 1))) =
      (csq (s 1) * csq (s 0)) • cone := by rw [hc', (cmul_cconj_self _).1, hn']
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mmul, Jmap, Fin.sum_univ_two, Matrix.smul_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, h00, h11, hx, hx', cmul_smul_cone_left, cmul_smul_cone_right] <;> module

theorem quadForm_Jmap_nonneg {s ξ : Fin 2 → Coef} (hs : ∀ i, s i ∈ coef 4)
    (hξ : ∀ i, ξ i ∈ coef 4) : 0 ≤ quadForm (Jmap s) ξ := by
  have hs2 : ∀ i, (s i).2 = 0 := fun i => mem_coef_four.1 (hs i)
  have hξ2 : ∀ i, (ξ i).2 = 0 := fun i => mem_coef_four.1 (hξ i)
  set w : ℍ[ℝ] := star (s 0).1 * (ξ 0).1 + star (s 1).1 * (ξ 1).1 with hw
  have key : quadForm (Jmap s) ξ = (star w * w).re := by
    simp only [quadForm, Jmap, cmul, cconj, Fin.sum_univ_two, hs2, hξ2, star_zero, zero_mul,
      mul_zero, sub_zero, add_zero, neg_zero, Prod.fst_add, hw, star_add, star_mul, star_star]
    simp only [add_mul, mul_add, mul_assoc, QuaternionAlgebra.re_add]
    ring
  rw [key, Quaternion.star_mul_self]; simp [Quaternion.normSq_nonneg]

/-- **Rank-one rays** (paper, Section 2): for `d = 1, 2, 4, 8` and a column `s` with entries in
`coef d`, `s s*` is positive, and for `|s₀|² + |s₁|² = 1` it is a trace-one idempotent. -/
theorem rankRay {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) {s : Fin 2 → Coef}
    (hs : s ∈ Col 2 d) :
    Jmap s ∈ PosCone 2 d ∧ (csq (s 0) + csq (s 1) = 1 → Jmap s ∈ Idem 2 d) := by
  have hH := Jmap_mem_herm hd hs
  refine ⟨⟨hH, ?_⟩, fun h1 => ⟨hH, by rw [jprod_Jmap_self, h1, one_smul], by rw [htr_Jmap, h1]⟩⟩
  split_ifs with h8
  · -- the octonionic case: `s s*` is a Jordan square
    intro C _ h0 hsq _ hsmul
    set t := csq (s 0) + csq (s 1) with ht
    rcases (add_nonneg (csq_nonneg (s 0)) (csq_nonneg (s 1))).eq_or_lt with h | h
    · have hs0 : s 0 = 0 := csq_eq_zero_iff.1 (by linarith [csq_nonneg (s 0), csq_nonneg (s 1)])
      have hs1 : s 1 = 0 := csq_eq_zero_iff.1 (by linarith [csq_nonneg (s 0), csq_nonneg (s 1)])
      have : Jmap s = 0 := by
        funext i j; fin_cases i <;> fin_cases j <;> simp [Jmap, hs0, hs1, cmul_zero_left]
      rw [this]; exact h0
    · have hX := hsq ((Real.sqrt t)⁻¹ • Jmap s) ((hermSub 2 d).smul_mem _ hH)
      rw [jprod_smul, jprod_Jmap_self, ← ht, smul_smul, inv_pow, Real.sq_sqrt h.le,
        inv_mul_cancel₀ h.ne', one_smul] at hX
      exact hX
  · intro ξ hξ
    have h4 : d ≤ 4 := by omega
    exact quadForm_Jmap_nonneg (fun i => coef_mono h4 (hs i)) (fun i => coef_mono h4 (hξ i))

/-! ### The bridge to `Herm2 D` -/

section Bridge

variable {D : Type*} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D] {d : ℕ}

open ProjectiveFaces.SpinBasic

/-- The matrix `[[a, z̄], [z, b]]` of `(a, b, z) ∈ Herm2 D`, with entries in `coef d`. -/
def toMat2 (e : CoefEmb D d) : Herm2 D →ₗ[ℝ] Mat 2 where
  toFun m := !![m.1 • cone, e.toLin (cstar m.2.2); e.toLin m.2.2, m.2.1 • cone]
  map_add' m m' := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [add_smul, cstar_add]
  map_smul' r m := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [smul_smul, cstar_smul]

variable (e : CoefEmb D d)

@[simp] theorem toMat2_00 (m : Herm2 D) : toMat2 e m 0 0 = m.1 • cone := rfl
@[simp] theorem toMat2_01 (m : Herm2 D) : toMat2 e m 0 1 = e.toLin (cstar m.2.2) := rfl
@[simp] theorem toMat2_10 (m : Herm2 D) : toMat2 e m 1 0 = e.toLin m.2.2 := rfl
@[simp] theorem toMat2_11 (m : Herm2 D) : toMat2 e m 1 1 = m.2.1 • cone := rfl

theorem toMat2_mem (m : Herm2 D) : toMat2 e m ∈ Herm 2 d := by
  have hd : 1 ≤ d := by
    by_contra h
    have := e.one_mem 0 (by simp; omega); simp [coord] at this
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact smul_cone_mem_coef hd _
    · exact e.mem _
    · exact e.mem _
    · exact smul_cone_mem_coef hd _
  · fin_cases i <;> fin_cases j <;> simp [e.map_cstar, cconj_cconj] <;> ext <;> simp [cconj]

/-- The column of `coef d` entries of `s ∈ D × D`. -/
def colOf (s : D × D) : Fin 2 → Coef := ![e.toLin s.1, e.toLin s.2]

theorem colOf_mem (s : D × D) : colOf e s ∈ Col 2 d := by
  intro i; fin_cases i <;> simp [colOf, e.mem]

/-- `J` on `Herm2 D` corresponds to `Jmap`: `s s*` with `(1,0)` entry `s₁ s̄₀`. -/
theorem toMat2_J (s : D × D) : toMat2 e (J s) = Jmap (colOf e s) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Jmap, colOf, ← e.map_cstar, ← e.map_mul, mul_cstar_self, e.map_smul_one,
      cstar_mul, cstar_cstar]

theorem htr_toMat2 (m : Herm2 D) : htr (toMat2 e m) = tr m := by
  simp [htr, Fin.sum_univ_two, tr]

theorem hinner_toMat2 (m m' : Herm2 D) :
    hinner (toMat2 e m) (toMat2 e m') = m.1 * m'.1 + m.2.1 * m'.2.1 + 2 * ip m.2.2 m'.2.2 := by
  have hc : cip (e.toLin (cstar m.2.2)) (e.toLin (cstar m'.2.2)) = ip m.2.2 m'.2.2 := by
    rw [e.map_cstar, e.map_cstar, cip_cconj, e.map_ip]
  simp only [hinner_eq, Fin.sum_univ_two, toMat2_00, toMat2_01, toMat2_10, toMat2_11, hc,
    e.map_ip, cip_smul_left, cip_smul_right]
  simp [cip_eq]; ring

/-- Cayley–Hamilton for `Herm₂(D)`: `A² = (tr A) A - (det A) I`. -/
theorem mmul_toMat2_self (m : Herm2 D) :
    mmul (toMat2 e m) (toMat2 e m) = toMat2 e (tr m • m - det m • one) := by
  have h1 : cmul (e.toLin (cstar m.2.2)) (e.toLin m.2.2) = nf m.2.2 • cone := by
    rw [← e.map_mul, cstar_mul_self, e.map_smul_one]
  have h2 : cmul (e.toLin m.2.2) (e.toLin (cstar m.2.2)) = nf m.2.2 • cone := by
    rw [← e.map_mul, mul_cstar_self, e.map_smul_one]
  rw [map_sub, map_smul, map_smul]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mmul, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, toMat2_00,
      toMat2_01, toMat2_10, toMat2_11, cmul_smul_cone_left, cmul_smul_cone_right, h1, h2,
      Matrix.sub_apply, Matrix.smul_apply, one, cstar_zero, map_zero, tr, det,
      smul_zero, sub_zero] <;> module

/-- The real-linear equivalence `Herm2 D ≃ Herm 2 d`. -/
def herm2Equiv : Herm2 D ≃ₗ[ℝ] hermSub 2 d :=
  LinearEquiv.ofBijective ((toMat2 e).codRestrict (hermSub 2 d) (toMat2_mem e)) (by
    constructor
    · intro m m' h
      have h' := congrArg Subtype.val h
      have h00 := congrFun (congrFun h' 0) 0
      have h11 := congrFun (congrFun h' 1) 1
      have h10 := congrFun (congrFun h' 1) 0
      change m.1 • cone = m'.1 • cone at h00
      change m.2.1 • cone = m'.2.1 • cone at h11
      change e.toLin m.2.2 = e.toLin m'.2.2 at h10
      have a := congrArg (fun x : Coef => x.1.re) h00
      have b := congrArg (fun x : Coef => x.1.re) h11
      simp at a b
      exact Prod.ext a (Prod.ext b (e.injective h10))
    · rintro ⟨A, hA⟩
      obtain ⟨z, hz⟩ := e.exists_eq (hA.1 1 0)
      refine ⟨((A 0 0).1.re, (A 1 1).1.re, z), Subtype.ext ?_⟩
      funext i j
      fin_cases i <;> fin_cases j
      · exact (herm_diag hA 0).symm
      · show e.toLin (cstar z) = A 0 1
        rw [e.map_cstar, hz]; exact (hA.2 1 0).symm
      · exact hz
      · exact (herm_diag hA 1).symm)

@[simp] theorem herm2Equiv_apply (m : Herm2 D) : (herm2Equiv e m : Mat 2) = toMat2 e m := rfl

end Bridge

end ProjectiveFaces.Herm
