module

public import ProjectiveFaces.Scalar.Standard

/-!
# Hermitian matrices over the coefficient algebras: subspace, coordinates, pairing, trace

For the shared carrier `Herm n d` of Hermitian matrices of order `n` with entries in `coef d`:

* `hermSub n d` is the real subspace with carrier `Herm n d` (any `n`, `d`);
* `herm_diag`: a diagonal entry of a Hermitian matrix is real;
* `entryCoords` (for `1 ≤ d`): the real-linear equivalence with
  `ℝⁿ × (coef d)^{n(n-1)/2}`, given by the real diagonal and the strict upper triangle;
* `hermDim`: for `d = 1, 2, 4, 8`, `2 · dim Herm n d = 2n + d · n (n - 1)`, that is
  `dim = n + d n (n - 1) / 2`;
* `hinnerBil`, `hinner_comm`, `hinner_self_nonneg`, `hinner_self_eq_zero`: the entrywise pairing
  `hinner` is a symmetric positive definite real bilinear form;
* `tracePair`: on Hermitian matrices `hinner A B = htr (jprod A B)`;
* `jprod_mem`: for `d = 1, 2, 4, 8` the Jordan product preserves `Herm n d`;
* `htrL`: the trace as a real-linear functional.

Reference: J. Faraut and A. Korányi, *Analysis on symmetric cones*, Oxford 1994, Chapter V
(Hermitian matrices over ℝ, ℂ, ℍ and `Herm₃(𝕆)` as Euclidean Jordan algebras, with the trace
form as inner product).

The coordinate equivalence `entryCoords` follows the construction of `hermCoords` in this
package's own module `ProjectiveFaces.Assoc.Pair`, adapted to coefficient entries;
the count of strictly upper triangular positions repeats the argument of the private lemma
`two_mul_card_lt` there.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Herm

open ProjectiveFacesTargets ProjectiveFaces.Scalar

variable {n d : ℕ}

/-! ### Coefficient facts valid for every `d` -/

theorem cconj_mem_coef {x : Coef} (hx : x ∈ coef d) : cconj x ∈ coef d := by
  intro i hi
  have h := hx i hi
  fin_cases i <;> simp_all [coord, cconj]

theorem smul_cone_mem_coef (hd : 1 ≤ d) (r : ℝ) : r • cone ∈ coef d := by
  intro i hi
  fin_cases i <;> simp_all [coord]

/-- A self-conjugate coefficient is real: `x = Re x · 1`. -/
theorem eq_re_smul_of_cconj_eq {x : Coef} (h : cconj x = x) : x = x.1.re • cone := by
  have h1 : star x.1 = x.1 := congrArg Prod.fst h
  have h2 : -x.2 = x.2 := congrArg Prod.snd h
  have hi := congrArg QuaternionAlgebra.imI h1
  have hj := congrArg QuaternionAlgebra.imJ h1
  have hk := congrArg QuaternionAlgebra.imK h1
  simp at hi hj hk
  have h2' : x.2 = 0 := by
    have := congrArg (fun q => q + x.2) h2; simp at this
    have h0 : (2 : ℝ) • x.2 = 0 := by rw [two_smul]; exact this.symm
    exact (smul_eq_zero.1 h0).resolve_left (by norm_num)
  ext <;> simp [h2'] <;> linarith

/-! ### The subspace and the real diagonal -/

/-- `Herm n d` as a real subspace of the coefficient matrices. -/
def hermSub (n d : ℕ) : Submodule ℝ (Mat n) where
  carrier := Herm n d
  add_mem' {A B} hA hB :=
    ⟨fun i j => (coefSub d).add_mem (hA.1 i j) (hB.1 i j), fun i j => by
      simp only [Matrix.add_apply, cconj_add, hA.2 i j, hB.2 i j]⟩
  zero_mem' := ⟨fun i j => (coefSub d).zero_mem, fun i j => by simp [cconj_zero]⟩
  smul_mem' r A hA :=
    ⟨fun i j => (coefSub d).smul_mem r (hA.1 i j), fun i j => by
      simp only [Matrix.smul_apply, cconj_smul, hA.2 i j]⟩

@[simp] theorem mem_hermSub {A : Mat n} : A ∈ hermSub n d ↔ A ∈ Herm n d := Iff.rfl

/-- A diagonal entry of a Hermitian matrix is real. -/
theorem herm_diag {A : Mat n} (hA : A ∈ Herm n d) (i : Fin n) : A i i = (A i i).1.re • cone :=
  eq_re_smul_of_cconj_eq (hA.2 i i).symm

/-- The real coordinates of a Hermitian matrix: its real diagonal and its strictly upper
triangular entries, as a real-linear equivalence onto `ℝⁿ × (coef d)^{n(n-1)/2}`
(for `d ≥ 1`). -/
def entryCoords (hd : 1 ≤ d) :
    hermSub n d ≃ₗ[ℝ] (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → coefSub d) where
  toFun A := (fun i => (A.1 i i).1.re, fun p => ⟨A.1 p.1.1 p.1.2, A.2.1 _ _⟩)
  map_add' A B := by ext <;> simp
  map_smul' r A := by ext <;> simp
  invFun rz := ⟨fun a b =>
      if h : a < b then (rz.2 ⟨(a, b), h⟩ : Coef)
      else if h' : b < a then cconj (rz.2 ⟨(b, a), h'⟩) else rz.1 a • cone, by
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · by_cases hab : a < b
      · simp only [hab, dite_true]; exact (rz.2 _).2
      · by_cases hba : b < a
        · simp only [hab, hba, dite_true, dite_false]; exact cconj_mem_coef (rz.2 _).2
        · simp only [hab, hba, dite_false]; exact smul_cone_mem_coef hd _
    · by_cases hab : a < b
      · simp [hab, lt_asymm hab]
      · by_cases hba : b < a
        · simp [hab, hba, cconj_cconj]
        · have : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
          subst this
          simp only [lt_irrefl, dite_false]; ext <;> simp [cconj]⟩
  left_inv A := by
    obtain ⟨A, hA⟩ := A
    apply Subtype.ext
    funext a b
    simp only
    by_cases hab : a < b
    · simp [hab]
    · by_cases hba : b < a
      · simp only [hab, hba, dite_false, dite_true]; exact (hA.2 b a).symm
      · have : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
        subst this
        simp only [lt_irrefl, dite_false]
        exact (herm_diag hA a).symm
  right_inv rz := by
    obtain ⟨r, z⟩ := rz
    refine Prod.ext (funext fun i => ?_) (funext fun p => ?_)
    · simp
    · simp [p.2]

private theorem two_mul_card_lt (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) := by
  classical
  rw [Fintype.card_subtype]
  set s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  set s' := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)
  have hss' : s.card = s'.card :=
    Finset.card_nbij' Prod.swap Prod.swap (by intro p hp; simp_all [s, s'])
      (by intro p hp; simp_all [s, s']) (by intro p _; simp) (by intro p _; simp)
  have hunion : s ∪ s' = (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp only [s, s', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ne_iff_lt_or_gt.symm
  have hdisj : Disjoint s s' :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 => lt_asymm h1 h2
  have h := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← hss'] at h
  change 2 * s.card = _
  rw [Nat.mul_sub_one]
  omega

/-- **Dimension** (paper, Section 2): for `d = 1, 2, 4, 8`,
`2 · dim_ℝ Herm n d = 2n + d · n (n - 1)`, that is `dim = n + d n (n - 1) / 2`. -/
theorem hermDim (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) :
    2 * Module.finrank ℝ (hermSub n d) = 2 * n + d * (n * (n - 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hfin : Module.finrank ℝ (coefSub d) = d := (subalgebra hd).1
  have : FiniteDimensional ℝ (coefSub d) := by
    apply Module.finite_of_finrank_pos; omega
  rw [(entryCoords (n := n) hd1).finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hfin]
  rw [mul_add, ← two_mul_card_lt n]
  ring

/-! ### The pairing and the trace -/

/-- The real part `x ↦ Re x` of a coefficient, as a linear functional. -/
def reL : Coef →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin 8)).comp coordL

@[simp] theorem reL_apply (x : Coef) : reL x = x.1.re := rfl

/-- The trace as a real-linear functional. -/
def htrL (n : ℕ) : Mat n →ₗ[ℝ] ℝ where
  toFun := htr
  map_add' A B := by simp [htr, Finset.sum_add_distrib]
  map_smul' r A := by simp [htr, Finset.mul_sum]

@[simp] theorem htrL_apply (A : Mat n) : htrL n A = htr A := rfl

theorem hinner_eq (A B : Mat n) : hinner A B = ∑ i, ∑ j, cip (A i j) (B i j) := rfl

/-- The entrywise pairing as a real bilinear form. -/
def hinnerBil (n : ℕ) : LinearMap.BilinForm ℝ (Mat n) :=
  LinearMap.mk₂ ℝ hinner
    (fun A B C => by simp [hinner_eq, cip_add_left, Finset.sum_add_distrib])
    (fun r A B => by simp [hinner_eq, cip_smul_left, Finset.mul_sum])
    (fun A B C => by simp [hinner_eq, cip_add_right, Finset.sum_add_distrib])
    (fun r A B => by simp [hinner_eq, cip_smul_right, Finset.mul_sum])

@[simp] theorem hinnerBil_apply (A B : Mat n) : hinnerBil n A B = hinner A B := rfl

theorem hinner_comm (A B : Mat n) : hinner A B = hinner B A := by
  simp only [hinner_eq, cip_comm]

theorem hinner_self_nonneg (A : Mat n) : 0 ≤ hinner A A := by
  rw [hinner_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => csq_nonneg _

theorem hinner_self_eq_zero {A : Mat n} : hinner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [hinner_eq] at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => csq_nonneg (A i j)).1 h
    funext i j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => csq_nonneg (A i j)).1
      (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact csq_eq_zero_iff.1 h2
  · rintro rfl; simp [hinner_eq, cip_eq]

theorem hinner_self_pos {A : Mat n} (h : A ≠ 0) : 0 < hinner A A :=
  lt_of_le_of_ne (hinner_self_nonneg A) (fun h' => h (hinner_self_eq_zero.1 h'.symm))

/-- **Trace form** (paper, Section 2): on Hermitian matrices the entrywise pairing is the trace
of the Jordan product, `hinner A B = htr (A ∘ B)`. -/
theorem tracePair {A B : Mat n} (hA : A ∈ Herm n d) (hB : B ∈ Herm n d) :
    hinner A B = htr (jprod A B) := by
  have key : ∀ i k, (cmul (A i k) (B k i)).1.re = cip (A i k) (B i k) := by
    intro i k; rw [hB.2 i k, re_cmul_cconj]
  have key' : ∀ i k, (cmul (B i k) (A k i)).1.re = cip (A i k) (B i k) := by
    intro i k; rw [hA.2 i k, re_cmul_cconj, cip_comm]
  have hre : ∀ i, (jprod A B i i).1.re =
      (1 / 2 : ℝ) * (∑ k, (cmul (A i k) (B k i)).1.re + ∑ k, (cmul (B i k) (A k i)).1.re) := by
    intro i
    change reL (jprod A B i i) = _
    simp only [jprod, mmul, Matrix.smul_apply, Matrix.add_apply, map_smul, map_add, map_sum,
      smul_eq_mul]
    rfl
  rw [htr, hinner_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hre]
  simp only [key, key']
  ring

/-! ### Closure under the Jordan product -/

theorem mmul_mem_coef (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) {A B : Mat n}
    (hA : ∀ i j, A i j ∈ coef d) (hB : ∀ i j, B i j ∈ coef d) (i j : Fin n) :
    mmul A B i j ∈ coef d := by
  unfold mmul
  exact (coefSub d).sum_mem fun k _ => (subalgebra hd).2.2.1 _ (hA i k) _ (hB k j)

theorem mmul_conj {A B : Mat n} (hA : A ∈ Herm n d) (hB : B ∈ Herm n d) (i j : Fin n) :
    mmul A B j i = cconj (mmul B A i j) := by
  simp only [mmul, cconj_sum, cconj_cmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hA.2 k j, hB.2 i k]

/-- For `d = 1, 2, 4, 8` the Jordan product `(AB + BA)/2` of Hermitian matrices is
Hermitian. -/
theorem jprod_mem (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) {A B : Mat n} (hA : A ∈ Herm n d)
    (hB : B ∈ Herm n d) : jprod A B ∈ Herm n d := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · simp only [jprod, Matrix.smul_apply, Matrix.add_apply]
    exact (coefSub d).smul_mem _ ((coefSub d).add_mem (mmul_mem_coef hd hA.1 hB.1 i j)
      (mmul_mem_coef hd hB.1 hA.1 i j))
  · simp only [jprod, Matrix.smul_apply, Matrix.add_apply, cconj_smul, cconj_add]
    rw [mmul_conj hA hB i j, mmul_conj hB hA i j, add_comm]

/-- The Jordan product preserves `Herm n d` for every allowed pair `(n, d)`. -/
theorem jprod_mem_of_allowed (h : Allowed n d) {A B : Mat n} (hA : A ∈ Herm n d)
    (hB : B ∈ Herm n d) : jprod A B ∈ Herm n d :=
  jprod_mem (by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega) hA hB

end ProjectiveFaces.Herm
