module

public import ProjectiveFaces.Atlas
public import ProjectiveFaces.Minors

/-!
# The matrices of Theorem 4.5

`upperMat a w u v` is the Hermitian matrix of order three with diagonal `a 0, a 1, a 2` and upper
entries `w` (position `(0,1)`), `u` (position `(0,2)`) and `v` (position `(1,2)`). The three kinds
of rank-one matrices met in the proof of Theorem 4.5 are of this form (`dyad_three`, `dyad_two`,
`dyad_one`), lie in the positive cone (`dyad_mem_posCone`), and every trace-one idempotent of
`Herm₃(D)` is a positive multiple of one of them, with the pivot `1` in the last position whose
diagonal entry is positive (`idem_cases`, from the pivot charts of Lemma 2.7).
-/

@[expose] public section

namespace ProjectiveFaces.PlaneMap

open ProjectiveFacesTargets (Coef Mat cmul cconj coef Herm PosCone Idem htr Allowed St hinner)
open ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral ProjectiveFaces.Minors
  ProjectiveFaces.AnalyticContinuation

/-- The matrix `[[a₀, w, u], [w̄, a₁, v], [ū, v̄, a₂]]`. -/
def upperMat (a : Fin 3 → ℝ) (w u v : Coef) : Mat 3 :=
  !![a 0 • cone, w, u; cconj w, a 1 • cone, v; cconj u, cconj v, a 2 • cone]

theorem upperMat_add (a b : Fin 3 → ℝ) (w u v w' u' v' : Coef) :
    upperMat (a + b) (w + w') (u + u') (v + v') = upperMat a w u v + upperMat b w' u' v' := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [upperMat, add_smul, cconj_add]

theorem upperMat_smul (r : ℝ) (a : Fin 3 → ℝ) (w u v : Coef) :
    upperMat (r • a) (r • w) (r • u) (r • v) = r • upperMat a w u v := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [upperMat, smul_smul, cconj_smul]

theorem upperMat_mem_herm {d : ℕ} (hd : 1 ≤ d) (a : Fin 3 → ℝ) {w u v : Coef}
    (hw : w ∈ coef d) (hu : u ∈ coef d) (hv : v ∈ coef d) : upperMat a w u v ∈ Herm 3 d := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [upperMat, hw, hu, hv, cconj_mem_coef, smul_cone_mem_coef hd] <;>
      first
        | simpa using smul_cone_mem_coef hd (a 0)
        | simpa using smul_cone_mem_coef hd (a 1)
        | simpa using smul_cone_mem_coef hd (a 2)
  · have hc : ∀ r : ℝ, cconj (r • cone) = r • cone := fun r => by
      rw [cconj_smul, cconj_one]
    fin_cases i <;> fin_cases j <;> simp [upperMat, cconj_cconj, hc] <;>
      first
        | simpa using (hc (a 0)).symm
        | simpa using (hc (a 1)).symm
        | simpa using (hc (a 2)).symm

theorem upperMat_eq_zero_iff (a : Fin 3 → ℝ) (w u v : Coef) :
    upperMat a w u v = 0 ↔ a = 0 ∧ w = 0 ∧ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have e : ∀ i j, upperMat a w u v i j = 0 := fun i j => by rw [h]; rfl
    have hr : ∀ r : ℝ, r • cone = 0 → r = 0 := fun r hr => by
      have := congrArg (fun x : Coef => x.1.re) hr
      simpa using this
    refine ⟨funext fun k => ?_, by simpa [upperMat] using e 0 1, by simpa [upperMat] using e 0 2,
      by simpa [upperMat] using e 1 2⟩
    fin_cases k
    · exact hr _ (by simpa [upperMat] using e 0 0)
    · exact hr _ (by simpa [upperMat] using e 1 1)
    · exact hr _ (by simpa [upperMat] using e 2 2)
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [upperMat, cconj_zero]

/-- A Hermitian matrix of order three is the `upperMat` of its diagonal and upper entries. -/
theorem eq_upperMat {d : ℕ} {A : Mat 3} (hA : A ∈ Herm 3 d) :
    A = upperMat (fun i => (A i i).1.re) (A 0 1) (A 0 2) (A 1 2) := by
  ext i j : 1
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact herm_diag hA _ | exact hA.2 _ _

theorem real_smul_cone_re (r : ℝ) : (r • cone).1.re = r := by simp

/-- `ξξ*` for `ξ = (u, v, 1)`. -/
theorem dyad_three (u v : Coef) :
    dyad ![u, v, cone] = upperMat ![csq u, csq v, 1] (cmul u (cconj v)) u v := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [dyad, upperMat, (cmul_cconj_self _).1, cconj_cmul, cconj_cconj, cconj_one, cmul_one_left,
      cmul_one_right]

/-- `ξξ*` for `ξ = (w, 1, 0)`. -/
theorem dyad_two (w : Coef) : dyad ![w, cone, 0] = upperMat ![csq w, 1, 0] w 0 0 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [dyad, upperMat, (cmul_cconj_self _).1, cconj_one, cmul_one_left, cmul_one_right,
      cconj_zero, cmul_zero_left, cmul_zero_right]

/-- `ξξ*` for `ξ = (1, 0, 0)`. -/
theorem dyad_one : dyad ![cone, 0, 0] = upperMat ![1, 0, 0] 0 0 0 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [dyad, upperMat, cconj_one, cmul_one_left, cmul_one_right, cconj_zero, cmul_zero_left,
      cmul_zero_right]

/-- A dyad `ξξ*` with entries in `coef d` and some entry `1` lies in the positive cone. -/
theorem dyad_mem_posCone {d : ℕ} (h : Allowed 3 d) {ξ : Fin 3 → Coef} (hξ : ∀ i, ξ i ∈ coef d)
    {k : Fin 3} (hk : ξ k = cone) : dyad ξ ∈ PosCone 3 d := by
  have pkg := allowedPackage h
  have hP : (htr (dyad ξ))⁻¹ • dyad ξ ∈ Idem 3 d := (pivotDyad h _).2 ⟨ξ, k, hξ, hk, rfl⟩
  have hpos : 0 < htr (dyad ξ) := by
    rw [htr_dyad]
    have := Finset.single_le_sum (f := fun i => csq (ξ i)) (fun i _ => csq_nonneg _)
      (Finset.mem_univ k)
    have h1 : csq (ξ k) = 1 := by rw [hk]; simp [csq_eq_sum_sq, ProjectiveFacesTargets.coord, Fin.sum_univ_eight]
    rw [h1] at this
    exact lt_of_lt_of_le one_pos this
  have := pkg.smul_mem _ hpos.le _ (pkg.idem_mem hP)
  rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this

theorem pivotParam_diag_re {d : ℕ} (k : Fin 3) (s : Param 3 d k) (i : Fin 3) :
    (pivotParam k s i i).1.re = (htr (dyad (pivotVec k s)))⁻¹ * csq (pivotVec k s i) := by
  simp [pivotParam, dyad_diag]

/-- **The three pivot forms.** Every trace-one idempotent of `Herm₃(D)` is
`ξξ*/tr(ξξ*)` with `ξ = (u, v, 1)`, or `ξ = (w, 1, 0)`, or `ξ = (1, 0, 0)`, entries in `coef d`
(Lemma 2.7(ii) with the pivot at the last index whose diagonal entry is positive). -/
theorem idem_cases {d : ℕ} (h : Allowed 3 d) {P : Mat 3} (hP : P ∈ Idem 3 d) :
    (∃ u ∈ coef d, ∃ v ∈ coef d,
      P = (htr (dyad ![u, v, cone]))⁻¹ • dyad ![u, v, cone]) ∨
    (∃ w ∈ coef d, P = (htr (dyad ![w, cone, 0]))⁻¹ • dyad ![w, cone, 0]) ∨
    P = (htr (dyad ![cone, 0, 0]))⁻¹ • dyad ![cone, 0, 0] := by
  obtain ⟨-, -, -, hcover, hk⟩ := ProjectiveFaces.Atlas.pivotAtlas h
  have hrange : ∀ k : Fin 3, ∀ Q ∈ chart 3 d k, ∃ s : Param 3 d k, pivotParam k s = Q :=
    fun k Q hQ => by
      have := (hk k).2.1
      rw [← this] at hQ
      exact hQ
  have hpos : ∀ (k : Fin 3) (s : Param 3 d k), 0 < htr (dyad (pivotVec k s)) := fun k s =>
    htr_dyad_pos k s
  have hzero : ∀ (k : Fin 3) (s : Param 3 d k) (i : Fin 3),
      (pivotParam k s i i).1.re ≤ 0 → pivotVec k s i = 0 := by
    intro k s i hi
    rw [pivotParam_diag_re] at hi
    have h1 := inv_pos.2 (hpos k s)
    have h2 : csq (pivotVec k s i) ≤ 0 := by
      by_contra hc
      push Not at hc
      exact absurd hi (not_le.2 (mul_pos h1 hc))
    exact csq_eq_zero_iff.1 (le_antisymm h2 (csq_nonneg _))
  have hmem : ∀ (k : Fin 3) (s : Param 3 d k) (j : Fin 3) (hj : j ≠ k),
      pivotVec k s j ∈ coef d := fun k s j hj => by
    rw [pivotVec_ne k s hj]; exact (s ⟨j, hj⟩).2
  by_cases h2 : 0 < (P 2 2).1.re
  · obtain ⟨s, rfl⟩ := hrange 2 P ⟨hP, h2⟩
    left
    refine ⟨_, hmem 2 s 0 (by decide), _, hmem 2 s 1 (by decide), ?_⟩
    have : pivotVec 2 s = ![pivotVec 2 s 0, pivotVec 2 s 1, cone] := by
      funext j; fin_cases j <;> simp [pivotVec_self]
    conv_lhs => rw [pivotParam, this]
  by_cases h1 : 0 < (P 1 1).1.re
  · obtain ⟨s, rfl⟩ := hrange 1 P ⟨hP, h1⟩
    right; left
    refine ⟨_, hmem 1 s 0 (by decide), ?_⟩
    have h22 := hzero 1 s 2 (not_lt.1 h2)
    have : pivotVec 1 s = ![pivotVec 1 s 0, cone, 0] := by
      funext j; fin_cases j <;> simp [pivotVec_self, h22]
    conv_lhs => rw [pivotParam, this]
  · have hP0 : P ∈ chart 3 d 0 := by
      have hPU : P ∈ ⋃ k, chart 3 d k := hcover ▸ hP
      obtain ⟨k, hk'⟩ := Set.mem_iUnion.1 hPU
      fin_cases k
      · exact hk'
      · exact absurd hk'.2 h1
      · exact absurd hk'.2 h2
    obtain ⟨s, rfl⟩ := hrange 0 P hP0
    right; right
    have h11 := hzero 0 s 1 (not_lt.1 h1)
    have h22 := hzero 0 s 2 (not_lt.1 h2)
    have : pivotVec 0 s = ![cone, 0, 0] := by
      funext j; fin_cases j <;> simp [pivotVec_self, h11, h22]
    conv_lhs => rw [pivotParam, this]

end ProjectiveFaces.PlaneMap
