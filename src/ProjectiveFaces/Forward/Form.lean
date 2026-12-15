module

public import ProjectiveFaces.Variation.Boundary
public import ProjectiveFaces.TwoCentre.Defs

/-!
# The determinant as a nondegenerate quadratic form on the normal space

For a Hermitian `2 × 2` matrix `H = [[a, z̄], [z, b]]` over a normed division algebra `D` the
determinant `det H = ab - |z|²` is the quadratic form of the symmetric bilinear form
`β(H, K) = (a_H b_K + a_K b_H)/2 - ⟨z_H, z_K⟩`, which is nondegenerate on `Herm₂(D)`. Transported
through a linear isomorphism `χ : Herm₂(D) → ℝ^b` it is a nondegenerate quadratic form on `ℝ^b`.

At an exposed extreme point `q` (Lemma 6.6), the normal coordinates `χ H` of every extreme point
sharing a support with `q` have `det H = 0`; so the transported determinant vanishes on the
normal coordinates at `q` of any set of extreme points all sharing a support with `q`. This is the
hypothesis of Lemma 6.5 supplied in the proof of Theorem 6.1.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Forward

open Set Filter ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.SupportData
  ProjectiveFaces.Graph ProjectiveFaces.Variation ProjectiveFaces.Scalar ProjectiveFaces.Herm
  ProjectiveFaces.TwoCentre
open scoped _root_.Topology

variable {N : ℕ}

/-- The real part of the diagonal entry `(i, i)`. -/
def diagL (i : Fin 2) : Mat 2 →ₗ[ℝ] ℝ where
  toFun H := (H i i).1.re
  map_add' H H' := by simp
  map_smul' r H := by simp

/-- The `k`-th real coordinate of the entry `(1, 0)`. -/
def offL (k : Fin 8) : Mat 2 →ₗ[ℝ] ℝ where
  toFun H := coord (H 1 0) k
  map_add' H H' := by simp [coord_add]
  map_smul' r H := by simp [coord_smul]

theorem diagL_apply (i : Fin 2) (H : Mat 2) : diagL i H = (H i i).1.re := rfl

theorem offL_apply (k : Fin 8) (H : Mat 2) : offL k H = coord (H 1 0) k := rfl

/-- The polarized determinant `β(H, K) = (a_H b_K + a_K b_H)/2 - ⟨z_H, z_K⟩`. -/
def detPol : Mat 2 →ₗ[ℝ] Mat 2 →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((LinearMap.mul ℝ ℝ).compl₁₂ (diagL 0) (diagL 1) +
      (LinearMap.mul ℝ ℝ).compl₁₂ (diagL 1) (diagL 0)) -
    ∑ k, (LinearMap.mul ℝ ℝ).compl₁₂ (offL k) (offL k)

theorem detPol_apply (H K : Mat 2) :
    detPol H K = (1 / 2 : ℝ) * ((H 0 0).1.re * (K 1 1).1.re + (H 1 1).1.re * (K 0 0).1.re) -
      ∑ k, coord (H 1 0) k * coord (K 1 0) k := by
  simp only [detPol, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', diagL_apply, smul_eq_mul]
  congr 1

theorem detPol_self (H : Mat 2) : detPol H H = hdet H := by
  rw [detPol_apply, hdet]; simp only [sq]; ring

theorem detPol_comm (H K : Mat 2) : detPol H K = detPol K H := by
  rw [detPol_apply, detPol_apply]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The polarized determinant is nondegenerate on `Herm₂(D)`, `d ≥ 1`. -/
theorem detPol_nondeg {d : ℕ} (hd : 1 ≤ d) {H : Mat 2} (hH : H ∈ Herm 2 d)
    (h : ∀ K ∈ Herm 2 d, detPol H K = 0) : H = 0 := by
  have hcone : Scalar.cone ∈ coef d := by simpa using smul_cone_mem_coef hd 1
  have h0c : (0 : Coef) ∈ coef d := (coefSub d).zero_mem
  -- test matrices
  have hK1 : !![Scalar.cone, 0; 0, 0] ∈ Herm 2 d := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [hcone, h0c]
    · fin_cases i <;> fin_cases j <;> simp [cconj_one, cconj_zero]
  have hK2 : !![0, 0; 0, Scalar.cone] ∈ Herm 2 d := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [hcone, h0c]
    · fin_cases i <;> fin_cases j <;> simp [cconj_one, cconj_zero]
  have h01 := hH.2 0 1
  have h10 := hH.2 1 0
  have hK3 : !![0, H 0 1; H 1 0, 0] ∈ Herm 2 d := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · fin_cases i <;> fin_cases j
      · exact h0c
      · exact hH.1 0 1
      · exact hH.1 1 0
      · exact h0c
    · fin_cases i <;> fin_cases j
      · simp [cconj_zero]
      · exact h01
      · exact h10
      · simp [cconj_zero]
  have e1 := h _ hK1
  have e2 := h _ hK2
  have e3 := h _ hK3
  rw [detPol_apply] at e1 e2 e3
  have hc0 : ∀ k, coord (0 : Coef) k = 0 := fun k => by fin_cases k <;> simp [coord]
  simp [Scalar.cone, hc0] at e1 e2 e3
  have hz : H 1 0 = 0 := by
    have hs : ∑ k, coord (H 1 0) k ^ 2 = 0 := by simpa [sq] using e3
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (coord (H 1 0) k)).1 hs
    apply coord_injective
    funext k
    have := hk k (Finset.mem_univ _)
    rw [hc0]; simpa using this
  have hsh := hshape_of_herm hH
  funext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.zero_apply]
    rw [hsh.1, e2]; simp
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.zero_apply]
    rw [hsh.2.2, hz, cconj_zero]
  · simpa using hz
  · simp only [Fin.mk_one, Fin.isValue, Matrix.zero_apply]
    rw [hsh.2.1, e1]; simp

/-- A linear right inverse of `χ` with values in `Herm₂(D)`, for `χ` injective on `Herm₂(D)` with
image everything. -/
theorem exists_inverse {b d : ℕ} (χ : Mat 2 →ₗ[ℝ] U b) (hχ : Set.InjOn χ (Herm 2 d))
    (hχr : χ '' Herm 2 d = Set.univ) :
    ∃ ψ : U b →ₗ[ℝ] Mat 2, (∀ y, ψ y ∈ Herm 2 d) ∧ ∀ y, χ (ψ y) = y := by
  let χ' : hermSub 2 d →ₗ[ℝ] U b := χ ∘ₗ (hermSub 2 d).subtype
  have hinj : Function.Injective χ' := fun x y hxy =>
    Subtype.ext (hχ x.2 y.2 hxy)
  have hsurj : Function.Surjective χ' := fun y => by
    have : y ∈ χ '' Herm 2 d := by rw [hχr]; trivial
    obtain ⟨H, hH, rfl⟩ := this
    exact ⟨⟨H, hH⟩, rfl⟩
  let eq := LinearEquiv.ofBijective χ' ⟨hinj, hsurj⟩
  refine ⟨(hermSub 2 d).subtype ∘ₗ eq.symm.toLinearMap, fun y => (eq.symm y).2, fun y => ?_⟩
  exact eq.apply_symm_apply y

/-- **The transported determinant.** For `χ` injective on `Herm₂(D)` with image `ℝ^b`, `d ≥ 1`,
there is a nondegenerate symmetric bilinear form on `ℝ^b` whose quadratic form at `χ H`,
`H ∈ Herm₂(D)`, is `det H`. -/
theorem exists_detForm {b d : ℕ} (hd : 1 ≤ d) (χ : Mat 2 →ₗ[ℝ] U b)
    (hχ : Set.InjOn χ (Herm 2 d)) (hχr : χ '' Herm 2 d = Set.univ) :
    ∃ Q : U b →L[ℝ] U b →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧
      (∀ x, (∀ y, Q x y = 0) → x = 0) ∧ ∀ H ∈ Herm 2 d, Q (χ H) (χ H) = hdet H := by
  obtain ⟨ψ, hψH, hχψ⟩ := exists_inverse χ hχ hχr
  have hψχ : ∀ H ∈ Herm 2 d, ψ (χ H) = H := fun H hH => hχ (hψH _) hH (hχψ _)
  let Ql : U b →ₗ[ℝ] U b →ₗ[ℝ] ℝ := detPol.compl₁₂ ψ ψ
  let Q : U b →L[ℝ] U b →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (U b →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (U b →L[ℝ] ℝ)).toLinearMap ∘ₗ Ql)
  have hQ : ∀ x y, Q x y = detPol (ψ x) (ψ y) := fun x y => rfl
  refine ⟨Q, fun x y => by rw [hQ, hQ, detPol_comm], fun x hx => ?_, fun H hH => ?_⟩
  · have h0 : ψ x = 0 := detPol_nondeg hd (hψH x) fun K hK => by
      rw [← hψχ K hK, ← hQ]; exact hx _
    rw [← hχψ x, h0, map_zero]
  · rw [hQ, hψχ H hH, detPol_self]

/-- **The quadric hypothesis of Lemma 6.5 at an exposed point.** Under the hypotheses of
Theorem 6.1, let `q` be an exposed extreme point and `P` a set of extreme points each of which,
other than `q`, shares a support with `q`. Then in a `C¹` local graph at `q` some nondegenerate
quadratic form on the normal coordinates vanishes on the normal coordinates of every point of
`P` (`NullAt`). -/
theorem nullAt_of_exposed {m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hMc : IsCompact (K.extremePoints ℝ)) (hMconn : IsConnected (K.extremePoints ℝ))
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {q : U N} (hq : q ∈ exposedSet K c) {P : Set (U N)} (hPM : P ⊆ K.extremePoints ℝ)
    (hsh : ∀ x ∈ P, x ≠ q → SharedSupport K c q x) :
    NullAt (K.extremePoints ℝ) P q := by
  obtain ⟨b, f, A, Ω, W, hg⟩ := hM q hq.1
  obtain ⟨d, hd, -, -, -, hall⟩ :=
    (supportBoundary hne hKc hcv hfull hc hMc hMconn hM hm ha hEc hE).2.2 q hq
  obtain ⟨-, -, -, σ, χ, -, -, hχ, hχr, -, hnull⟩ := hall b A Ω f W hg
  have hd1 : 1 ≤ d := by rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨Q, hQs, hQn, hQd⟩ := exists_detForm hd1 χ hχ hχr
  refine ⟨m, b, A, Ω, f, W, IsGraphAt.mono hg (by norm_num), Q, hQs, hQn, fun x hx => ?_⟩
  by_cases hxq : x = q
  · subst hxq; simp
  · obtain ⟨H, hH, hχH, hdet0⟩ := hnull x (hPM hx) (hsh x hx hxq)
    rw [← hχH, hQd H hH, hdet0]

end ProjectiveFaces.Forward
