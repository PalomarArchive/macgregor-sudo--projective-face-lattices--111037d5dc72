/-
Positive Hermitian matrices over `ℝ`, `ℂ` and `ℍ[ℝ]`.

A Hermitian matrix `A` is positive when `Re (x* (A x)) ≥ 0` for every column `x`.  With a
spectral decomposition `A = U diag(t) Uᴴ` this is equivalent to `t ≥ 0`, to `A = Bᴴ B`, and to
`A` being a finite sum of Hermitian squares `x x*`.  The trace-one Hermitian idempotents are
exactly the `x x*` with `x* x = 1`.
-/
module

public import ProjectiveFaces.Assoc.Spectral

@[expose] public section

namespace ProjectiveFaces.Assoc

open Matrix

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D] [AssocScalar D]
variable {n : ℕ}

omit [NormedAlgebra ℝ D] [AssocScalar D] in
/-- `(M y)* (A (M y)) = y* ((Mᴴ A M) y)`. -/
theorem star_mulVec_dotProduct_congr {m : ℕ} (A : Matrix (Fin n) (Fin n) D)
    (M : Matrix (Fin n) (Fin m) D) (y : Fin m → D) :
    star (M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y)) = star y ⬝ᵥ ((Mᴴ * A * M) *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- `x* ((Bᴴ B) x)` has nonnegative real part, equal to the squared length of `B x`. -/
theorem re_dotProduct_conjTranspose_mul_self {m : ℕ} (B : Matrix (Fin m) (Fin n) D)
    (x : Fin n → D) : re (star x ⬝ᵥ ((Bᴴ * B) *ᵥ x)) = sqNorm (B *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    re_star_dotProduct_self]

omit [NormedAlgebra ℝ D] [AssocScalar D] in
/-- A finite sum of Hermitian squares `x_k x_k*` is `Bᴴ B` for the matrix with rows `x_k*`. -/
theorem sum_vecMulVec_eq_conjTranspose_mul {m : ℕ} (x : Fin m → Fin n → D) :
    ∑ k, vecMulVec (x k) (star (x k)) =
      (Matrix.of fun k a => star (x k a))ᴴ * Matrix.of fun k a => star (x k a) := by
  ext a b
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]

/-- The real part of the trace is cyclic: `Re tr (X Y) = Re tr (Y X)`. -/
theorem re_trace_mul_comm {m : ℕ} (X : Matrix (Fin n) (Fin m) D) (Y : Matrix (Fin m) (Fin n) D) :
    re (trace (X * Y)) = re (trace (Y * X)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => re_mul_comm _ _

omit [NormedAlgebra ℝ D] [AssocScalar D] in
theorem conjTranspose_mul_mul_eq_diagonal {A U : Matrix (Fin n) (Fin n) D} {d : Fin n → D}
    (hU : Uᴴ * U = 1) (hAU : A = U * diagonal d * Uᴴ) : Uᴴ * A * U = diagonal d := by
  rw [hAU, show Uᴴ * (U * diagonal d * Uᴴ) * U = (Uᴴ * U) * diagonal d * (Uᴴ * U) by
    simp only [Matrix.mul_assoc], hU, Matrix.one_mul, Matrix.mul_one]

/-- **Positivity of Hermitian matrices** over `ℝ`, `ℂ` and `ℍ[ℝ]`.  For a spectral
decomposition `A = U diag(t) Uᴴ` with `Uᴴ U = 1` and real `t`, the following are equivalent:
`Re (x* (A x)) ≥ 0` for every column `x`; every `t i ≥ 0`; `A = Bᴴ B` for a square `B`; `A` is a
finite sum of Hermitian squares `x x*`.  Paper Lemma 2.7(i), associative cases. -/
theorem gramPositive {A U : Matrix (Fin n) (Fin n) D} {t : Fin n → ℝ} (hU : Uᴴ * U = 1)
    (hAU : A = U * diagonal (fun i => algebraMap ℝ D (t i)) * Uᴴ) :
    List.TFAE [∀ x : Fin n → D, 0 ≤ re (star x ⬝ᵥ (A *ᵥ x)),
      ∀ i, 0 ≤ t i,
      ∃ B : Matrix (Fin n) (Fin n) D, A = Bᴴ * B,
      ∃ (m : ℕ) (x : Fin m → Fin n → D), A = ∑ k, vecMulVec (x k) (star (x k))] := by
  have hdiag := conjTranspose_mul_mul_eq_diagonal hU hAU
  tfae_have 1 → 2 := by
    intro h i
    have hi := h (U *ᵥ Pi.single i 1)
    rw [star_mulVec_dotProduct_congr, hdiag] at hi
    simpa [Matrix.diagonal_mulVec_single, re_algebraMap] using hi
  tfae_have 2 → 3 := by
    intro h
    refine ⟨diagonal (fun i => algebraMap ℝ D (Real.sqrt (t i))) * Uᴴ, ?_⟩
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, hAU]
    have hs : star (fun i => algebraMap ℝ D (Real.sqrt (t i))) =
        fun i => algebraMap ℝ D (Real.sqrt (t i)) := by
      funext i; exact star_algebraMap' _
    have hf : (fun i => algebraMap ℝ D (t i)) = fun i =>
        algebraMap ℝ D (Real.sqrt (t i)) * algebraMap ℝ D (Real.sqrt (t i)) := by
      funext i; rw [← map_mul, Real.mul_self_sqrt (h i)]
    rw [hs, Matrix.mul_assoc U (diagonal _) (diagonal _ * Uᴴ),
      ← Matrix.mul_assoc (diagonal _) (diagonal _) Uᴴ, Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_assoc, ← hf]
  tfae_have 3 → 4 := by
    rintro ⟨B, rfl⟩
    refine ⟨n, fun k a => star (B k a), ?_⟩
    rw [sum_vecMulVec_eq_conjTranspose_mul]
    congr 2 <;> ext <;> simp
  tfae_have 4 → 1 := by
    rintro ⟨m, x, rfl⟩ y
    rw [sum_vecMulVec_eq_conjTranspose_mul, re_dotProduct_conjTranspose_mul_self]
    exact sqNorm_nonneg _
  tfae_finish

/-- Positivity without a chosen decomposition: for Hermitian `A`, `Re (x* (A x)) ≥ 0` for all
`x` iff `A = Bᴴ B` iff `A` is a finite sum of Hermitian squares iff `A` has a spectral
decomposition with nonnegative real eigenvalues. -/
theorem posForm_tfae [FiniteDimensional ℝ D] [Nontrivial D] {A : Matrix (Fin n) (Fin n) D}
    (hA : A.IsHermitian) :
    List.TFAE [∀ x : Fin n → D, 0 ≤ re (star x ⬝ᵥ (A *ᵥ x)),
      ∃ B : Matrix (Fin n) (Fin n) D, A = Bᴴ * B,
      ∃ (m : ℕ) (x : Fin m → Fin n → D), A = ∑ k, vecMulVec (x k) (star (x k)),
      ∃ (U : Matrix (Fin n) (Fin n) D) (t : Fin n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        A = U * diagonal (fun i => algebraMap ℝ D (t i)) * Uᴴ ∧ ∀ i, 0 ≤ t i] := by
  obtain ⟨U, t, hU, hU', hAU⟩ := assocSpectral hA
  have h := gramPositive hU hAU
  tfae_have 1 ↔ 2 := h.out 1 3
  tfae_have 1 ↔ 3 := h.out 1 4
  tfae_have 4 → 1 := by
    rintro ⟨U', t', hU'', -, hAU', ht'⟩
    exact ((gramPositive hU'' hAU').out 1 2).mpr ht'
  tfae_have 1 → 4 := fun h1 => ⟨U, t, hU, hU', hAU, (h.out 1 2).mp h1⟩
  tfae_finish

omit [NormedAlgebra ℝ D] [AssocScalar D] in
theorem isHermitian_vecMulVec (x : Fin n → D) : (vecMulVec x (star x)).IsHermitian := by
  ext a b
  simp [Matrix.vecMulVec_apply]

theorem posForm_vecMulVec (x : Fin n → D) (y : Fin n → D) :
    0 ≤ re (star y ⬝ᵥ (vecMulVec x (star x) *ᵥ y)) := by
  have := sum_vecMulVec_eq_conjTranspose_mul (fun _ : Fin 1 => x)
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  rw [this, re_dotProduct_conjTranspose_mul_self]
  exact sqNorm_nonneg _

/-- **Trace-one idempotents.**  A Hermitian `P` over `ℝ`, `ℂ` or `ℍ[ℝ]` satisfies `P² = P` and
`tr P = 1` iff `P = x x*` for a column with `x* x = 1`.  Such `P` are positive (see
`posForm_vecMulVec`).  Paper Lemma 2.7(ii), associative cases. -/
theorem traceOne_idempotent_iff [FiniteDimensional ℝ D] [Nontrivial D]
    {P : Matrix (Fin n) (Fin n) D} (hP : P.IsHermitian) :
    (P * P = P ∧ P.trace = 1) ↔
      ∃ x : Fin n → D, star x ⬝ᵥ x = 1 ∧ P = vecMulVec x (star x) := by
  constructor
  · rintro ⟨hPP, htr⟩
    obtain ⟨U, t, hU, hU', hPU⟩ := assocSpectral hP
    have hdiag := conjTranspose_mul_mul_eq_diagonal hU hPU
    -- the eigenvalues are idempotent
    have hdd : diagonal (fun i => algebraMap ℝ D (t i)) * diagonal (fun i => algebraMap ℝ D (t i))
        = diagonal (fun i => algebraMap ℝ D (t i)) := by
      rw [← hdiag, show Uᴴ * P * U * (Uᴴ * P * U) = Uᴴ * P * (U * Uᴴ) * P * U by
        simp only [Matrix.mul_assoc], hU', Matrix.mul_one, Matrix.mul_assoc Uᴴ P P, hPP]
    have ht01 : ∀ i, t i = 0 ∨ t i = 1 := by
      intro i
      have := congrFun (congrFun hdd i) i
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
        ← map_mul] at this
      have h := algebraMap_injective' this
      rcases mul_eq_zero.mp (show t i * (t i - 1) = 0 by linarith [h]) with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    -- the eigenvalues sum to one
    have hsum : ∑ i, t i = 1 := by
      have h1 : re (trace P) = 1 := by rw [htr, ← map_one (algebraMap ℝ D), re_algebraMap]
      rw [hPU, Matrix.mul_assoc, re_trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one,
        Matrix.trace_diagonal, map_sum] at h1
      simpa [re_algebraMap] using h1
    have hnn : ∀ i, 0 ≤ t i := fun i => by rcases ht01 i with h | h <;> rw [h]; norm_num
    obtain ⟨i, hi⟩ : ∃ i, t i = 1 := by
      by_contra hno
      simp only [not_exists] at hno
      have : ∑ i, t i = 0 := Finset.sum_eq_zero fun i _ => (ht01 i).resolve_right (hno i)
      linarith
    have hother : ∀ j, j ≠ i → t j = 0 := by
      have h := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)
      rw [hsum, hi] at h
      have h0 : ∑ j ∈ Finset.univ.erase i, t j = 0 := by linarith
      intro j hj
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp h0 j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    refine ⟨fun a => U a i, ?_, ?_⟩
    · have := congrFun (congrFun hU i) i
      simpa [Matrix.mul_apply, dotProduct] using this
    · rw [hPU]
      ext a b
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · rw [hi, map_one, mul_one]
      · intro j _ hj
        rw [hother j hj, map_zero, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
  · rintro ⟨x, hx, rfl⟩
    have hx' : ∑ c, star (x c) * x c = 1 := by simpa [dotProduct] using hx
    refine ⟨?_, ?_⟩
    · ext a b
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      calc ∑ c, x a * star (x c) * (x c * star (x b))
          = x a * (∑ c, star (x c) * x c) * star (x b) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun c _ => by simp only [mul_assoc]
        _ = x a * star (x b) := by rw [hx', mul_one]
    · rw [star_dotProduct_self] at hx
      rw [Matrix.trace, ← hx]
      simp only [Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, mul_star_self', sqNorm,
        map_sum]

end ProjectiveFaces.Assoc
