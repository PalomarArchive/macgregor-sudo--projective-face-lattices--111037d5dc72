module

public import ProjectiveFaces.Albert.Coordinates
public import NativeSupport

/-!
# Spectral decomposition, square cone and self-duality for `Herm 3 8`

* `octSpectral`: every octonionic Hermitian matrix of order three is `t₀P₀ + t₁P₁ + t₂P₂` with
  real `tᵢ` and trace-one idempotents `Pᵢ` that are pairwise Jordan-orthogonal (`jprod Pᵢ Pⱼ = 0`,
  hence `hinner Pᵢ Pⱼ = 0`) and sum to the identity matrix `unitMat 3`.
* `mem_posCone_iff_coeffs`: for any such decomposition (sum to the identity not needed), the
  matrix lies in `PosCone 3 8` exactly when all `tᵢ ≥ 0`.
* `squaresCone`: `PosCone 3 8` is the set of Jordan squares of Hermitian matrices; it is closed,
  convex, contains `0` and is closed under addition and nonnegative scaling.
* `octTracePos`: the trace is nonnegative on the cone, zero only at `0`.
* `octPair`: the cone is self-dual for `hinner`; trace-one idempotents pair nonnegatively; two
  cone elements with zero pairing have zero Jordan product.

The spectral theorem is obtained by inverting the diagonalization
`AlbertSequential.NativeAnalysis.nativeDiagonalization` (package `albert-sequential-measurements`,
commit `4bdf217`, `NativeDiagonalProduct.lean`), which gives an automorphism of the algebra
`AlbertSequential.Albert` preserving product, unit and trace and sending the given element to a
real diagonal element.
The orthogonality statement uses `AlbertSequential.native_positive_zero_pairing_support`
(`NativeSupport.lean`, same commit).

References: H. Freudenthal, *Oktaven, Ausnahmegruppen und Oktavengeometrie*, Geom. Dedicata 19
(1985) (diagonalization of octonionic Hermitian matrices of order three); J. Faraut and
A. Korányi, *Analysis on symmetric cones*, Oxford 1994, Theorem III.1.2 (spectral theorem in a
Euclidean Jordan algebra) and Proposition III.2.2 / Theorem III.2.1 (the cone of squares is a
self-dual cone).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Albert

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm
open AlbertSequential AlbertSequential.NativeAnalysis

/-- The identity matrix of order `n`: `cone = (1, 0)` on the diagonal and `0` elsewhere. -/
def unitMat (n : ℕ) : Mat n := fun i j => if i = j then cone else 0

/-! ### Helpers in `AlbertSequential.Albert` -/

/-- The Jordan product `jordanMul` as a real bilinear map. -/
def jordanL : Alb →ₗ[ℝ] Alb →ₗ[ℝ] Alb :=
  LinearMap.mk₂ ℝ jordanMul jordanMul_add_left jordanMul_smul_left jordanMul_add_right
    jordanMul_smul_right

theorem toMat_albertUnit : toMat albertUnit = unitMat 3 := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact octonionConj_zero

theorem jprod_eq {A B : Mat 3} (hA : A ∈ Herm 3 8) (hB : B ∈ Herm 3 8) :
    jprod A B = toMat (jordanMul (toAlb A) (toAlb B)) := by
  rw [toMat_jordanMul, toMat_toAlb hA, toMat_toAlb hB]

theorem jprod_comm' {A B : Mat 3} : jprod A B = jprod B A := by
  unfold jprod; rw [add_comm]

theorem htr_zero' : htr (0 : Mat 3) = 0 := by simp [htr]

/-- A Jordan square of a Hermitian matrix lies in the positive cone. -/
theorem jprod_self_mem_posCone {B : Mat 3} (hB : B ∈ Herm 3 8) : jprod B B ∈ PosCone 3 8 := by
  rw [jprod_eq hB hB, toMat_mem_posCone_iff]
  exact isPositive_square _

theorem idem_mem_posCone {P : Mat 3} (hP : P ∈ Idem 3 8) : P ∈ PosCone 3 8 := by
  have h := jprod_self_mem_posCone hP.1
  rwa [hP.2.1] at h

/-- Two elements of the positive cone pair nonnegatively. -/
theorem hinner_nonneg {A B : Mat 3} (hA : A ∈ PosCone 3 8) (hB : B ∈ PosCone 3 8) :
    0 ≤ hinner A B := by
  rw [mem_posCone_iff] at hA hB
  rw [← toMat_toAlb hA.1, ← toMat_toAlb hB.1, hinner_toMat]
  exact tracePairing_positive_nonnegative _ _ hA.2 hB.2

/-- The pairings within a Jordan-orthogonal family of trace-one idempotents. -/
theorem hinner_frame {P : Fin 3 → Mat 3} (hP : ∀ i, P i ∈ Idem 3 8)
    (horth : ∀ i j, i ≠ j → jprod (P i) (P j) = 0) (i j : Fin 3) :
    hinner (P i) (P j) = if i = j then 1 else 0 := by
  rw [tracePair (hP i).1 (hP j).1]
  split_ifs with h
  · subst h; rw [(hP i).2.1, (hP i).2.2]
  · rw [horth i j h, htr_zero']

theorem hinner_sum_left {ι : Type*} (s : Finset ι) (t : ι → ℝ) (P : ι → Mat 3) (B : Mat 3) :
    hinner (∑ i ∈ s, t i • P i) B = ∑ i ∈ s, t i * hinner (P i) B := by
  simp only [← hinnerBil_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]

theorem hinner_sum_right {ι : Type*} (s : Finset ι) (t : ι → ℝ) (P : ι → Mat 3) (B : Mat 3) :
    hinner B (∑ i ∈ s, t i • P i) = ∑ i ∈ s, t i * hinner B (P i) := by
  rw [hinner_comm, hinner_sum_left]
  simp only [hinner_comm]

theorem herm_sum {t : Fin 3 → ℝ} {P : Fin 3 → Mat 3} (hP : ∀ i, P i ∈ Herm 3 8) :
    ∑ i, t i • P i ∈ Herm 3 8 :=
  (hermSub 3 8).sum_mem fun i _ => (hermSub 3 8).smul_mem (t i) (hP i)

@[simp] theorem jordanL_apply (x y : Alb) : jordanL x y = jordanMul x y := rfl

theorem jordanMul_frame (s u : Fin 3 → ℝ) (p : Fin 3 → Alb)
    (hp : ∀ i j, jordanMul (p i) (p j) = if i = j then p i else 0) :
    jordanMul (∑ i, s i • p i) (∑ i, u i • p i) = ∑ i, (s i * u i) • p i := by
  rw [← jordanL_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, jordanL_apply, hp,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- The Jordan product of two combinations of a Jordan-orthogonal family of idempotents. -/
theorem jprod_frame {P : Fin 3 → Mat 3} (hP : ∀ i, P i ∈ Idem 3 8)
    (horth : ∀ i j, i ≠ j → jprod (P i) (P j) = 0) (s u : Fin 3 → ℝ) :
    jprod (∑ i, s i • P i) (∑ i, u i • P i) = ∑ i, (s i * u i) • P i := by
  have hH : ∀ i, P i ∈ Herm 3 8 := fun i => (hP i).1
  have hjp : ∀ i j, jordanMul (toAlb (P i)) (toAlb (P j)) =
      if i = j then toAlb (P i) else 0 := by
    intro i j
    have h1 : toMat (jordanMul (toAlb (P i)) (toAlb (P j))) = jprod (P i) (P j) :=
      (jprod_eq (hH i) (hH j)).symm
    split_ifs with h
    · subst h
      rw [← toAlb_toMat (jordanMul _ _), h1, (hP i).2.1]
    · rw [← toAlb_toMat (jordanMul _ _), h1, horth i j h, map_zero]
  rw [jprod_eq (herm_sum hH) (herm_sum hH)]
  simp only [map_sum, map_smul]
  rw [jordanMul_frame s u _ hjp, map_sum]
  simp only [map_smul, toMat_toAlb (hH _)]

/-! ### The spectral theorem -/

/-- The diagonal idempotent of `AlbertSequential.Albert` with a one in position `i`. -/
def diagE (i : Fin 3) : Alb := diagonalElement (Pi.single i (1 : ℝ))

theorem diagE_mul (i j : Fin 3) : jordanMul (diagE i) (diagE j) = if i = j then diagE i else 0 := by
  unfold diagE
  rw [diagonal_product]
  split_ifs with h
  · subst h
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · apply Prod.ext
    · funext k
      change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) k * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k = 0
      by_cases hk : k = i
      · subst hk; simp [Ne.symm h]
      · simp [hk]
    · rfl

theorem diagE_trace (i : Fin 3) : albertTrace (diagE i) = 1 := by
  unfold diagE; rw [diagonal_trace]; simp

/-- `diagonalElement` as a real-linear map. -/
def diagL : (Fin 3 → ℝ) →ₗ[ℝ] Alb where
  toFun := diagonalElement
  map_add' d e := by
    apply Prod.ext
    · rfl
    · funext k; exact (add_zero (0 : AlbertSequential.Octonion)).symm
  map_smul' r d := by
    apply Prod.ext
    · rfl
    · funext k; exact (smul_zero r).symm

theorem diagonal_eq_sum (t : Fin 3 → ℝ) : diagonalElement t = ∑ i, t i • diagE i := by
  have h1 : t = ∑ i, t i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single t]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  change diagL t = _
  conv_lhs => rw [h1]
  rw [map_sum]
  simp only [map_smul]
  rfl

theorem sum_diagE : ∑ i, diagE i = albertUnit := by
  have h := diagonal_eq_sum (fun _ => 1)
  simp only [one_smul] at h
  rw [← h]
  rfl

/-- **Spectral theorem** for octonionic Hermitian matrices of order three: every `A ∈ Herm 3 8`
is `∑ tᵢ Pᵢ` with real `tᵢ` and trace-one idempotents `Pᵢ`, pairwise orthogonal for `jprod` and
for `hinner`, summing to the identity matrix. (Freudenthal 1985; Faraut–Korányi, Theorem
III.1.2.) -/
theorem octSpectral {A : Mat 3} (hA : A ∈ Herm 3 8) :
    ∃ (t : Fin 3 → ℝ) (P : Fin 3 → Mat 3), (∀ i, P i ∈ Idem 3 8) ∧
      (∀ i j, i ≠ j → jprod (P i) (P j) = 0) ∧ (∀ i j, i ≠ j → hinner (P i) (P j) = 0) ∧
      ∑ i, P i = unitMat 3 ∧ A = ∑ i, t i • P i := by
  obtain ⟨g, t, hg⟩ := nativeDiagonalization (toAlb A)
  set h := nativeAutomorphismInverse g with hh
  have hx : toAlb A = h.linearEquiv (diagonalElement t) := by
    rw [hh, nativeAutomorphismInverse_apply, ← hg, LinearEquiv.symm_apply_apply]
  let P : Fin 3 → Mat 3 := fun i => toMat (h.linearEquiv (diagE i))
  have hPmul : ∀ i j, jprod (P i) (P j) = if i = j then P i else 0 := by
    intro i j
    simp only [P, ← toMat_jordanMul, ← h.preserves_product, diagE_mul]
    split_ifs <;> simp
  have hPorth : ∀ i j, i ≠ j → jprod (P i) (P j) = 0 := fun i j hij => by
    rw [hPmul]; simp [hij]
  have hPidem : ∀ i, P i ∈ Idem 3 8 := fun i =>
    ⟨toMat_mem _, by rw [hPmul]; simp,
      by simp only [P, htr_toMat, h.preserves_trace, diagE_trace]⟩
  refine ⟨t, P, hPidem, hPorth, fun i j hij => ?_, ?_, ?_⟩
  · rw [hinner_frame hPidem hPorth]; simp [hij]
  · simp only [P, ← map_sum, sum_diagE, h.preserves_unit, toMat_albertUnit]
  · rw [← toMat_toAlb hA, hx, diagonal_eq_sum]
    simp only [P, map_sum, map_smul]

/-! ### The cone of squares -/

/-- For a Jordan-orthogonal family of trace-one idempotents, `∑ tᵢ Pᵢ` lies in the positive cone
exactly when every `tᵢ ≥ 0`. -/
theorem mem_posCone_iff_coeffs {t : Fin 3 → ℝ} {P : Fin 3 → Mat 3} (hP : ∀ i, P i ∈ Idem 3 8)
    (horth : ∀ i j, i ≠ j → jprod (P i) (P j) = 0) :
    ∑ i, t i • P i ∈ PosCone 3 8 ↔ ∀ i, 0 ≤ t i := by
  constructor
  · intro hA i
    have h := hinner_nonneg hA (idem_mem_posCone (hP i))
    rw [hinner_sum_left] at h
    simp only [hinner_frame hP horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    exact h
  · intro ht
    have e := jprod_frame hP horth (fun i => Real.sqrt (t i)) (fun i => Real.sqrt (t i))
    simp only [Real.mul_self_sqrt (ht _)] at e
    rw [← e]
    exact jprod_self_mem_posCone (herm_sum fun i => (hP i).1)

/-- **The positive cone of `Herm 3 8`.** The closed convex cone generated by Jordan squares is
the set of Jordan squares of Hermitian matrices; it is closed and convex, contains `0`, and is
closed under addition and multiplication by nonnegative reals. (Faraut–Korányi, Theorem III.2.1.) -/
theorem squaresCone :
    PosCone 3 8 = {A | A ∈ Herm 3 8 ∧ ∃ B ∈ Herm 3 8, A = jprod B B} ∧
      IsClosed (PosCone 3 8) ∧ Convex ℝ (PosCone 3 8) ∧ (0 : Mat 3) ∈ PosCone 3 8 ∧
      (∀ A ∈ PosCone 3 8, ∀ B ∈ PosCone 3 8, A + B ∈ PosCone 3 8) ∧
      (∀ r : ℝ, 0 ≤ r → ∀ A ∈ PosCone 3 8, r • A ∈ PosCone 3 8) := by
  have hadd : ∀ A ∈ PosCone 3 8, ∀ B ∈ PosCone 3 8, A + B ∈ PosCone 3 8 := by
    intro A hA B hB
    rw [mem_posCone_iff] at hA hB ⊢
    exact ⟨(hermSub 3 8).add_mem hA.1 hB.1, by rw [map_add]; exact isPositive_add _ _ hA.2 hB.2⟩
  have hsmul : ∀ r : ℝ, 0 ≤ r → ∀ A ∈ PosCone 3 8, r • A ∈ PosCone 3 8 := by
    intro r hr A hA
    rw [mem_posCone_iff] at hA ⊢
    exact ⟨(hermSub 3 8).smul_mem r hA.1, by rw [map_smul]; exact isPositive_smul _ _ hr hA.2⟩
  refine ⟨?_, by rw [posCone_eq_dualSet]; exact isClosed_dualSet, ?_, ?_, hadd, hsmul⟩
  · ext A
    rw [mem_posCone_iff]
    constructor
    · rintro ⟨hA, y, hy⟩
      refine ⟨hA, toMat y, toMat_mem y, ?_⟩
      rw [← toMat_jordanMul, ← hy, toMat_toAlb hA]
    · rintro ⟨hA, B, hB, rfl⟩
      refine ⟨hA, toAlb B, ?_⟩
      rw [jprod_eq hB hB, toAlb_toMat]
  · intro A hA B hB a b ha hb _
    exact hadd _ (hsmul a ha A hA) _ (hsmul b hb B hB)
  · have h := jprod_self_mem_posCone (hermSub 3 8).zero_mem
    rwa [jprod_eq (hermSub 3 8).zero_mem (hermSub 3 8).zero_mem, map_zero, jordanMul_zero_left,
      map_zero] at h

/-- The trace is nonnegative on the cone and vanishes only at `0`. -/
theorem octTracePos {A : Mat 3} (hA : A ∈ PosCone 3 8) : 0 ≤ htr A ∧ (htr A = 0 ↔ A = 0) := by
  have h := mem_posCone_iff.mp hA
  rw [← toMat_toAlb h.1, htr_toMat]
  refine ⟨isPositive_trace_nonnegative _ h.2, ?_⟩
  rw [isPositive_trace_eq_zero _ h.2]
  constructor
  · intro h0; rw [h0, map_zero]
  · intro h0; rw [← toAlb_toMat (toAlb A), h0, map_zero]

/-! ### Self-duality -/

/-- **Self-duality of the cone of `Herm 3 8`.** A Hermitian `A` lies in the cone iff it pairs
nonnegatively with every element of the cone; trace-one idempotents pair nonnegatively; two cone
elements with zero pairing have zero Jordan product. (Faraut–Korányi, Theorem III.2.1.) -/
theorem octPair :
    (∀ A ∈ Herm 3 8, A ∈ PosCone 3 8 ↔ ∀ B ∈ PosCone 3 8, 0 ≤ hinner A B) ∧
      (∀ P ∈ Idem 3 8, ∀ Q ∈ Idem 3 8, 0 ≤ hinner P Q) ∧
      (∀ A ∈ PosCone 3 8, ∀ A' ∈ PosCone 3 8, hinner A A' = 0 → jprod A A' = 0) := by
  refine ⟨fun A hA => ⟨fun h B hB => hinner_nonneg h hB, fun h => ?_⟩,
    fun P hP Q hQ => hinner_nonneg (idem_mem_posCone hP) (idem_mem_posCone hQ), ?_⟩
  · rw [posCone_eq_dualSet]
    exact ⟨hA, fun Y hY => h _ (jprod_self_mem_posCone hY)⟩
  · intro A hA A' hA' h0
    obtain ⟨t, Q, hQ, horth, -, -, hA'eq⟩ := octSpectral (mem_posCone_iff.mp hA').1
    have ht : ∀ i, 0 ≤ t i := (mem_posCone_iff_coeffs hQ horth).mp (hA'eq ▸ hA')
    rw [hA'eq, hinner_sum_right] at h0
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (ht i) (hinner_nonneg hA (idem_mem_posCone (hQ i)))).mp h0
    have hAH := (mem_posCone_iff.mp hA).1
    have hzero : ∀ i, t i • jprod A (Q i) = 0 := by
      intro i
      rcases mul_eq_zero.mp (hterm i (Finset.mem_univ _)) with h | h
      · rw [h, zero_smul]
      · have hq : jordanMul (toAlb (Q i)) (toAlb (Q i)) = toAlb (Q i) := by
          rw [← toAlb_toMat (jordanMul _ _), ← jprod_eq (hQ i).1 (hQ i).1, (hQ i).2.1]
        have hpa : tracePairing (toAlb A) (toAlb (Q i)) = 0 := by
          rw [← hinner_toMat, toMat_toAlb hAH, toMat_toAlb (hQ i).1, h]
        have := (native_positive_zero_pairing_support _ _ hq (mem_posCone_iff.mp hA).2 hpa).1
        rw [jprod_eq hAH (hQ i).1, jordanMul_comm, this, map_zero, smul_zero]
    rw [hA'eq, jprod_eq hAH (herm_sum fun i => (hQ i).1)]
    change toMat (jordanL _ _) = 0
    simp only [map_sum, map_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hzero i
    rwa [jprod_eq hAH (hQ i).1] at this

end ProjectiveFaces.Albert
