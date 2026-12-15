module

public import ProjectiveFaces.Herm.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Frames, and the positive cone from a spectral package

For the Hermitian models `Herm n d` of the shared carrier:

* `hone n` is the identity matrix (unit `cone` on the diagonal; the default `1` of `Mat n` uses the
  componentwise unit of pairs and is never used);
* `IsFrame n d P`: `P 0, …, P (n-1)` are trace-one idempotents of `Herm n d`, pairwise orthogonal
  for the Jordan product, with sum the identity (a Jordan frame);
* `SpectralPackage n d` collects the facts proved separately for each model: the Jordan product
  preserves `Herm n d`, every Hermitian matrix is `∑ tᵢ Pᵢ` over a frame, the positive cone is a
  convex cone containing the trace-one idempotents, its elements pair nonnegatively with them, and
  idempotents orthogonal for the pairing are orthogonal for the Jordan product.

From a package we derive, for that model: positivity iff nonnegative spectral coefficients, the
positive cone as the nonnegative combinations of trace-one idempotents and as the dual of those
idempotents (so closed), positivity and definiteness of the trace on the cone, self-duality of the
cone for the pairing `hinner`, Jordan orthogonality of positive elements with zero pairing, the
trace-one section as the convex hull of the compact set of trace-one idempotents, and the latter as
its set of extreme points.

Reference: J. Faraut and A. Korányi, *Analysis on symmetric cones*, Oxford 1994, Theorem III.1.2
(spectral theorem) and Proposition III.1.5 (self-duality); for the matrix models also the
paper's Lemma 2.7(i)-(ii).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Spectral

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm

set_option linter.unusedSectionVars false

variable {n d : ℕ}

/-- The identity matrix: `cone` on the diagonal, zero elsewhere. -/
def hone (n : ℕ) : Mat n := fun i j => if i = j then cone else 0

/-- A Jordan frame of `Herm n d`: `n` trace-one idempotents, pairwise orthogonal for the Jordan
product, summing to the identity. -/
def IsFrame (n d : ℕ) (P : Fin n → Mat n) : Prop :=
  (∀ i, P i ∈ Idem n d) ∧ (∀ i j, i ≠ j → jprod (P i) (P j) = 0) ∧ ∑ i, P i = hone n

/-! ### Bilinearity of the Jordan product -/

theorem mmul_add_left (A B C : Mat n) : mmul (A + B) C = mmul A C + mmul B C := by
  funext i j; simp [mmul, Matrix.add_apply, cmul_add_left, Finset.sum_add_distrib]

theorem mmul_add_right (A B C : Mat n) : mmul A (B + C) = mmul A B + mmul A C := by
  funext i j; simp [mmul, Matrix.add_apply, cmul_add_right, Finset.sum_add_distrib]

theorem mmul_smul_left' (r : ℝ) (A B : Mat n) : mmul (r • A) B = r • mmul A B := by
  funext i j; simp [mmul, Matrix.smul_apply, cmul_smul_left, Finset.smul_sum]

theorem mmul_smul_right' (r : ℝ) (A B : Mat n) : mmul A (r • B) = r • mmul A B := by
  funext i j; simp [mmul, Matrix.smul_apply, cmul_smul_right, Finset.smul_sum]

theorem jprod_comm (A B : Mat n) : jprod A B = jprod B A := by
  simp [jprod, add_comm]

/-- The Jordan product as a real bilinear map. -/
def jprodL (n : ℕ) : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] Mat n :=
  LinearMap.mk₂ ℝ jprod
    (fun A B C => by
      simp only [jprod, mmul_add_left, mmul_add_right, smul_add]; abel)
    (fun r A B => by
      simp only [jprod, mmul_smul_left', mmul_smul_right', smul_add, smul_comm r])
    (fun A B C => by
      simp only [jprod, mmul_add_left, mmul_add_right, smul_add]; abel)
    (fun r A B => by
      simp only [jprod, mmul_smul_left', mmul_smul_right', smul_add, smul_comm r])

@[simp] theorem jprodL_apply (A B : Mat n) : jprodL n A B = jprod A B := rfl

theorem htr_zero : htr (0 : Mat n) = 0 := by simp [htr]

theorem htr_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (P : ι → Mat n) :
    htr (∑ i ∈ s, c i • P i) = ∑ i ∈ s, c i * htr (P i) := by
  rw [← htrL_apply, map_sum]; simp [map_smul]

theorem hinner_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ) (P : ι → Mat n) (B : Mat n) :
    hinner (∑ i ∈ s, c i • P i) B = ∑ i ∈ s, c i * hinner (P i) B := by
  rw [← hinnerBil_apply, map_sum, LinearMap.sum_apply]; simp

theorem hinner_sum_right {ι : Type*} (s : Finset ι) (c : ι → ℝ) (P : ι → Mat n) (B : Mat n) :
    hinner B (∑ i ∈ s, c i • P i) = ∑ i ∈ s, c i * hinner B (P i) := by
  rw [hinner_comm, hinner_sum_left]; simp [hinner_comm]

theorem jprod_sum_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → ℝ) (P : ι → Mat n)
    (b : κ → ℝ) (Q : κ → Mat n) :
    jprod (∑ i ∈ s, a i • P i) (∑ j ∈ t, b j • Q j) =
      ∑ i ∈ s, ∑ j ∈ t, (a i * b j) • jprod (P i) (Q j) := by
  simp only [← jprodL_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-! ### Topology -/

theorem continuous_coord_entry (i j : Fin n) (c : Fin 8) :
    Continuous fun A : Mat n => coord (A i j) c := by
  have h : Continuous coordL := LinearMap.continuous_of_finiteDimensional coordL
  exact (continuous_apply c).comp (h.comp ((continuous_apply j).comp (continuous_apply i)))

theorem continuous_hinner_self : Continuous fun A : Mat n => hinner A A := by
  unfold hinner
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun c _ => (continuous_coord_entry i j c).mul (continuous_coord_entry i j c)

theorem continuous_hinner_right (B : Mat n) : Continuous fun A : Mat n => hinner A B :=
  LinearMap.continuous_of_finiteDimensional ((hinnerBil n).flip B)

theorem continuous_htr : Continuous (htr : Mat n → ℝ) :=
  LinearMap.continuous_of_finiteDimensional (htrL n)

theorem isClosed_herm : IsClosed (Herm n d) :=
  (hermSub n d).isClosed_of_finiteDimensional

/-! ### Frames -/

theorem idem_herm {P : Mat n} (hP : P ∈ Idem n d) : P ∈ Herm n d := hP.1

theorem hinner_idem_self {P : Mat n} (hP : P ∈ Idem n d) : hinner P P = 1 := by
  rw [tracePair hP.1 hP.1, hP.2.1, hP.2.2]

theorem IsFrame.hinner_eq {P : Fin n → Mat n} (hP : IsFrame n d P) (i j : Fin n) :
    hinner (P i) (P j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact hinner_idem_self (hP.1 i)
  · rw [tracePair (hP.1 i).1 (hP.1 j).1, hP.2.1 i j h, htr_zero]

theorem IsFrame.hinner_sum_eq {P : Fin n → Mat n} (hP : IsFrame n d P) (t : Fin n → ℝ) (j : Fin n) :
    hinner (∑ i, t i • P i) (P j) = t j := by
  rw [hinner_sum_left]; simp [hP.hinner_eq]

theorem IsFrame.htr_sum_eq {P : Fin n → Mat n} (hP : IsFrame n d P) (t : Fin n → ℝ) :
    htr (∑ i, t i • P i) = ∑ i, t i := by
  rw [htr_sum]; simp [(hP.1 _).2.2]

theorem IsFrame.jprod_eq {P : Fin n → Mat n} (hP : IsFrame n d P) (i j : Fin n) :
    jprod (P i) (P j) = if i = j then P i else 0 := by
  split_ifs with h
  · subst h; exact (hP.1 i).2.1
  · exact hP.2.1 i j h

/-! ### The package -/

/-- The facts about one model from which Lemma 2.7(i) of the paper follows. -/
structure SpectralPackage (n d : ℕ) : Prop where
  jprod_mem : ∀ A ∈ Herm n d, ∀ B ∈ Herm n d, jprod A B ∈ Herm n d
  spectral : ∀ A ∈ Herm n d, ∃ (t : Fin n → ℝ) (P : Fin n → Mat n),
    IsFrame n d P ∧ A = ∑ i, t i • P i
  zero_mem : (0 : Mat n) ∈ PosCone n d
  add_mem : ∀ A ∈ PosCone n d, ∀ B ∈ PosCone n d, A + B ∈ PosCone n d
  smul_mem : ∀ t : ℝ, 0 ≤ t → ∀ A ∈ PosCone n d, t • A ∈ PosCone n d
  idem_mem : Idem n d ⊆ PosCone n d
  pair_nonneg : ∀ A ∈ PosCone n d, ∀ P ∈ Idem n d, 0 ≤ hinner A P
  idem_orth : ∀ P ∈ Idem n d, ∀ Q ∈ Idem n d, hinner P Q = 0 → jprod P Q = 0

namespace SpectralPackage

variable (pkg : SpectralPackage n d)
include pkg

theorem sum_mem {ι : Type*} (s : Finset ι) (c : ι → ℝ) (P : ι → Mat n)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hP : ∀ i ∈ s, P i ∈ Idem n d) :
    ∑ i ∈ s, c i • P i ∈ PosCone n d :=
  Finset.sum_induction _ (· ∈ PosCone n d) (fun a b ha hb => pkg.add_mem a ha b hb) pkg.zero_mem
    fun i hi => pkg.smul_mem _ (hc i hi) _ (pkg.idem_mem (hP i hi))

/-- Positivity is nonnegative pairing with every trace-one idempotent. -/
theorem mem_posCone_iff {A : Mat n} :
    A ∈ PosCone n d ↔ A ∈ Herm n d ∧ ∀ P ∈ Idem n d, 0 ≤ hinner A P := by
  refine ⟨fun h => ⟨h.1, fun P hP => pkg.pair_nonneg A h P hP⟩, fun ⟨hA, h⟩ => ?_⟩
  obtain ⟨t, P, hP, rfl⟩ := pkg.spectral A hA
  refine pkg.sum_mem _ _ _ (fun i _ => ?_) (fun i _ => hP.1 i)
  rw [← hP.hinner_sum_eq t i]; exact h _ (hP.1 i)

/-- Positivity is nonnegativity of the coefficients in one, equivalently every, spectral
decomposition. -/
theorem mem_posCone_iff_frame {A : Mat n} {t : Fin n → ℝ} {P : Fin n → Mat n}
    (hP : IsFrame n d P) (hA : A = ∑ i, t i • P i) : A ∈ PosCone n d ↔ ∀ i, 0 ≤ t i := by
  refine ⟨fun h i => ?_, fun h => hA ▸ pkg.sum_mem _ _ _ (fun i _ => h i) fun i _ => hP.1 i⟩
  rw [← hP.hinner_sum_eq t i, ← hA]; exact pkg.pair_nonneg A h _ (hP.1 i)

/-- Every positive element is `∑ tᵢ Pᵢ` over a frame with all `tᵢ ≥ 0`. -/
theorem spectral_pos {A : Mat n} (hA : A ∈ PosCone n d) :
    ∃ (t : Fin n → ℝ) (P : Fin n → Mat n), IsFrame n d P ∧ A = ∑ i, t i • P i ∧ ∀ i, 0 ≤ t i := by
  obtain ⟨t, P, hP, rfl⟩ := pkg.spectral A hA.1
  exact ⟨t, P, hP, rfl, (pkg.mem_posCone_iff_frame hP rfl).1 hA⟩

/-- The positive cone is the set of nonnegative combinations of trace-one idempotents. -/
theorem posCone_eq_combos :
    PosCone n d = {A | ∃ (m : ℕ) (c : Fin m → ℝ) (P : Fin m → Mat n),
      (∀ k, 0 ≤ c k) ∧ (∀ k, P k ∈ Idem n d) ∧ A = ∑ k, c k • P k} := by
  ext A
  refine ⟨fun h => ?_, fun ⟨m, c, P, hc, hP, hA⟩ =>
    hA ▸ pkg.sum_mem _ _ _ (fun k _ => hc k) fun k _ => hP k⟩
  obtain ⟨t, P, hP, rfl, ht⟩ := pkg.spectral_pos h
  exact ⟨n, t, P, ht, hP.1, rfl⟩

theorem convex_posCone : Convex ℝ (PosCone n d) := by
  intro A hA B hB a b ha hb _
  exact pkg.add_mem _ (pkg.smul_mem a ha A hA) _ (pkg.smul_mem b hb B hB)

theorem isClosed_posCone : IsClosed (PosCone n d) := by
  have : PosCone n d = Herm n d ∩ ⋂ P ∈ Idem n d, {A | 0 ≤ hinner A P} := by
    ext A; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact pkg.mem_posCone_iff
  rw [this]
  exact isClosed_herm.inter (isClosed_biInter fun P _ =>
    isClosed_le continuous_const (continuous_hinner_right P))

/-- The trace is nonnegative on the cone. -/
theorem htr_nonneg {A : Mat n} (hA : A ∈ PosCone n d) : 0 ≤ htr A := by
  obtain ⟨t, P, hP, rfl, ht⟩ := pkg.spectral_pos hA
  rw [hP.htr_sum_eq]; exact Finset.sum_nonneg fun i _ => ht i

/-- The trace vanishes on the cone only at zero. -/
theorem eq_zero_of_htr_eq_zero {A : Mat n} (hA : A ∈ PosCone n d) (h0 : htr A = 0) : A = 0 := by
  obtain ⟨t, P, hP, rfl, ht⟩ := pkg.spectral_pos hA
  rw [hP.htr_sum_eq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => ht i] at h0
  simp [h0]

/-- The pairing of two positive elements is nonnegative. -/
theorem hinner_nonneg {A B : Mat n} (hA : A ∈ PosCone n d) (hB : B ∈ PosCone n d) :
    0 ≤ hinner A B := by
  obtain ⟨t, P, hP, rfl, ht⟩ := pkg.spectral_pos hB
  rw [hinner_sum_right]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (pkg.pair_nonneg A hA _ (hP.1 i))

/-- Self-duality: a Hermitian matrix is positive iff it pairs nonnegatively with the cone. -/
theorem mem_posCone_iff_dual {A : Mat n} (hA : A ∈ Herm n d) :
    A ∈ PosCone n d ↔ ∀ B ∈ PosCone n d, 0 ≤ hinner A B :=
  ⟨fun h _ hB => pkg.hinner_nonneg h hB, fun h =>
    pkg.mem_posCone_iff.2 ⟨hA, fun P hP => h P (pkg.idem_mem hP)⟩⟩

/-- Two positive elements with zero pairing have zero Jordan product. -/
theorem jprod_eq_zero {A B : Mat n} (hA : A ∈ PosCone n d) (hB : B ∈ PosCone n d)
    (h0 : hinner A B = 0) : jprod A B = 0 := by
  obtain ⟨t, P, hP, rfl, ht⟩ := pkg.spectral_pos hA
  obtain ⟨s, Q, hQ, rfl, hs⟩ := pkg.spectral_pos hB
  rw [jprod_sum_sum]
  rw [hinner_sum_left] at h0
  simp_rw [hinner_sum_right] at h0
  simp_rw [Finset.mul_sum] at h0
  have hterm : ∀ i j, 0 ≤ t i * (s j * hinner (P i) (Q j)) := fun i j =>
    mul_nonneg (ht i) (mul_nonneg (hs j) (pkg.pair_nonneg _ (pkg.idem_mem (hP.1 i)) _ (hQ.1 j)))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j] at h0
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm i j).1 (h0 i (Finset.mem_univ _))
    j (Finset.mem_univ _)
  rcases mul_eq_zero.1 hij with h | h
  · simp [h]
  rcases mul_eq_zero.1 h with h | h
  · simp [h]
  rw [pkg.idem_orth _ (hP.1 i) _ (hQ.1 j) h, smul_zero]

/-! ### The trace-one section -/

theorem idem_subset_st : Idem n d ⊆ St n d := fun _ hP => ⟨pkg.idem_mem hP, hP.2.2⟩

theorem convex_st : Convex ℝ (St n d) := by
  intro A hA B hB a b ha hb hab
  refine ⟨pkg.convex_posCone hA.1 hB.1 ha hb hab, ?_⟩
  rw [← htrL_apply, map_add, map_smul, map_smul]
  simp [hA.2, hB.2, hab]

theorem isClosed_st : IsClosed (St n d) :=
  pkg.isClosed_posCone.inter (isClosed_eq continuous_htr continuous_const)

/-- `St n d` is the convex hull of the trace-one idempotents. -/
theorem st_eq_convexHull : St n d = convexHull ℝ (Idem n d) := by
  refine le_antisymm (fun A hA => ?_) (convexHull_min pkg.idem_subset_st pkg.convex_st)
  obtain ⟨t, P, hP, rfl, ht⟩ := pkg.spectral_pos hA.1
  have h1 : ∑ i, t i = 1 := by rw [← hP.htr_sum_eq]; exact hA.2
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => ht i) h1
    fun i _ => subset_convexHull ℝ _ (hP.1 i)

/-- On the section, `hinner A A ≤ 1`, with equality exactly at the trace-one idempotents. -/
theorem hinner_self_le_one {A : Mat n} (hA : A ∈ St n d) : hinner A A ≤ 1 := by
  obtain ⟨t, P, hP, rfl, ht⟩ := pkg.spectral_pos hA.1
  have h1 : ∑ i, t i = 1 := by rw [← hP.htr_sum_eq]; exact hA.2
  rw [hinner_sum_right]; simp_rw [hP.hinner_sum_eq]
  calc ∑ i, t i * t i ≤ ∑ i, t i * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (h1 ▸ Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)) (ht i)
    _ = 1 := by simp [h1]

/-- For trace-one idempotents `P`, `Q`: `1 - ⟨P, Q⟩ = ‖P - Q‖² / 2`. -/
theorem one_sub_hinner_idem {P Q : Mat n} (hP : P ∈ Idem n d) (hQ : Q ∈ Idem n d) :
    1 - hinner P Q = hinner (P - Q) (P - Q) / 2 := by
  have h := hinner_idem_self hP; have h' := hinner_idem_self hQ
  simp only [← hinnerBil_apply, map_sub, LinearMap.sub_apply] at h h' ⊢
  have hc : hinnerBil n Q P = hinnerBil n P Q := hinner_comm Q P
  rw [h, h', hc]; ring

/-- The functional `1 - ⟨P, ·⟩` is nonnegative on the section. -/
theorem hinner_le_one {P A : Mat n} (hP : P ∈ Idem n d) (hA : A ∈ St n d) : hinner P A ≤ 1 := by
  obtain ⟨t, Q, hQ, rfl, ht⟩ := pkg.spectral_pos hA.1
  have h1 : ∑ i, t i = 1 := by rw [← hQ.htr_sum_eq]; exact hA.2
  rw [hinner_sum_right]
  calc ∑ i, t i * hinner P (Q i) ≤ ∑ i, t i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by
          have := one_sub_hinner_idem pkg hP (hQ.1 i)
          have := hinner_self_nonneg (P - Q i); linarith) (ht i)
    _ = 1 := by simp [h1]

/-- Exposure: a point of the section pairing to one with a trace-one idempotent equals it. -/
theorem eq_of_hinner_eq_one {P A : Mat n} (hP : P ∈ Idem n d) (hA : A ∈ St n d)
    (h : hinner P A = 1) : A = P := by
  obtain ⟨t, Q, hQ, rfl, ht⟩ := pkg.spectral_pos hA.1
  have h1 : ∑ i, t i = 1 := by rw [← hQ.htr_sum_eq]; exact hA.2
  rw [hinner_sum_right] at h
  have hz : ∑ i, t i * (1 - hinner P (Q i)) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h1, h, sub_self]
  have hnn : ∀ i, 0 ≤ t i * (1 - hinner P (Q i)) := fun i => mul_nonneg (ht i) (by
    rw [one_sub_hinner_idem pkg hP (hQ.1 i)]; exact div_nonneg (hinner_self_nonneg _) two_pos.le)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hz
  have hQP : ∀ i, t i ≠ 0 → Q i = P := fun i hti => by
    have := hi i (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hti
    rw [one_sub_hinner_idem pkg hP (hQ.1 i)] at h
    have : hinner (P - Q i) (P - Q i) = 0 := by linarith
    exact (sub_eq_zero.1 (hinner_self_eq_zero.1 this)).symm
  calc ∑ i, t i • Q i = ∑ i, t i • P := Finset.sum_congr rfl fun i _ => by
        by_cases hti : t i = 0
        · simp [hti]
        · rw [hQP i hti]
    _ = P := by rw [← Finset.sum_smul, h1, one_smul]

/-- The trace-one idempotents are exactly the points of the section with `⟨A, A⟩ = 1`. -/
theorem idem_eq_st_inter : Idem n d = St n d ∩ {A | hinner A A = 1} := by
  ext A
  refine ⟨fun h => ⟨pkg.idem_subset_st h, hinner_idem_self h⟩, fun ⟨hA, h1⟩ => ?_⟩
  obtain ⟨t, Q, hQ, hAQ, ht⟩ := pkg.spectral_pos hA.1
  have hs : ∑ i, t i = 1 := by rw [← hQ.htr_sum_eq, ← hAQ]; exact hA.2
  -- some coefficient is positive; pair with its idempotent
  have hsq : ∑ i, t i * t i = 1 := by
    rw [← h1, hAQ, hinner_sum_right]; simp_rw [hQ.hinner_sum_eq]
  have : ∃ i, t i = 1 := by
    by_contra hne
    push Not at hne
    have hlt : ∀ i, t i * t i ≤ t i := fun i => by
      have : t i ≤ 1 := hs ▸ Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)
      nlinarith [ht i]
    have hstrict : ∀ i, 0 < t i → t i * t i < t i := fun i hi => by
      have : t i ≤ 1 := hs ▸ Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)
      have : t i < 1 := lt_of_le_of_ne this (hne i)
      nlinarith
    obtain ⟨i, hi⟩ : ∃ i, 0 < t i := by
      by_contra hc; push Not at hc
      have : ∑ i, t i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hc i) (ht i)
      linarith
    have := Finset.sum_lt_sum (fun j _ => hlt j) ⟨i, Finset.mem_univ _, hstrict i hi⟩
    linarith
  obtain ⟨i, hi⟩ := this
  have hPA : hinner (Q i) A = 1 := by rw [hAQ, hinner_comm, hQ.hinner_sum_eq, hi]
  rw [pkg.eq_of_hinner_eq_one (hQ.1 i) hA hPA]; exact hQ.1 i

end SpectralPackage

/-! ### Compactness -/

theorem norm_sq_le_csq (x : Coef) : ‖x‖ ^ 2 ≤ csq x := by
  have h1 := Quaternion.normSq_eq_norm_mul_self x.1
  have h2 := Quaternion.normSq_eq_norm_mul_self x.2
  have hc : csq x = Quaternion.normSq x.1 + Quaternion.normSq x.2 := by
    rw [csq, cip_eq, Quaternion.normSq_def', Quaternion.normSq_def']; ring
  rw [Prod.norm_def, hc, h1, h2]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]; nlinarith [norm_nonneg x.1]
  · rw [max_eq_left h]; nlinarith [norm_nonneg x.2]

theorem csq_le_hinner_self (A : Mat n) (i j : Fin n) : csq (A i j) ≤ hinner A A := by
  rw [hinner_eq]
  have hnn : ∀ i j, 0 ≤ cip (A i j) (A i j) := fun i j => csq_nonneg _
  calc csq (A i j) ≤ ∑ j', cip (A i j') (A i j') :=
        Finset.single_le_sum (f := fun j' => cip (A i j') (A i j')) (fun j' _ => hnn i j')
          (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', cip (A i' j') (A i' j') :=
        Finset.single_le_sum (f := fun i' => ∑ j', cip (A i' j') (A i' j'))
          (fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' j') (Finset.mem_univ i)

theorem isCompact_hinner_le_one : IsCompact {A : Mat n | hinner A A ≤ 1} := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : Coef) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset (isClosed_le continuous_hinner_self continuous_const) ?_
  intro A hA i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := (norm_sq_le_csq (A i j)).trans ((csq_le_hinner_self A i j).trans hA)
  nlinarith [norm_nonneg (A i j)]

namespace SpectralPackage

variable (pkg : SpectralPackage n d)
include pkg

theorem isCompact_st : IsCompact (St n d) :=
  isCompact_hinner_le_one.of_isClosed_subset pkg.isClosed_st fun _ hA => pkg.hinner_self_le_one hA

theorem isCompact_idem : IsCompact (Idem n d) := by
  rw [pkg.idem_eq_st_inter]
  exact pkg.isCompact_st.inter_right (isClosed_eq continuous_hinner_self continuous_const)

/-- The extreme points of the section are exactly the trace-one idempotents. -/
theorem extremePoints_st : Set.extremePoints ℝ (St n d) = Idem n d := by
  refine le_antisymm ?_ fun P hP => mem_extremePoints.2 ⟨pkg.idem_subset_st hP, fun A hA B hB hP' => ?_⟩
  · rw [pkg.st_eq_convexHull]; exact extremePoints_convexHull_subset
  · obtain ⟨a, b, ha, hb, hab, hx⟩ := hP'
    have hA1 := pkg.hinner_le_one hP hA
    have hB1 := pkg.hinner_le_one hP hB
    have hsum : hinner P (a • A + b • B) = 1 := by rw [hx]; exact hinner_idem_self hP
    simp only [← hinnerBil_apply, map_add, map_smul, smul_eq_mul] at hsum
    simp only [hinnerBil_apply] at hsum
    have hA' : hinner P A = 1 := by nlinarith
    have hB' : hinner P B = 1 := by nlinarith
    exact ⟨pkg.eq_of_hinner_eq_one hP hA hA', pkg.eq_of_hinner_eq_one hP hB hB'⟩

end SpectralPackage

end ProjectiveFaces.Spectral
