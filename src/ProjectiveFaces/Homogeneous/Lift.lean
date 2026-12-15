module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The lifted cone of a convex set

For a set `K` in a real vector space `V`, place `K` at height one in `ℝ × V` by `x ↦ (1, x)` and
take the cone `C(K)` of all finite nonnegative combinations of the lifted points. For convex `K`
this is `{0} ∪ {t • (1, x) : t > 0, x ∈ K}`; lifting the empty set gives `{0}`. The slice of `C(K)`
at height one recovers `K`; for nonempty compact convex `K` the cone is closed, convex and pointed,
and its linear span has dimension `dim K + 1`.
-/

@[expose] public section

namespace ProjectiveFaces.Homogeneous

open Set Module
open scoped Pointwise

variable {V : Type*}

/-- The lift `x ↦ (1, x)` of `V` to height one in `ℝ × V`. -/
def liftPt (x : V) : ℝ × V := (1, x)

@[simp] theorem liftPt_fst (x : V) : (liftPt x).1 = 1 := rfl
@[simp] theorem liftPt_snd (x : V) : (liftPt x).2 = x := rfl

theorem liftPt_injective : Function.Injective (liftPt : V → ℝ × V) :=
  fun _ _ h => congrArg Prod.snd h

variable [AddCommGroup V] [Module ℝ V]

/-- The lifted cone `C(K)`: all finite sums of nonnegative multiples of the lifts `(1, x)`,
`x ∈ K`. -/
def liftCone (K : Set V) : PointedCone ℝ (ℝ × V) := PointedCone.hull ℝ (liftPt '' K)

theorem liftPt_mem_liftCone {K : Set V} {x : V} (hx : x ∈ K) : liftPt x ∈ liftCone K :=
  PointedCone.subset_hull (mem_image_of_mem _ hx)

theorem liftCone_mono {K L : Set V} (h : K ⊆ L) : liftCone K ≤ liftCone L :=
  Submodule.span_mono (image_mono h)

/-- Lifting the empty set gives the zero cone `{0}`. -/
theorem liftCone_empty : liftCone (∅ : Set V) = ⊥ := by
  simp [liftCone, PointedCone.hull]

theorem smul_liftPt_mem {K : Set V} {t : ℝ} (ht : 0 ≤ t) {x : V} (hx : x ∈ K) :
    t • liftPt x ∈ liftCone K := by
  exact (liftCone K).smul_mem ht (liftPt_mem_liftCone hx)

/-- For convex `K`, every element of `C(K)` is `0` or `t • (1, x)` with `t > 0` and `x ∈ K`. -/
theorem mem_liftCone {K : Set V} (hK : Convex ℝ K) {p : ℝ × V} :
    p ∈ liftCone K ↔ p = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ x ∈ K, p = t • liftPt x := by
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨x, hx, rfl⟩ := hq
      exact Or.inr ⟨1, one_pos, x, hx, by simp⟩
    | zero => exact Or.inl rfl
    | add q r _ _ hq hr =>
      rcases hq with rfl | ⟨t, ht, x, hx, rfl⟩
      · simpa using hr
      rcases hr with rfl | ⟨s, hs, y, hy, rfl⟩
      · simp only [add_zero]
        exact Or.inr ⟨t, ht, x, hx, rfl⟩
      refine Or.inr ⟨t + s, by positivity, (t / (t + s)) • x + (s / (t + s)) • y,
        hK hx hy (by positivity) (by positivity) (by rw [← add_div]; exact div_self (by positivity)),
        ?_⟩
      have hts : t + s ≠ 0 := by positivity
      ext
      · simp
      · simp only [liftPt, Prod.smul_mk, Prod.snd_add, smul_add, smul_smul]
        rw [mul_div_cancel₀ _ hts, mul_div_cancel₀ _ hts]
    | smul c q _ hq =>
      rcases hq with rfl | ⟨t, ht, x, hx, rfl⟩
      · simp
      rcases eq_or_lt_of_le c.2 with hc | hc
      · left
        have : c = 0 := Subtype.ext hc.symm
        simp [this]
      · right
        refine ⟨c * t, mul_pos hc ht, x, hx, ?_⟩
        rw [mul_smul]
        rfl
  · rintro (rfl | ⟨t, ht, x, hx, rfl⟩)
    · exact zero_mem _
    · exact smul_liftPt_mem ht.le hx

/-- For nonempty convex `K`, `C(K) = {t • (1, x) : t ≥ 0, x ∈ K}`. -/
theorem mem_liftCone_of_nonempty {K : Set V} (hK : Convex ℝ K) (hne : K.Nonempty) {p : ℝ × V} :
    p ∈ liftCone K ↔ ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ K, p = t • liftPt x := by
  rw [mem_liftCone hK]
  constructor
  · rintro (rfl | ⟨t, ht, x, hx, rfl⟩)
    · obtain ⟨x, hx⟩ := hne
      exact ⟨0, le_rfl, x, hx, by simp⟩
    · exact ⟨t, ht.le, x, hx, rfl⟩
  · rintro ⟨t, ht, x, hx, rfl⟩
    rcases eq_or_lt_of_le ht with rfl | ht
    · simp
    · exact Or.inr ⟨t, ht, x, hx, rfl⟩

/-- **`ray_norm`.** A nonzero element `p` of `C(K)` has positive height `p.1`, its normalization
`p.2 / p.1` lies in `K`, and `p = p.1 • (1, p.2 / p.1)`. -/
theorem ray_norm {K : Set V} (hK : Convex ℝ K) {p : ℝ × V} (hp : p ∈ liftCone K) (h0 : p ≠ 0) :
    0 < p.1 ∧ p.1⁻¹ • p.2 ∈ K ∧ p = p.1 • liftPt (p.1⁻¹ • p.2) := by
  rcases (mem_liftCone hK).1 hp with h | ⟨t, ht, x, hx, rfl⟩
  · exact absurd h h0
  · have h1 : (t • liftPt x).1 = t := by simp [liftPt]
    have h2 : (t • liftPt x).2 = t • x := by simp [liftPt]
    rw [h1, h2, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    exact ⟨ht, hx, rfl⟩

/-- The height of every element of `C(K)` is nonnegative. -/
theorem fst_nonneg_of_mem_liftCone {K : Set V} (hK : Convex ℝ K) {p : ℝ × V}
    (hp : p ∈ liftCone K) : 0 ≤ p.1 := by
  rcases (mem_liftCone hK).1 hp with rfl | ⟨t, ht, x, hx, rfl⟩
  · simp
  · simp [liftPt, ht.le]

/-- An element of `C(K)` of height zero is zero. -/
theorem eq_zero_of_fst_eq_zero {K : Set V} (hK : Convex ℝ K) {p : ℝ × V} (hp : p ∈ liftCone K)
    (h : p.1 = 0) : p = 0 := by
  by_contra h0
  exact (ray_norm hK hp h0).1.ne' h

/-- **`slice`.** The slice of `C(K)` at height one is `K`: `(1, x) ∈ C(K) ↔ x ∈ K`. -/
theorem slice {K : Set V} (hK : Convex ℝ K) : liftPt ⁻¹' (liftCone K : Set (ℝ × V)) = K := by
  ext x
  refine ⟨fun hx => ?_, fun hx => liftPt_mem_liftCone hx⟩
  have h := ray_norm hK hx (by simp [liftPt, Prod.ext_iff])
  simpa using h.2.1

/-- The cone `C(K)` is pointed (salient): it contains no nonzero opposite pair. -/
theorem liftCone_salient {K : Set V} (hK : Convex ℝ K) {p : ℝ × V} (hp : p ∈ liftCone K)
    (hn : -p ∈ liftCone K) : p = 0 := by
  have h1 := fst_nonneg_of_mem_liftCone hK hp
  have h2 := fst_nonneg_of_mem_liftCone hK hn
  simp only [Prod.fst_neg, Left.nonneg_neg_iff] at h2
  exact eq_zero_of_fst_eq_zero hK hp (le_antisymm h2 h1)

/-- The cone `C(K)` is convex. -/
theorem liftCone_convex (K : Set V) : Convex ℝ (liftCone K : Set (ℝ × V)) :=
  (liftCone K).convex

/-- The linear span of the cone `C(K)` is the linear span of the lifted points. -/
theorem span_liftCone (K : Set V) :
    Submodule.span ℝ (liftCone K : Set (ℝ × V)) = Submodule.span ℝ (liftPt '' K) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    exact (PointedCone.hull_le_span ℝ _)
  · exact Submodule.span_mono PointedCone.subset_hull

section Topology

variable [TopologicalSpace V] [ContinuousSMul ℝ V] [T2Space V]

/-- For compact convex `K`, the cone `C(K)` is closed. -/
theorem liftCone_isClosed {K : Set V} (hKc : IsCompact K) (hK : Convex ℝ K) :
    IsClosed (liftCone K : Set (ℝ × V)) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [liftCone_empty]
    simp
  refine isClosed_of_closure_subset fun p hp => ?_
  set U : Set (ℝ × V) := {q | q.1 < p.1 + 1}
  have hU : IsOpen U := isOpen_lt continuous_fst continuous_const
  have hpU : p ∈ U := by simp [U]
  have hsub : (liftCone K : Set (ℝ × V)) ∩ U ⊆
      (fun q : ℝ × V => q.1 • liftPt q.2) '' (Icc 0 (p.1 + 1) ×ˢ K) := by
    rintro q ⟨hq, hqU⟩
    obtain ⟨t, ht, x, hx, rfl⟩ := (mem_liftCone_of_nonempty hK hne).1 hq
    refine ⟨(t, x), ⟨⟨ht, ?_⟩, hx⟩, rfl⟩
    simp only [U, mem_ofPred_eq, Prod.smul_fst, liftPt_fst, smul_eq_mul, mul_one] at hqU
    exact hqU.le
  have hcomp : IsCompact ((fun q : ℝ × V => q.1 • liftPt q.2) '' (Icc 0 (p.1 + 1) ×ˢ K)) :=
    (isCompact_Icc.prod hKc).image (by unfold liftPt; fun_prop)
  have h1 : p ∈ closure ((liftCone K : Set (ℝ × V)) ∩ U) := by
    have := hU.inter_closure ⟨hpU, hp⟩
    rwa [inter_comm] at this
  have h2 := closure_mono hsub h1
  rw [hcomp.isClosed.closure_eq] at h2
  obtain ⟨⟨t, x⟩, ⟨⟨ht, -⟩, hx⟩, rfl⟩ := h2
  exact smul_liftPt_mem ht hx

end Topology

/-- The span of the lifted points of `K ∋ x₀` is the line through `(1, x₀)` plus `{0} × dir K`. -/
theorem span_liftPt_eq_sup {K : Set V} {x₀ : V} (hx₀ : x₀ ∈ K) :
    Submodule.span ℝ (liftPt '' K) =
      Submodule.span ℝ {liftPt x₀} ⊔ (vectorSpan ℝ K).map (LinearMap.inr ℝ ℝ V) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have : liftPt x = liftPt x₀ + LinearMap.inr ℝ ℝ V (x - x₀) := by
      ext <;> simp [liftPt]
    rw [this]
    exact Submodule.add_mem_sup (Submodule.subset_span rfl)
      (Submodule.mem_map_of_mem (vsub_mem_vectorSpan ℝ hx hx₀))
  · refine sup_le (Submodule.span_le.2 ?_) ?_
    · rintro _ rfl
      exact Submodule.subset_span ⟨x₀, hx₀, rfl⟩
    · rw [vectorSpan_def, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      have : LinearMap.inr ℝ ℝ V (x -ᵥ y) = liftPt x - liftPt y := by
        ext <;> simp [liftPt]
      rw [this]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
        (Submodule.subset_span ⟨y, hy, rfl⟩)

/-- If `(1, x)` lies in the span of the lifted points of `K`, then `x` lies in the affine hull of
`K`. -/
theorem mem_affineSpan_of_liftPt_mem_span {K : Set V} {x : V}
    (h : liftPt x ∈ Submodule.span ℝ (liftPt '' K)) : x ∈ affineSpan ℝ K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [image_empty, Submodule.span_empty, Submodule.mem_bot] at h
    simp [liftPt, Prod.ext_iff] at h
  rw [span_liftPt_eq_sup hx₀, Submodule.mem_sup] at h
  obtain ⟨a, ha, b, hb, hab⟩ := h
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hb
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  simp [liftPt] at h1 h2
  subst h1
  rw [one_smul] at h2
  rw [← h2, add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (by rwa [direction_affineSpan])
    (subset_affineSpan ℝ K hx₀)

/-- **`lift_span`.** For nonempty `K`, the linear span of the lifted points has dimension
`dim K + 1`, where `dim K` is the dimension of the affine hull. -/
theorem lift_span [FiniteDimensional ℝ V] {K : Set V} (hne : K.Nonempty) :
    finrank ℝ (Submodule.span ℝ (liftPt '' K)) = finrank ℝ (vectorSpan ℝ K) + 1 := by
  obtain ⟨x₀, hx₀⟩ := hne
  set W := vectorSpan ℝ K
  set A : Submodule ℝ (ℝ × V) := Submodule.span ℝ {liftPt x₀}
  set B : Submodule ℝ (ℝ × V) := W.map (LinearMap.inr ℝ ℝ V)
  have hspan : Submodule.span ℝ (liftPt '' K) = A ⊔ B := span_liftPt_eq_sup hx₀
  have hinf : A ⊓ B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro p ⟨hpA, hpB⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hpA
    obtain ⟨w, -, hw⟩ := Submodule.mem_map.1 hpB
    have h1 : c = 0 := by
      have := congrArg Prod.fst hw
      simpa [liftPt] using this.symm
    simp [h1]
  have hA : finrank ℝ A = 1 := finrank_span_singleton (by simp [liftPt, Prod.ext_iff])
  have hB : finrank ℝ B = finrank ℝ W :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ LinearMap.inr_injective W).symm
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hinf, finrank_bot, add_zero, hA, hB] at this
  rw [hspan, this, add_comm]

end ProjectiveFaces.Homogeneous
