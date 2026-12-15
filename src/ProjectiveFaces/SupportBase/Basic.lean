module

public import ProjectiveFaces.Canonical.Local
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Normalized supporting functionals and their zeros

Let `K ⊆ ℝ^N` be a convex body and `c` a point. Affine functions on `ℝ^N` are coefficient pairs
`e = (a, w) ∈ ℝ × ℝ^N` evaluated by `affEval e x = a + ∑ wᵢ xᵢ`; `linEval e v = ∑ wᵢ vᵢ` is the
linear part. This file sets up:

* `IsSupport K c e`: `e` is a *normalized supporting functional*: nonnegative on `K`, equal to one
  at `c`, and vanishing at some point of `K`;
* `supportAt K c p`: the normalized supports vanishing at `p`;
* `zeros K e`: the extreme points of `K` at which `e` vanishes (the set `Z(e)`);
* `SharedSupport K c p q`: some member of the family `E = supportFamily K c` vanishes at `p` and
  at `q`;
* `NearPairs K c`: some neighbourhood of the diagonal of `M × M`, `M` the extreme points, has the
  property that each of its pairs of distinct points shares a support.

Main facts: `fullFamily` (`E` is exactly the set of normalized supports with two distinct zeros
on `M`), `zeros_nonempty` (every normalized support of a compact convex set vanishes at an extreme
point, by the Krein–Milman theorem), `nearPairs` (for compact `M`, the neighbourhood condition is
equivalent to a uniform distance bound), `pos_of_interior` (a nonnegative affine function that is
not zero on `K` is positive at interior points).

Reference: the Krein–Milman theorem, M. Krein and D. Milman, *On extreme points of regular convex
sets*, Studia Math. 9 (1940) 133–138; for supporting hyperplanes, R. T. Rockafellar, *Convex
analysis*, Princeton 1970, §11 and Theorem 18.5.
-/

@[expose] public section

namespace ProjectiveFaces.SupportBase

open Set ProjectiveFacesTargets

variable {N : ℕ}

/-! ### Evaluation of affine functions -/

/-- The linear part `v ↦ ∑ wᵢ vᵢ` of the affine function with coefficients `e = (a, w)`. -/
def linEval (e : ℝ × U N) (v : U N) : ℝ := ∑ i, e.2 i * v i

theorem affEval_eq (e : ℝ × U N) (x : U N) : affEval e x = e.1 + linEval e x := rfl

theorem linEval_add (e : ℝ × U N) (v w : U N) : linEval e (v + w) = linEval e v + linEval e w := by
  simp [linEval, mul_add, Finset.sum_add_distrib]

theorem linEval_smul (e : ℝ × U N) (t : ℝ) (v : U N) : linEval e (t • v) = t * linEval e v := by
  simp [linEval, Finset.mul_sum]; ring_nf; simp [mul_comm, mul_left_comm]

theorem linEval_sub (e : ℝ × U N) (v w : U N) : linEval e (v - w) = linEval e v - linEval e w := by
  simp [linEval, mul_sub, Finset.sum_sub_distrib]

theorem linEval_zero (e : ℝ × U N) : linEval e 0 = 0 := by simp [linEval]

theorem affEval_add_vec (e : ℝ × U N) (x v : U N) :
    affEval e (x + v) = affEval e x + linEval e v := by
  rw [affEval_eq, affEval_eq, linEval_add]; ring

theorem affEval_sub (e : ℝ × U N) (x y : U N) : affEval e x - affEval e y = linEval e (x - y) := by
  rw [affEval_eq, affEval_eq, linEval_sub]; ring

theorem affEval_add_left (e e' : ℝ × U N) (x : U N) :
    affEval (e + e') x = affEval e x + affEval e' x := by
  simp only [affEval, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem affEval_smul_left (t : ℝ) (e : ℝ × U N) (x : U N) :
    affEval (t • e) x = t * affEval e x := by
  simp only [affEval, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, mul_assoc]

theorem affEval_sub_left (e e' : ℝ × U N) (x : U N) :
    affEval (e - e') x = affEval e x - affEval e' x := by
  have h := affEval_add_left e' (e - e') x
  rw [add_sub_cancel] at h; linarith

/-- Evaluation at `x` as a continuous linear functional on the coefficient space. -/
noncomputable def evalAt (x : U N) : (ℝ × U N) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => affEval e x
      map_add' := fun e e' => affEval_add_left e e' x
      map_smul' := fun t e => by simp [affEval_smul_left] }

@[simp] theorem evalAt_apply (x : U N) (e : ℝ × U N) : evalAt x e = affEval e x := rfl

theorem continuous_affEval : Continuous fun z : (ℝ × U N) × U N => affEval z.1 z.2 := by
  unfold affEval; fun_prop

/-- An affine function is determined by its values. -/
theorem affEval_ext {e e' : ℝ × U N} (h : ∀ x, affEval e x = affEval e' x) : e = e' := by
  have h0 : e.1 = e'.1 := by simpa [affEval] using h 0
  refine Prod.ext h0 (funext fun i => ?_)
  have := h (Pi.single i 1)
  simp only [affEval, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at this
  linarith

/-! ### Supports and their zeros -/

/-- `e` is a normalized supporting functional of `K` at the normalizing point `c`: nonnegative on
`K`, equal to one at `c`, and vanishing at some point of `K`. -/
def IsSupport (K : Set (U N)) (c : U N) (e : ℝ × U N) : Prop :=
  (∀ x ∈ K, 0 ≤ affEval e x) ∧ affEval e c = 1 ∧ ∃ x ∈ K, affEval e x = 0

/-- The normalized supports vanishing at `p` (the set `D_p`). -/
def supportAt (K : Set (U N)) (c p : U N) : Set (ℝ × U N) :=
  {e | IsSupport K c e ∧ affEval e p = 0}

/-- The zeros of `e` among the extreme points of `K` (the set `Z(e)`). -/
def zeros (K : Set (U N)) (e : ℝ × U N) : Set (U N) :=
  K.extremePoints ℝ ∩ {x | affEval e x = 0}

/-- `p` and `q` share a support: some member of `E = supportFamily K c` vanishes at both. -/
def SharedSupport (K : Set (U N)) (c p q : U N) : Prop :=
  ∃ ε ∈ supportFamily K c, affEval ε p = 0 ∧ affEval ε q = 0

/-- Some neighbourhood of the diagonal of `M × M`, `M` the extreme points of `K`, has each of its
pairs of distinct points sharing a support. This is hypothesis (a) of the theorem on nearby
supports, written exactly as there. -/
def NearPairs (K : Set (U N)) (c : U N) : Prop :=
  ∃ O : Set (U N × U N), IsOpen O ∧ (∀ p ∈ Set.extremePoints ℝ K, (p, p) ∈ O) ∧
    ∀ p ∈ Set.extremePoints ℝ K, ∀ q ∈ Set.extremePoints ℝ K, (p, q) ∈ O → p ≠ q →
      ∃ ε ∈ supportFamily K c, affEval ε p = 0 ∧ affEval ε q = 0

theorem mem_supportAt {K : Set (U N)} {c p : U N} {e : ℝ × U N} :
    e ∈ supportAt K c p ↔ IsSupport K c e ∧ affEval e p = 0 := Iff.rfl

theorem mem_zeros {K : Set (U N)} {e : ℝ × U N} {x : U N} :
    x ∈ zeros K e ↔ x ∈ K.extremePoints ℝ ∧ affEval e x = 0 := Iff.rfl

/-- The family `E` consists exactly of the normalized supports with at least two distinct zeros
among the extreme points. -/
theorem fullFamily (K : Set (U N)) (c : U N) :
    supportFamily K c = {e | IsSupport K c e ∧ (zeros K e).Nontrivial} := by
  ext e
  simp only [supportFamily, mem_ofPred_eq, IsSupport, Set.Nontrivial, mem_zeros]
  constructor
  · rintro ⟨h0, h1, p, hp, q, hq, hpq, hep, heq⟩
    exact ⟨⟨h0, h1, p, hp.1, hep⟩, p, ⟨hp, hep⟩, q, ⟨hq, heq⟩, hpq⟩
  · rintro ⟨⟨h0, h1, -⟩, p, ⟨hp, hep⟩, q, ⟨hq, heq⟩, hpq⟩
    exact ⟨h0, h1, p, hp, q, hq, hpq, hep, heq⟩

theorem isSupport_of_mem {K : Set (U N)} {c : U N} {e : ℝ × U N} (he : e ∈ supportFamily K c) :
    IsSupport K c e := by
  rw [fullFamily] at he; exact he.1

/-- Every normalized support of a compact convex set vanishes at some extreme point: the zero set
of `e` on `K` is a nonempty compact face, whose extreme points (Krein–Milman) are extreme points
of `K`. -/
theorem zeros_nonempty {K : Set (U N)} {c : U N} (hKc : IsCompact K) {e : ℝ × U N}
    (he : IsSupport K c e) : (zeros K e).Nonempty := by
  obtain ⟨h0, -, x, hxK, hx⟩ := he
  set F := {y ∈ K | affEval e y = 0}
  have hF : IsExtreme ℝ K F := by
    refine ⟨fun y hy => hy.1, fun x₁ hx₁ x₂ hx₂ y hy hyseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hyseg
    have h1 := h0 x₁ hx₁
    have h2 := h0 x₂ hx₂
    have hlin : affEval e (a • x₁ + b • x₂) = a * affEval e x₁ + b * affEval e x₂ := by
      obtain rfl : a = 1 - b := by linarith
      have : (1 - b) • x₁ + b • x₂ = x₁ + b • (x₂ - x₁) := by module
      rw [this, affEval_add_vec, linEval_smul, ← affEval_sub]; ring
    rw [hy.2] at hlin
    have e1 : affEval e x₁ = 0 := by nlinarith
    have e2 : affEval e x₂ = 0 := by nlinarith
    exact ⟨hx₁, e1⟩
  have hFc : IsCompact F :=
    hKc.inter_right (isClosed_eq (by unfold affEval; fun_prop) continuous_const)
  obtain ⟨z, hz⟩ := hFc.extremePoints_nonempty ⟨x, hxK, hx⟩
  exact ⟨z, hF.extremePoints_subset_extremePoints hz, (extremePoints_subset hz).2⟩

/-- A nonnegative affine function on `K` that is not identically zero on `K` is positive at every
interior point of `K`. -/
theorem pos_of_interior {K : Set (U N)} {e : ℝ × U N} (hnn : ∀ x ∈ K, 0 ≤ affEval e x)
    {c' : U N} (hc' : c' ∈ interior K) (hne : ∃ x ∈ K, affEval e x ≠ 0) : 0 < affEval e c' := by
  rcases (hnn c' (interior_subset hc')).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨x, hxK, hx⟩ := hne
  -- the points `c' ± t (x - c')` lie in `K` for small `t > 0`
  have hmem : ∀ᶠ t in nhds (0 : ℝ), c' + t • (x - c') ∈ K := by
    have hcont : Continuous fun t : ℝ => c' + t • (x - c') := by fun_prop
    have := hcont.continuousAt.preimage_mem_nhds (x := 0) (by simpa using mem_interior_iff_mem_nhds.1 hc')
    exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmem
  have hp := hnn _ (hball (show dist (δ / 2) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith))
  have hm := hnn _ (hball (show dist (-(δ / 2)) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith))
  rw [affEval_add_vec, linEval_smul, ← h] at hp hm
  have hl : linEval e (x - c') = 0 := by nlinarith
  have : affEval e x = 0 := by
    have := affEval_sub e x c'
    rw [hl, ← h] at this; linarith
  exact hx this

/-! ### Pairs near the diagonal -/

/-- For compact `M`, the neighbourhood condition on pairs near the diagonal is equivalent to a
uniform one: some `δ > 0` such that any two distinct extreme points at distance less than `δ`
share a support. -/
theorem nearPairs {K : Set (U N)} {c : U N} (hM : IsCompact (K.extremePoints ℝ)) :
    NearPairs K c ↔ ∃ δ > 0, ∀ p ∈ K.extremePoints ℝ, ∀ q ∈ K.extremePoints ℝ,
      dist p q < δ → p ≠ q → SharedSupport K c p q := by
  constructor
  · rintro ⟨O, hO, hdiag, hpair⟩
    have hD : IsCompact ((fun p => (p, p)) '' K.extremePoints ℝ) :=
      hM.image (by fun_prop)
    obtain ⟨δ, hδ, hsub⟩ := hD.exists_thickening_subset_open hO (by
      rintro _ ⟨p, hp, rfl⟩; exact hdiag p hp)
    refine ⟨δ, hδ, fun p hp q hq hpq hne => hpair p hp q hq (hsub ?_) hne⟩
    refine Metric.mem_thickening_iff.2 ⟨(p, p), ⟨p, hp, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, dist_comm]
    simpa using hpq
  · rintro ⟨δ, hδ, h⟩
    refine ⟨{z | dist z.1 z.2 < δ}, isOpen_lt (by fun_prop) continuous_const,
      fun p _ => by simpa using hδ, fun p hp q hq hpq hne => h p hp q hq hpq hne⟩

end ProjectiveFaces.SupportBase
