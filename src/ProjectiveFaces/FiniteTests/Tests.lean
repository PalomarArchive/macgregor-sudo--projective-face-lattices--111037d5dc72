module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finitely many tests

Two finite-extraction statements of linear algebra used to make choices by finitely many
evaluations.

* `spanningTests`: from a family of vectors spanning a finite-dimensional real vector space one
  can select `finrank` members forming a basis.
* `separatingTests`: if a family of linear functionals on a finite-dimensional space has no
  common nonzero zero, then finitely many of them already have none. `independentTests` is the
  case of a finite-dimensional space of real functions and the evaluations at points: some
  finite set of points is unisolvent for the space.

These are standard (e.g. S. Lang, *Linear Algebra*, Ch. I §5 and Ch. IV §4; P. Halmos,
*Finite-dimensional vector spaces*, §§ 8, 15).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.FiniteTests

open Module Submodule

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- From a spanning family of a finite-dimensional real vector space select `finrank` members
forming a basis. -/
theorem spanningTests [FiniteDimensional ℝ M] {ι : Type*} (v : ι → M)
    (hv : span ℝ (Set.range v) = ⊤) :
    ∃ t : Fin (finrank ℝ M) → ι, LinearIndependent ℝ (v ∘ t) ∧
      span ℝ (Set.range (v ∘ t)) = ⊤ := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range v)
  have hfin : b.Finite := LinearIndependent.setFinite hli
  let : Fintype b := hfin.fintype
  have hbtop : span ℝ b = ⊤ := hspan.trans hv
  have hcard : Fintype.card b = finrank ℝ M := by
    have h1 := finrank_span_eq_card (R := ℝ) hli
    rw [show Set.range (Subtype.val : b → M) = b from Subtype.range_val, hbtop,
      finrank_top] at h1
    exact h1.symm
  let e : Fin (finrank ℝ M) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ k, ∃ i, v i = (e k : M) := fun k => hbs (e k).2
  choose t ht using hpre
  have hvt : v ∘ t = Subtype.val ∘ e := funext fun k => ht k
  refine ⟨t, ?_, ?_⟩
  · rw [hvt]; exact hli.comp e e.injective
  · rw [hvt, Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_val, hbtop]

/-- If a family of linear functionals on a finite-dimensional real space has no common nonzero
zero, then finitely many of its members already have none. -/
theorem separatingTests [FiniteDimensional ℝ M] {ι : Type*} (ev : ι → Dual ℝ M)
    (hev : ∀ v : M, (∀ i, ev i v = 0) → v = 0) :
    ∃ (n : ℕ) (t : Fin n → ι), ∀ v : M, (∀ k, ev (t k) v = 0) → v = 0 := by
  have htop : span ℝ (Set.range ev) = ⊤ := by
    have hco : (span ℝ (Set.range ev)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have hv' : v ∈ ((span ℝ (Set.range ev)).dualCoannihilator : Set M) := hv
      rw [coe_dualCoannihilator_span] at hv'
      exact (Submodule.mem_bot ℝ).2 (hev v fun i => hv' _ ⟨i, rfl⟩)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := span ℝ (Set.range ev)), hco,
      dualAnnihilator_bot]
  obtain ⟨t, -, hspan⟩ := spanningTests ev htop
  refine ⟨_, t, fun v hv => ?_⟩
  refine (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun φ => ?_
  have hφ : φ ∈ span ℝ (Set.range (ev ∘ t)) := hspan ▸ mem_top
  induction hφ using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hv k
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- **Unisolvent points.** For a finite-dimensional space `S` of real functions on a set `X`
there are finitely many points such that the only member of `S` vanishing at all of them is
zero. -/
theorem independentTests {X : Type*} (S : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ S] :
    ∃ (n : ℕ) (x : Fin n → X), ∀ φ ∈ S, (∀ i, φ (x i) = 0) → φ = 0 := by
  let ev : X → Dual ℝ S := fun a => (LinearMap.proj a).comp S.subtype
  obtain ⟨n, t, ht⟩ := separatingTests ev (fun φ hφ => by
    ext a; exact hφ a)
  exact ⟨n, t, fun φ hφS hφ => by
    have := ht ⟨φ, hφS⟩ hφ
    simpa using congrArg Subtype.val this⟩

end ProjectiveFaces.FiniteTests
