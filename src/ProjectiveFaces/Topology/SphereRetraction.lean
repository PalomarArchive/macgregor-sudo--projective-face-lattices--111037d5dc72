module

public import ProjectiveFaces.Topology.BrouwerAdapter
public import Mathlib.Topology.Homotopy.Contractible

/-!
# The unit sphere is not contractible

From Brouwer's fixed-point theorem (in the form `BrouwerFixedPoint`) we derive the
no-retraction theorem for the closed unit ball of a finite-dimensional real inner product space,
and from it that the unit sphere is not contractible.  These are classical consequences of
Brouwer's theorem; see for instance A. Hatcher, *Algebraic Topology*, Corollary 2.15 and the proof
of Theorem 2.14 (via the no-retraction theorem).

When the space is zero-dimensional the sphere is empty, and the empty space is not contractible,
so no dimension hypothesis is needed.
-/

@[expose] public section

namespace ProjectiveFaces.Topology

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **No-retraction theorem.** There is no continuous retraction of the closed unit ball of a
finite-dimensional real inner product space onto its unit sphere. -/
theorem sphereNoRetraction :
    ¬ ∃ r : closedBall (0 : E) 1 → sphere (0 : E) 1, Continuous r ∧
      ∀ x : sphere (0 : E) 1, r ⟨x, sphere_subset_closedBall x.2⟩ = x := by
  rintro ⟨r, hr, hfix⟩
  let f : closedBall (0 : E) 1 → closedBall (0 : E) 1 := fun x =>
    ⟨-((r x : sphere (0 : E) 1) : E), by
      rw [mem_closedBall_zero_iff, norm_neg, (mem_sphere_zero_iff_norm.mp (r x).2)]⟩
  have hf : Continuous f :=
    ((continuous_subtype_val.comp hr).neg).subtype_mk _
  obtain ⟨x, hx⟩ := BrouwerFixedPoint.brouwer_fixed_point f hf
  have hx' : (x : E) = -((r x : sphere (0 : E) 1) : E) := (congrArg Subtype.val hx).symm
  have hnorm : ‖(x : E)‖ = 1 := by
    rw [hx', norm_neg]
    exact mem_sphere_zero_iff_norm.mp (r x).2
  have hxs : (x : E) ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hnorm
  have hrx : ((r x : sphere (0 : E) 1) : E) = x := by
    have := hfix ⟨x, hxs⟩
    exact congrArg Subtype.val this
  have h0 : (x : E) = 0 := by
    have h2 : (x : E) = -(x : E) := by rw [hrx] at hx'; exact hx'
    have : (2 : ℝ) • (x : E) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h2]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Normalization onto the unit sphere, with an arbitrary value `c` at the origin. -/
private noncomputable def normalize (c : sphere (0 : E) 1) (y : E) : sphere (0 : E) 1 := by
  classical
  exact if h : y = 0 then c else ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

omit [FiniteDimensional ℝ E] in
private theorem normalize_val (c : sphere (0 : E) 1) {y : E} (hy : y ≠ 0) :
    ((normalize c y : sphere (0 : E) 1) : E) = ‖y‖⁻¹ • y := by
  simp [normalize, hy]

omit [FiniteDimensional ℝ E] in
private theorem continuousOn_normalize (c : sphere (0 : E) 1) :
    ContinuousOn (normalize c) {y : E | y ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_induced_rng.mpr ?_
  have : (Subtype.val ∘ {y : E | y ≠ 0}.domRestrict (normalize c)) =
      fun y : {y : E | y ≠ 0} => ‖(y : E)‖⁻¹ • (y : E) := by
    funext y
    exact normalize_val c y.2
  rw [this]
  exact ((continuous_norm.comp continuous_subtype_val).inv₀
    (fun y => norm_ne_zero_iff.mpr y.2)).smul continuous_subtype_val

/-- **The unit sphere is not contractible.** In a finite-dimensional real inner product space the
unit sphere is not a contractible space.  For `ℝᵏ` with `k ≥ 1` this is the sphere `Sᵏ⁻¹`; for
`k = 0` the sphere is empty, hence also not contractible. -/
theorem sphereNoContraction : ¬ ContractibleSpace (sphere (0 : E) 1) := by
  intro hC
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic (sphere (0 : E) 1)
  apply sphereNoRetraction (E := E)
  classical
  -- the retraction: constant `c` on the ball of radius `1/2`, the homotopy on the outer shell
  let t : closedBall (0 : E) 1 → unitInterval := fun y =>
    Set.projIcc 0 1 zero_le_one (2 - 2 * ‖(y : E)‖)
  let outer : closedBall (0 : E) 1 → sphere (0 : E) 1 := fun y => H (t y, normalize c (y : E))
  let r : closedBall (0 : E) 1 → sphere (0 : E) 1 := fun y =>
    if ‖(y : E)‖ ≤ (1 / 2 : ℝ) then c else outer y
  refine ⟨r, ?_, ?_⟩
  · refine continuous_if_le (continuous_norm.comp continuous_subtype_val) continuous_const
      continuousOn_const ?_ ?_
    · have ht : Continuous t :=
        continuous_projIcc.comp (continuous_const.sub
          (continuous_const.mul (continuous_norm.comp continuous_subtype_val)))
      have hn : ContinuousOn (fun y : closedBall (0 : E) 1 => normalize c (y : E))
          {y | (1 / 2 : ℝ) ≤ ‖(y : E)‖} := by
        refine (continuousOn_normalize c).comp continuous_subtype_val.continuousOn ?_
        intro y hy
        have hy' : (1 / 2 : ℝ) ≤ ‖(y : E)‖ := hy
        intro h0
        rw [h0, norm_zero] at hy'
        norm_num at hy'
      exact H.continuous.comp_continuousOn (ht.continuousOn.prodMk hn)
    · intro y hy
      have ht1 : t y = 1 := by
        apply Subtype.ext
        simp only [t, hy]
        norm_num
      simp only [outer, ht1, ContinuousMap.Homotopy.apply_one, ContinuousMap.const_apply]
  · intro x
    have hx1 : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hle : ¬ ‖(x : E)‖ ≤ (1 / 2 : ℝ) := by rw [hx1]; norm_num
    have ht0 : t ⟨x, sphere_subset_closedBall x.2⟩ = 0 := by
      apply Subtype.ext
      simp only [t, hx1]
      norm_num
    have hx0 : (x : E) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hx1
      exact zero_ne_one hx1
    have hnx : normalize c (x : E) = x := by
      apply Subtype.ext
      rw [normalize_val c hx0, hx1, inv_one, one_smul]
    simp only [r, hle, ite_false, outer, ht0, ContinuousMap.Homotopy.apply_zero,
      ContinuousMap.id_apply, hnx]

end ProjectiveFaces.Topology
