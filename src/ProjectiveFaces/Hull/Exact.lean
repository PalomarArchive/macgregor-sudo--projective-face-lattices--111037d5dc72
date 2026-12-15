module

public import ProjectiveFaces.Faces.Basic

/-!
# Exact generation of a compact convex set by its extreme points

In a finite-dimensional real normed space a compact convex set is the convex hull of its extreme
points, with no closure needed (Minkowski's theorem; H. Minkowski, *Gesammelte Abhandlungen II*,
and Schneider, *Convex Bodies*, Corollary 1.4.5). The Krein–Milman theorem alone gives only the
closed convex hull.

The proof is by induction on the dimension. A point outside the relative interior lies in a
proper face, which has smaller dimension. A point `x` of the relative interior of a set with at
least two points lies between the two endpoints of a chord through `x`, and both endpoints lie in
the relative boundary.
-/

@[expose] public section

namespace ProjectiveFaces.Hull

open Set Module ProjectiveFaces.Faces

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The induction step: compact convex sets of dimension `n` are contained in the convex hull of
their extreme points, given this for all smaller dimensions. -/
private theorem subset_hull_of_dim (n : ℕ)
    (ih : ∀ m < n, ∀ K : Set V, finrank ℝ (vectorSpan ℝ K) = m → IsCompact K → Convex ℝ K →
      K ⊆ convexHull ℝ (K.extremePoints ℝ))
    (K : Set V) (hn : finrank ℝ (vectorSpan ℝ K) = n) (hKc : IsCompact K) (hK : Convex ℝ K) :
    K ⊆ convexHull ℝ (K.extremePoints ℝ) := by
  -- boundary points
  have hbd : ∀ x ∈ K, x ∉ intrinsicInterior ℝ K → x ∈ convexHull ℝ (K.extremePoints ℝ) := by
    intro x hxK hx
    obtain ⟨F, hFc, hF, hxF, hFK⟩ := exists_face_of_not_mem_intrinsicInterior hK hxK hx
    have hlt := finrank_vectorSpan_lt_of_face hF hFc ⟨x, hxF⟩ hFK
    have hFcomp : IsCompact F := hKc.of_isClosed_subset (isClosed_face hKc.isClosed hF hFc) hF.1
    have := ih _ (hn ▸ hlt) F rfl hFcomp hFc hxF
    exact convexHull_mono hF.extremePoints_subset_extremePoints this
  intro x hxK
  by_cases hx : x ∈ intrinsicInterior ℝ K
  swap
  · exact hbd x hxK hx
  by_cases hsing : ∀ z ∈ K, z = x
  · have hKx : K = {x} := Set.eq_singleton_iff_unique_mem.2 ⟨hxK, hsing⟩
    rw [hKx, extremePoints_singleton]
    exact subset_convexHull ℝ _ (mem_singleton x)
  push Not at hsing
  obtain ⟨z, hzK, hzx⟩ := hsing
  set v : V := x - z with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 (Ne.symm hzx)
  set S : Set ℝ := {t | x + t • v ∈ K} with hS
  have hemb : Topology.IsClosedEmbedding fun t : ℝ => x + t • v :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv0)
  have hScomp : IsCompact S := hemb.isCompact_preimage hKc
  have h0S : (0 : ℝ) ∈ S := by simp [hS, hxK]
  have hm1S : (-1 : ℝ) ∈ S := by simp [hS, hv, hzK]
  obtain ⟨ε, hε, hεK⟩ := extend_past_intrinsicInterior hx (subset_affineSpan ℝ K hzK)
  have hεS : ε ∈ S := by simpa [hS, hv] using hεK
  set tp := sSup S
  set tq := sInf S
  have htp : tp ∈ S := hScomp.sSup_mem ⟨0, h0S⟩
  have htq : tq ∈ S := hScomp.sInf_mem ⟨0, h0S⟩
  have hbddA : BddAbove S := hScomp.bddAbove
  have hbddB : BddBelow S := hScomp.bddBelow
  have htp_pos : 0 < tp := lt_of_lt_of_le hε (le_csSup hbddA hεS)
  have htq_neg : tq ≤ -1 := csInf_le hbddB hm1S
  have hxA : x ∈ affineSpan ℝ K := subset_affineSpan ℝ K hxK
  -- the endpoints are not in the relative interior
  have hp : x + tp • v ∉ intrinsicInterior ℝ K := by
    intro hpi
    obtain ⟨δ, hδ, hδK⟩ := extend_past_intrinsicInterior hpi hxA
    have : tp * (1 + δ) ∈ S := by
      simp only [hS, mem_ofPred_eq]
      convert hδK using 1
      module
    have := le_csSup hbddA this
    nlinarith
  have hq : x + tq • v ∉ intrinsicInterior ℝ K := by
    intro hqi
    obtain ⟨δ, hδ, hδK⟩ := extend_past_intrinsicInterior hqi hxA
    have : tq * (1 + δ) ∈ S := by
      simp only [hS, mem_ofPred_eq]
      convert hδK using 1
      module
    have := csInf_le hbddB this
    nlinarith
  have hpH := hbd _ htp hp
  have hqH := hbd _ htq hq
  have hd : 0 < tp - tq := by linarith
  have hconv := convex_convexHull ℝ (K.extremePoints ℝ) hqH hpH
    (a := tp / (tp - tq)) (b := -tq / (tp - tq)) (by positivity) (div_nonneg (by linarith) hd.le)
    (by rw [← add_div]; exact div_self (by linarith))
  convert hconv using 1
  have hd' : tp - tq ≠ 0 := hd.ne'
  match_scalars <;> field_simp <;> ring

/-- **`exactExt`.** A compact convex set in a finite-dimensional real normed space is exactly the
convex hull of its extreme points (Minkowski's theorem; Schneider, *Convex Bodies*, Corollary
1.4.5). No closure is taken. -/
theorem exactExt {K : Set V} (hKc : IsCompact K) (hK : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  refine Subset.antisymm (convexHull_min (extremePoints_subset) hK) ?_
  have key : ∀ n : ℕ, ∀ K : Set V, finrank ℝ (vectorSpan ℝ K) = n → IsCompact K → Convex ℝ K →
      K ⊆ convexHull ℝ (K.extremePoints ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih => exact subset_hull_of_dim n ih
  exact key _ K rfl hKc hK

end ProjectiveFaces.Hull
