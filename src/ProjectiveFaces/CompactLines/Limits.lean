module

public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Limits of compact sets

`NonemptyCompacts V` carries the Vietoris topology, which for a metric space `V` is the topology of
the Hausdorff metric (`TopologicalSpace.NonemptyCompacts.dist_eq`). This file records three facts
about limits and cluster points used for the compactness of line faces:

* `mem_of_mapClusterPt`, `mem_of_tendsto_of_mapClusterPt`: if points `g a ∈ f a` approach `x` and
  the sets `f a` approach `C` (one of the two convergences may be replaced by a cluster point),
  then `x ∈ C`;
* `convex_of_tendsto`: a limit of convex compact sets is convex;
* `mem_of_mapClusterPt_of_isClosed`: a cluster point of a family eventually in a closed set lies
  in that set.

These are standard properties of the Hausdorff metric (F. Hausdorff, *Grundzüge der
Mengenlehre*, 1914, Chapter VIII §6; R. Schneider, *Convex Bodies: the Brunn–Minkowski theory*,
Section 1.8).
-/

@[expose] public section

namespace ProjectiveFaces.CompactLines

open Set Filter Topology TopologicalSpace

section Topological

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} {l : Filter ι}

/-- If, for all neighbourhoods `u` of `x` and `v` of `C`, frequently `g a ∈ u` and `f a ∈ v`,
and eventually `g a ∈ f a`, then `x ∈ C`. -/
theorem mem_of_frequently {f : ι → NonemptyCompacts X} {g : ι → X} {C : NonemptyCompacts X}
    {x : X} (hfr : ∀ u ∈ 𝓝 x, ∀ v ∈ 𝓝 C, ∃ᶠ a in l, g a ∈ u ∧ f a ∈ v)
    (hmem : ∀ᶠ a in l, g a ∈ f a) : x ∈ C := by
  by_contra hx
  have hopen : IsOpen {p : X × NonemptyCompacts X | p.1 ∈ p.2}ᶜ :=
    NonemptyCompacts.isClosed_setOfPred_mem.isOpen_compl
  have hn : {p : X × NonemptyCompacts X | p.1 ∈ p.2}ᶜ ∈ 𝓝 (x, C) := hopen.mem_nhds hx
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨a, ⟨hga, hfa⟩, hm⟩ := ((hfr u hu v hv).and_eventually hmem).exists
  exact huv (show (g a, f a) ∈ u ×ˢ v from ⟨hga, hfa⟩) hm

/-- Points `g a ∈ f a` converging to `x`, with `C` a cluster point of `f`: then `x ∈ C`. -/
theorem mem_of_mapClusterPt {f : ι → NonemptyCompacts X} {g : ι → X} {C : NonemptyCompacts X}
    {x : X} (hC : MapClusterPt C l f) (hg : Tendsto g l (𝓝 x)) (hmem : ∀ᶠ a in l, g a ∈ f a) :
    x ∈ C :=
  mem_of_frequently (fun _ hu _ hv => ((hC.frequently hv).and_eventually (hg hu)).mono
    fun _ h => ⟨h.2, h.1⟩) hmem

/-- Sets `f a` converging to `C`, with `x` a cluster point of points `g a ∈ f a`: then `x ∈ C`. -/
theorem mem_of_tendsto_of_mapClusterPt {f : ι → NonemptyCompacts X} {g : ι → X}
    {C : NonemptyCompacts X} {x : X} (hf : Tendsto f l (𝓝 C)) (hx : MapClusterPt x l g)
    (hmem : ∀ᶠ a in l, g a ∈ f a) : x ∈ C :=
  mem_of_frequently (fun _ hu _ hv => (hx.frequently hu).and_eventually (hf hv)) hmem

/-- A cluster point of a family that eventually lies in a closed set lies in that set. -/
theorem mem_of_mapClusterPt_of_isClosed {Y : Type*} [TopologicalSpace Y] {f : ι → Y} {y : Y}
    {S : Set Y} (hS : IsClosed S) (hy : MapClusterPt y l f) (hfS : ∀ᶠ a in l, f a ∈ S) :
    y ∈ S := by
  by_contra h
  obtain ⟨a, ha, ha'⟩ := ((hy.frequently (hS.isOpen_compl.mem_nhds h)).and_eventually hfS).exists
  exact ha ha'

end Topological

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} {l : Filter ι}

/-- A limit of convex compact sets is convex. -/
theorem convex_of_tendsto [l.NeBot] {f : ι → NonemptyCompacts V} {C : NonemptyCompacts V}
    (hf : Tendsto f l (𝓝 C)) (hcv : ∀ᶠ a in l, Convex ℝ (f a : Set V)) :
    Convex ℝ (C : Set V) := by
  intro x hx y hy s t hs ht hst
  by_contra hz
  set z := s • x + t • y
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (C.isCompact.isClosed.isOpen_compl) z hz
  set δ := ε / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hB : IsClosed (Metric.closedBall z δ) := Metric.isClosed_closedBall
  have hBC : ¬ ((C : Set V) ∩ Metric.closedBall z δ).Nonempty := by
    rintro ⟨w, hwC, hwB⟩
    have : w ∈ Metric.ball z ε := by
      rw [Metric.mem_closedBall] at hwB
      rw [Metric.mem_ball]; linarith
    exact hball this hwC
  -- eventually `f a` meets the balls around `x` and `y`
  have hxe : ∀ᶠ a in l, ((f a : Set V) ∩ Metric.ball x δ).Nonempty :=
    hf ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen Metric.isOpen_ball).mem_nhds
      ⟨x, hx, Metric.mem_ball_self hδpos⟩)
  have hye : ∀ᶠ a in l, ((f a : Set V) ∩ Metric.ball y δ).Nonempty :=
    hf ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen Metric.isOpen_ball).mem_nhds
      ⟨y, hy, Metric.mem_ball_self hδpos⟩)
  have hev : ∀ᶠ a in l, ((f a : Set V) ∩ Metric.closedBall z δ).Nonempty := by
    filter_upwards [hxe, hye, hcv] with a ⟨x', hx'f, hx'b⟩ ⟨y', hy'f, hy'b⟩ hca
    refine ⟨s • x' + t • y', hca hx'f hy'f hs ht hst, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hx'b hy'b
    have : s • x' + t • y' - z = s • (x' - x) + t • (y' - y) := by
      simp only [z, smul_sub]; abel
    rw [this]
    calc ‖s • (x' - x) + t • (y' - y)‖ ≤ ‖s • (x' - x)‖ + ‖t • (y' - y)‖ := norm_add_le _ _
      _ = s * ‖x' - x‖ + t * ‖y' - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      _ ≤ s * δ + t * δ := by gcongr
      _ = δ := by rw [← add_mul, hst, one_mul]
  exact hBC ((NonemptyCompacts.isClosed_inter_nonempty_of_isClosed hB).mem_of_tendsto hf hev)

end Normed

end ProjectiveFaces.CompactLines
