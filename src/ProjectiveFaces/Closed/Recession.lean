module

public import ProjectiveFaces.Faces.Basic
public import ProjectiveFaces.Hull.Exact

/-!
# Recession directions and extreme points of closed convex sets

Elementary facts about a closed convex set `C` in a finite-dimensional real normed space.

* `recession`: if `C` contains a ray `x + [0, ∞) u`, then it contains the ray `y + [0, ∞) u`
  from every point `y ∈ C`.
* `line_lineality`: if `C` contains a full line `x + ℝ v`, it contains every parallel line through
  a point of `C`.
* `exists_boundary_on_ray`: walking from a point of `C` along a direction of its affine hull, the
  last point of `C` lies outside the relative interior.
* `exists_extremePoint`: a nonempty closed convex set containing no line has an extreme point.
* `norm_le_of_frontier`: if a closed convex set has two distinct extreme points, every one of its
  points lies on a chord whose endpoints are relative boundary points.
* `exists_extremePoint_norm_gt`: an unbounded closed convex set with two distinct extreme points
  whose proper faces are all bounded has extreme points of arbitrarily large norm.
* `exists_limit_direction`: a sequence escaping to infinity has a limiting unit direction `u`
  such that every closed set containing all segments from a point `q` to the sequence contains
  the ray `q + [0, ∞) u`.

These are standard; see R. T. Rockafellar, *Convex Analysis*, Princeton 1970, Theorem 8.3 (a
closed convex set containing one ray in direction `u` recedes in direction `u` from every point)
and Corollary 18.5.3 (a closed convex set containing no line has an extreme point).
-/

@[expose] public section

namespace ProjectiveFaces.Closed

open Set Filter Topology Module ProjectiveFaces.Faces

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Points of a convex set along a chord: if `y` and `y + s w` lie in a convex set and
`0 ≤ a ≤ s`, then `y + a w` lies in it. -/
theorem mem_of_chord {C : Set V} (hcv : Convex ℝ C) {y w : V} {s a : ℝ} (hy : y ∈ C)
    (hs : y + s • w ∈ C) (ha : 0 ≤ a) (has : a ≤ s) : y + a • w ∈ C := by
  rcases eq_or_lt_of_le (ha.trans has) with hs0 | hs0
  · have : a = 0 := le_antisymm (hs0 ▸ has) ha
    simpa [this] using hy
  have hmem := hcv hy hs (show (0 : ℝ) ≤ 1 - a / s by rw [sub_nonneg, div_le_one hs0]; exact has)
    (div_nonneg ha hs0.le) (show 1 - a / s + a / s = 1 by ring)
  convert hmem using 1
  rw [smul_add, smul_smul, div_mul_cancel₀ a hs0.ne', sub_smul, one_smul]; abel

/-- **Recession along a ray** (Rockafellar, *Convex Analysis*, Theorem 8.3). If a closed convex
set contains the ray `x + [0, ∞) u`, it contains `y + t u` for every `y` in the set and `t ≥ 0`. -/
theorem recession {C : Set V} (hC : IsClosed C) (hcv : Convex ℝ C) {x u : V}
    (hx : ∀ t : ℝ, 0 ≤ t → x + t • u ∈ C) {y : V} (hy : y ∈ C) {t : ℝ} (ht : 0 ≤ t) :
    y + t • u ∈ C := by
  have hlim : Tendsto (fun n : ℕ => y + t • u + (t / n) • (x - y)) atTop (𝓝 (y + t • u)) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat t).smul_const (x - y)).const_add (y + t • u)
    simpa using this
  refine hC.mem_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (⌈t⌉₊ + 1)] with n hn
  have hn' : ((⌈t⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hn'
  have hnt : t ≤ n := by linarith [Nat.le_ceil t]
  have hnpos : (0 : ℝ) < n := by linarith
  have hmem := hcv hy (hx n hnpos.le)
    (show (0 : ℝ) ≤ 1 - t / n by rw [sub_nonneg, div_le_one hnpos]; exact hnt)
    (div_nonneg ht hnpos.le) (show 1 - t / n + t / n = 1 by ring)
  convert hmem using 1
  rw [smul_add, smul_smul, div_mul_cancel₀ t hnpos.ne', sub_smul, one_smul, smul_sub]; abel

/-- A closed convex set containing a full line `x + ℝ v` contains every parallel line through
one of its points. -/
theorem line_lineality {C : Set V} (hC : IsClosed C) (hcv : Convex ℝ C) {x v : V}
    (hx : ∀ t : ℝ, x + t • v ∈ C) {y : V} (hy : y ∈ C) (t : ℝ) : y + t • v ∈ C := by
  rcases le_total 0 t with ht | ht
  · exact recession hC hcv (fun s _ => hx s) hy ht
  · have := recession hC hcv (u := -v) (fun s _ => by simpa [smul_neg] using hx (-s)) hy
      (neg_nonneg.2 ht)
    simpa [smul_neg] using this

/-- If `y + t w` lies in `F` but no point `y + s w` with `s > t` does, and `w` is a direction of
the affine hull of `F`, then `y + t w` is not a relative interior point of `F`. -/
theorem not_mem_intrinsicInterior_of_last {F : Set V} {y w : V} (hw : w ∈ vectorSpan ℝ F)
    {t : ℝ} (hz : y + t • w ∈ F) (hlast : ∀ s, t < s → y + s • w ∉ F) :
    y + t • w ∉ intrinsicInterior ℝ F := by
  intro hint
  have hp : (y + t • w) - w ∈ affineSpan ℝ F := by
    have := AffineSubspace.vadd_mem_of_mem_direction
      (by rw [direction_affineSpan]; exact neg_mem hw) (subset_affineSpan ℝ F hz)
    simpa [vadd_eq_add, sub_eq_neg_add] using this
  obtain ⟨ε, hε, hmem⟩ := extend_past_intrinsicInterior hint hp
  apply hlast (t + ε) (by linarith)
  convert hmem using 1
  rw [sub_sub_cancel, add_smul]; abel

/-- Walking from a point `y` of a closed convex set `F` along a direction `w` of its affine hull,
if the walk leaves `F` at some parameter `t₀ ≥ 0`, then some point `y + t w` with `t ≥ 0` lies in
`F` but not in its relative interior. -/
theorem exists_boundary_on_ray {F : Set V} (hF : IsClosed F) (hcv : Convex ℝ F) {y w : V}
    (hy : y ∈ F) (hw : w ∈ vectorSpan ℝ F) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hout : y + t₀ • w ∉ F) :
    ∃ t : ℝ, 0 ≤ t ∧ y + t • w ∈ F ∧ y + t • w ∉ intrinsicInterior ℝ F := by
  set S : Set ℝ := {t | 0 ≤ t ∧ y + t • w ∈ F} with hSdef
  have hSc : IsClosed S :=
    isClosed_Ici.inter (hF.preimage (by fun_prop : Continuous fun t : ℝ => y + t • w))
  have hS0 : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hy⟩
  have hbdd : ∀ s ∈ S, s < t₀ := by
    rintro s ⟨hs0, hs⟩
    by_contra hle
    exact hout (mem_of_chord hcv hy hs ht₀ (not_lt.1 hle))
  have hB : BddAbove S := ⟨t₀, fun s hs => (hbdd s hs).le⟩
  have htS : sSup S ∈ S := hSc.csSup_mem ⟨0, hS0⟩ hB
  refine ⟨sSup S, htS.1, htS.2, not_mem_intrinsicInterior_of_last hw htS.2 ?_⟩
  intro s hts hs
  exact (not_le.2 hts) (le_csSup hB ⟨by linarith [htS.1], hs⟩)

/-- A closed convex set contains no line if `∀ x ∈ F, ∀ v, (∀ t, x + t v ∈ F) → v = 0`. -/
def LineFree (F : Set V) : Prop := ∀ x ∈ F, ∀ v : V, (∀ t : ℝ, x + t • v ∈ F) → v = 0

theorem LineFree.mono {F G : Set V} (hG : LineFree G) (hFG : F ⊆ G) : LineFree F :=
  fun x hx v hv => hG x (hFG hx) v fun t => hFG (hv t)

/-- A closed convex set with two distinct points and no line has a point outside its relative
interior. -/
theorem exists_not_mem_intrinsicInterior {F : Set V} (hF : IsClosed F) (hcv : Convex ℝ F)
    (hline : LineFree F) {x y : V} (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y) :
    ∃ z ∈ F, z ∉ intrinsicInterior ℝ F := by
  have hw : y - x ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hy hx
  have hw0 : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  have : ¬ ∀ t : ℝ, x + t • (y - x) ∈ F := fun h => hw0 (hline x hx _ h)
  push Not at this
  obtain ⟨t, ht⟩ := this
  rcases le_total 0 t with ht0 | ht0
  · obtain ⟨s, -, hs, hs'⟩ := exists_boundary_on_ray hF hcv hx hw ht0 ht
    exact ⟨_, hs, hs'⟩
  · obtain ⟨s, -, hs, hs'⟩ := exists_boundary_on_ray hF hcv hx (neg_mem hw) (neg_nonneg.2 ht0)
      (by rw [neg_smul_neg]; exact ht)
    exact ⟨_, hs, hs'⟩

section FiniteDim

variable [FiniteDimensional ℝ V]

/-- **Extreme points of line-free sets** (Rockafellar, *Convex Analysis*, Corollary 18.5.3). A
nonempty closed convex set in a finite-dimensional real normed space containing no line has an
extreme point. -/
theorem exists_extremePoint {F : Set V} (hF : IsClosed F) (hcv : Convex ℝ F) (hne : F.Nonempty)
    (hline : LineFree F) : (F.extremePoints ℝ).Nonempty := by
  induction hn : finrank ℝ (vectorSpan ℝ F) using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  by_cases hsub : ∀ x ∈ F, ∀ y ∈ F, x = y
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, mem_extremePoints.2 ⟨hx, fun x₁ h₁ x₂ h₂ _ => ⟨hsub _ h₁ _ hx, hsub _ h₂ _ hx⟩⟩⟩
  push Not at hsub
  obtain ⟨x, hx, y, hy, hxy⟩ := hsub
  obtain ⟨z, hz, hzi⟩ := exists_not_mem_intrinsicInterior hF hcv hline hx hy hxy
  obtain ⟨Φ, hΦc, hΦ, hzΦ, hΦF⟩ := exists_face_of_not_mem_intrinsicInterior hcv hz hzi
  have hlt := finrank_vectorSpan_lt_of_face hΦ hΦc ⟨z, hzΦ⟩ hΦF
  obtain ⟨e, he⟩ := ih _ (hn ▸ hlt) (isClosed_face hF hΦ hΦc) hΦc ⟨z, hzΦ⟩
    (hline.mono hΦ.1) rfl
  exact ⟨e, hΦ.extremePoints_subset_extremePoints he⟩

end FiniteDim

/-- **Chords through a point.** Let `F` be closed and convex with two distinct extreme points.
If every point of `F` outside its relative interior has norm at most `R`, then every point of `F`
has norm at most `R`: the line through the point parallel to the chord between the two extreme
points meets `F` in a bounded segment whose endpoints are relative boundary points. -/
theorem norm_le_of_frontier {F : Set V} (hF : IsClosed F) (hcv : Convex ℝ F) {a b : V}
    (ha : a ∈ F.extremePoints ℝ) (hb : b ∈ F.extremePoints ℝ) (hab : a ≠ b) {R : ℝ}
    (hR : ∀ z ∈ F, z ∉ intrinsicInterior ℝ F → ‖z‖ ≤ R) {y : V} (hy : y ∈ F) : ‖y‖ ≤ R := by
  set w := b - a with hwdef
  have hw : w ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hb.1 ha.1
  have hhalf : ∀ c d : V, (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • (c + (2 : ℝ) • d) = c + d := by
    intro c d; rw [smul_add, smul_smul, ← add_assoc, ← add_smul]; norm_num
  -- the walk in direction `w` leaves `F`
  have h1 : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ y + t₀ • w ∉ F := by
    by_contra hcon
    push Not at hcon
    have h2 : a + (2 : ℝ) • w ∈ F := recession hF hcv hcon ha.1 (by norm_num)
    have hseg : b ∈ openSegment ℝ a (a + (2 : ℝ) • w) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hhalf, hwdef, add_sub_cancel]⟩
    exact hab ((mem_extremePoints.1 hb).2 a ha.1 _ h2 hseg).1
  -- the walk in direction `-w` leaves `F`
  have h1' : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ y + t₀ • (-w) ∉ F := by
    by_contra hcon
    push Not at hcon
    have h2 : b + (2 : ℝ) • (-w) ∈ F := recession hF hcv hcon hb.1 (by norm_num)
    have hseg : a ∈ openSegment ℝ b (b + (2 : ℝ) • (-w)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hhalf, hwdef]; abel⟩
    exact hab ((mem_extremePoints.1 ha).2 b hb.1 _ h2 hseg).1.symm
  obtain ⟨t₀, ht₀, hout⟩ := h1
  obtain ⟨s₀, hs₀, hout'⟩ := h1'
  obtain ⟨t, ht, htF, hti⟩ := exists_boundary_on_ray hF hcv hy hw ht₀ hout
  obtain ⟨s, hs, hsF, hsi⟩ := exists_boundary_on_ray hF hcv hy (neg_mem hw) hs₀ hout'
  have hzt := hR _ htF hti
  have hzs := hR _ hsF hsi
  rcases eq_or_lt_of_le (add_nonneg hs ht) with h0 | h0
  · have : t = 0 := by linarith
    simpa [this] using hzt
  have hconv := convex_closedBall (0 : V) R
  have hmem := hconv (mem_closedBall_zero_iff.2 hzs) (mem_closedBall_zero_iff.2 hzt)
    (div_nonneg ht h0.le) (div_nonneg hs h0.le)
    (show t / (s + t) + s / (s + t) = 1 by field_simp; ring)
  rw [mem_closedBall_zero_iff] at hmem
  have hαβ : t / (s + t) + s / (s + t) = 1 := by field_simp; ring
  have hc : t / (s + t) * s = s / (s + t) * t := by ring
  have heq : (t / (s + t)) • (y + s • -w) + (s / (s + t)) • (y + t • w) = y := by
    rw [smul_add, smul_add, smul_neg, smul_neg, smul_smul, smul_smul, hc]
    calc _ = (t / (s + t) + s / (s + t)) • y := by rw [add_smul]; abel
      _ = y := by rw [hαβ, one_smul]
  rwa [heq] at hmem

variable [FiniteDimensional ℝ V]

/-- **Escaping extreme points.** Let `F` be an unbounded closed convex set with two distinct
extreme points, all of whose proper faces are bounded. Then `F` has extreme points of arbitrarily
large norm. -/
theorem exists_extremePoint_norm_gt {F : Set V} (hF : IsClosed F) (hcv : Convex ℝ F) {a b : V}
    (ha : a ∈ F.extremePoints ℝ) (hb : b ∈ F.extremePoints ℝ) (hab : a ≠ b)
    (hfaces : ∀ Φ : Set V, Convex ℝ Φ → IsExtreme ℝ F Φ → Φ ≠ F → Bornology.IsBounded Φ)
    (hunb : ¬ Bornology.IsBounded F) (R : ℝ) : ∃ x ∈ F.extremePoints ℝ, R < ‖x‖ := by
  by_contra hcon
  push Not at hcon
  apply hunb
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := R)).subset fun y hy => ?_
  rw [mem_closedBall_zero_iff]
  refine norm_le_of_frontier hF hcv ha hb hab (fun z hz hzi => ?_) hy
  obtain ⟨Φ, hΦc, hΦ, hzΦ, hΦF⟩ := exists_face_of_not_mem_intrinsicInterior hcv hz hzi
  have hΦk : IsCompact Φ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_face hF hΦ hΦc) (hfaces Φ hΦc hΦ hΦF)
  have hz' : z ∈ convexHull ℝ (Φ.extremePoints ℝ) := by
    rw [ProjectiveFaces.Hull.exactExt hΦk hΦc]; exact hzΦ
  have hsub : convexHull ℝ (Φ.extremePoints ℝ) ⊆ Metric.closedBall 0 R :=
    convexHull_min (fun x hx => mem_closedBall_zero_iff.2
      (hcon x (hΦ.extremePoints_subset_extremePoints hx))) (convex_closedBall 0 R)
  exact mem_closedBall_zero_iff.1 (hsub hz')

/-- **A limiting direction.** If `‖xs n‖ > n` for all `n`, there is a unit vector `u` such that
every closed set `C` containing all segments `[q, xs n]` contains the ray `q + [0, ∞) u`. -/
theorem exists_limit_direction (xs : ℕ → V) (hxs : ∀ n : ℕ, (n : ℝ) < ‖xs n‖) :
    ∃ u : V, ‖u‖ = 1 ∧ ∀ (C : Set V) (q : V), IsClosed C → (∀ n, segment ℝ q (xs n) ⊆ C) →
      ∀ t : ℝ, 0 ≤ t → q + t • u ∈ C := by
  have hpos : ∀ n, 0 < ‖xs n‖ := fun n => lt_of_le_of_lt (Nat.cast_nonneg n) (hxs n)
  have hsph : ∀ n, ‖xs n‖⁻¹ • xs n ∈ Metric.sphere (0 : V) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']
  obtain ⟨u, hu, φ, hφ, hlim⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hsph
  refine ⟨u, mem_sphere_zero_iff_norm.1 hu, fun C q hC hseg t ht => ?_⟩
  have hnorm : Tendsto (fun n => ‖xs (φ n)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    exact le_trans (by exact_mod_cast hφ.id_le n) (hxs (φ n)).le
  have hcoef : Tendsto (fun n => t / ‖xs (φ n)‖) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnorm
  have hpt : Tendsto (fun n => q + t • (‖xs (φ n)‖⁻¹ • xs (φ n)) - (t / ‖xs (φ n)‖) • q)
      atTop (𝓝 (q + t • u)) := by
    have := ((hlim.const_smul t).const_add q).sub (hcoef.smul_const q)
    simpa using this
  refine hC.mem_of_tendsto hpt ?_
  filter_upwards [hnorm.eventually_ge_atTop t] with n hn
  have hp := hpos (φ n)
  apply hseg (φ n)
  refine ⟨1 - t / ‖xs (φ n)‖, t / ‖xs (φ n)‖, by rw [sub_nonneg, div_le_one hp]; exact hn,
    div_nonneg ht hp.le, by ring, ?_⟩
  rw [smul_smul, div_eq_mul_inv, sub_smul, one_smul]; abel

end ProjectiveFaces.Closed
