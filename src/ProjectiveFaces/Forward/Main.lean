module

public import ProjectiveFaces.Forward.Span
public import ProjectiveFaces.Forward.Form
public import ProjectiveFaces.TwoCentre.Main

/-!
# The forward direction of Theorem 6.1

Let `K ⊆ ℝ^N` be a compact convex body with full affine hull, `c` an interior point, `M` its
extreme points and `E` the family of normalized supports vanishing at two distinct extreme points.
Suppose `M` is a compact connected embedded `C²` manifold of positive dimension `m`, every pair of
distinct extreme points close to the diagonal shares a member of `E`, and `E` is a compact embedded
`C¹` manifold of dimension `e`. Then `K` is affinely isomorphic to `S₃(D)` for one of
`D = ℝ, ℂ, ℍ, 𝕆`, and `m = e = 2 dim D`.

Proof, following the paper. By compactness hypothesis (a) holds below a uniform distance `δ`
(`SupportBase.nearPairs`). The exposed points `U` (Lemma 6.6, `Variation.supportBoundary`) are
relatively open and dense in `M`. For `p ∈ U` the points of `M` within `δ/2` of `p` form a patch:
every nonempty relatively open part spans (`span_of_open`), `p` carries the coordinates of
Proposition 6.3, and at every `q ∈ U` within `δ/2` of `p` the determinant in the coordinates at `q`
is a nondegenerate quadratic form vanishing on the normal coordinates of the patch
(`nullAt_of_exposed`), since all its points lie within `δ` of `q`. These patches cover `M` by
density, and Lemma 6.5 (`TwoCentre.twoCentre`) applies.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Forward

open Set Filter Metric ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.SupportData
  ProjectiveFaces.Graph ProjectiveFaces.Variation ProjectiveFaces.TwoCentre
open scoped _root_.Topology

variable {N : ℕ}

theorem allowed_of {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) : Allowed 3 d := by
  unfold Allowed; omega

/-- **Patches cover the extreme set.** Under the hypotheses of Theorem 6.1, with `m = 2d`, every
extreme point lies in a patch in the sense of Lemma 6.5. -/
theorem patchCover {m e d : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hMc : IsCompact (K.extremePoints ℝ)) (hMconn : IsConnected (K.extremePoints ℝ))
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    (hmd : m = 2 * d) :
    ∀ x ∈ K.extremePoints ℝ, ∃ P : Set (U N), x ∈ P ∧ IsPatch (K.extremePoints ℝ) P d := by
  have hSB := supportBoundary hne hKc hcv hfull hc hMc hMconn hM hm ha hEc hE
  obtain ⟨δ, hδ, hpair⟩ := (nearPairs hMc).1 ha
  obtain ⟨OU, hOU, hOUeq⟩ := hSB.1
  intro x hx
  obtain ⟨p, hpB, hpU⟩ := hSB.2.1 (ball x (δ / 2)) isOpen_ball
    ⟨x, mem_ball_self (half_pos hδ), hx⟩
  set P := ball p (δ / 2) ∩ K.extremePoints ℝ with hPdef
  have hPM : P ⊆ K.extremePoints ℝ := inter_subset_right
  refine ⟨P, ⟨by rw [mem_ball_comm]; exact hpB, hx⟩, ⟨ball p (δ / 2), isOpen_ball, rfl⟩,
    fun O hO hOne => ?_, p, ⟨mem_ball_self (half_pos hδ), hpU.1⟩, ?_, ?_⟩
  · -- open parts span
    have hset : O ∩ P = (O ∩ ball p (δ / 2)) ∩ K.extremePoints ℝ := by
      rw [hPdef, inter_assoc]
    rw [hset] at hOne ⊢
    exact span_of_open hne hKc hcv hfull hc hMc hMconn hM hm ha hEc hE
      (hO.inter isOpen_ball) hOne
  · -- the coordinates of Proposition 6.3 at the centre
    obtain ⟨b, f, A, Ω, W, hg⟩ := hM p hpU.1
    obtain ⟨d', -, hmd', -, -, hall⟩ := hSB.2.2 p hpU
    obtain rfl : d' = d := by omega
    obtain ⟨-, -, -, σ, χ, hσ, hσr, hχ, hχr, hJ, -⟩ := hall b A Ω f W hg
    exact ⟨m, b, f, ⟨A, Ω, W, hg⟩, σ, χ, hσ, hσr, hχ, hχr, hJ⟩
  · -- the quadric hypothesis near the centre
    have hpOU : p ∈ OU := by
      have : p ∈ OU ∩ K.extremePoints ℝ := by rw [hOUeq]; exact hpU
      exact this.1
    have h1 : ∀ᶠ q in 𝓝[K.extremePoints ℝ] p, q ∈ OU :=
      nhdsWithin_le_nhds (hOU.mem_nhds hpOU)
    have h2 : ∀ᶠ q in 𝓝[K.extremePoints ℝ] p, q ∈ ball p (δ / 2) :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (half_pos hδ)))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with q hqO hqB hqM
    have hqU : q ∈ exposedSet K c := by rw [← hOUeq]; exact ⟨hqO, hqM⟩
    refine nullAt_of_exposed hne hKc hcv hfull hc hMc hMconn hM hm ha hEc hE hqU hPM
      fun y hy hyq => hpair q hqM y hy.2 ?_ (Ne.symm hyq)
    have h3 : dist q p < δ / 2 := hqB
    have h4 : dist p y < δ / 2 := by rw [dist_comm]; exact hy.1
    calc dist q y ≤ dist q p + dist p y := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h3 h4
      _ = δ := add_halves δ

/-- **Theorem 6.1, forward direction.** Let `K ⊆ ℝ^N` be a nonempty compact convex body with full
affine hull and `c` an interior point. Suppose the extreme points form a compact connected
embedded `C²` manifold of positive dimension `m`; some neighbourhood of the diagonal of `M × M`
has each pair of distinct points vanishing together on some member of the family `E` of
normalized supports with two distinct extreme zeros; and `E` is compact and an embedded `C¹`
manifold of dimension `e`. Then `K` is affinely isomorphic to `S₃(D)`, `d = dim D ∈ {1, 2, 4, 8}`,
and `m = e = 2d`. -/
theorem supportRecognition :
    ∀ (N : ℕ) (K : Set (U N)) (c : U N) (m e : ℕ),
      K.Nonempty → IsCompact K → Convex ℝ K → affineSpan ℝ K = ⊤ → c ∈ interior K →
      IsCompact (Set.extremePoints ℝ K) → IsConnected (Set.extremePoints ℝ K) →
      Embedded 2 (Set.extremePoints ℝ K) m → 0 < m →
      (∃ O : Set (U N × U N), IsOpen O ∧ (∀ p ∈ Set.extremePoints ℝ K, (p, p) ∈ O) ∧
        ∀ p ∈ Set.extremePoints ℝ K, ∀ q ∈ Set.extremePoints ℝ K, (p, q) ∈ O → p ≠ q →
          ∃ ε ∈ supportFamily K c, affEval ε p = 0 ∧ affEval ε q = 0) →
      IsCompact (supportFamily K c) → Embedded 1 (supportFamily K c) e →
      ∃ d : ℕ, Allowed 3 d ∧ AffIsoOn K (St 3 d) ∧ m = 2 * d ∧ e = 2 * d := by
  intro N K c m e hne hKc hcv hfull hc hMc hMconn hM hm ha hEc hE
  have ha' : NearPairs K c := ha
  have hSB := supportBoundary hne hKc hcv hfull hc hMc hMconn hM hm ha' hEc hE
  obtain ⟨p₀, -, hp₀⟩ := hSB.2.1 univ isOpen_univ (by simpa using hMconn.nonempty)
  obtain ⟨d, hd, hmd, hed, -, -⟩ := hSB.2.2 p₀ hp₀
  have hcover := patchCover hne hKc hcv hfull hc hMc hMconn hM hm ha' hEc hE hmd
  obtain ⟨-, -, -, -, -, -, hAff⟩ :=
    twoCentre (allowed_of hd) K hKc hcv hfull hMc hMconn hM hcover
  exact ⟨d, allowed_of hd, hAff.2, hmd, hed⟩

end ProjectiveFaces.Forward
