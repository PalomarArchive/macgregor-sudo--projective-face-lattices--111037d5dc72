module

public import ProjectiveFaces.Closed.Split
public import ProjectiveFaces.Closed.Lines

/-!
# A line-free closed convex set with projective face lattice is compact

Let `K ⊆ ℝ^N` be closed, convex and line-free, with an order isomorphism from the flats of a
projective space of projective dimension `r ≥ 2` onto its faces. Then `K` is compact
(`isCompact_of_flatIso`).

The proof follows the paper. Faces corresponding to points are singletons of extreme points
(`flatIso_singleton`), because every nonempty closed line-free convex set has an extreme point.
If `K` were unbounded, take an unbounded face `F` of least dimension. Its proper faces are
compact, so `F` has extreme points `x_j` escaping to infinity; their directions converge to a
unit vector `u` that recedes from every point of `F`. Choose an extreme point `q` outside `F` (or
any extreme point if `F = K`) and let `G` be the face joining `F` and `q`. The segments `[q, x_j]`
lie in the line faces `q x_j`, which are proper faces of `G`, so the ray `q + [0, ∞) u` lies in
`G` and `q + u` lies in its relative boundary. A proper face of `G` containing `q + u` contains the
whole ray; so does a maximal proper face `B` of `G` containing it, and `u` recedes from `B`. In the
projective space of faces of `G`, the hyperplane `B` meets the line spanned by two extreme points
of `F`, so `F ∩ B` is nonempty; it is a proper face of `F` (otherwise `G ⊆ B`), and it contains a
ray in direction `u`. This contradicts the minimality of `F`.
-/

@[expose] public section

namespace ProjectiveFaces.Closed

open Set Module ProjectiveFacesTargets ProjectiveFaces.Incidence
open ProjectiveFaces.Faces hiding Face

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)}

section Transfer

variable (e : Flat ℒ ≃o Face K)

/-- The empty flat corresponds to the empty face. -/
theorem flatIso_empty : (e ⟨∅, Incidence.isFlat_empty⟩).1 = ∅ := by
  let E0 : Face K := ⟨∅, convex_empty, ⟨empty_subset K, fun _ _ _ _ _ hz _ =>
    absurd hz (notMem_empty _)⟩⟩
  have h : e ⟨∅, Incidence.isFlat_empty⟩ ≤ E0 := by
    rw [← e.le_symm_apply]; exact empty_subset _
  exact subset_empty_iff.1 h

/-- The whole space corresponds to the whole set. -/
theorem flatIso_univ (hcv : Convex ℝ K) : (e ⟨univ, Incidence.isFlat_univ⟩).1 = K := by
  let EK : Face K := ⟨K, hcv, IsExtreme.refl ℝ K⟩
  have h : EK ≤ e ⟨univ, Incidence.isFlat_univ⟩ := by
    rw [← e.symm_apply_le]; exact subset_univ _
  exact Subset.antisymm (e _).2.2.1 h

/-- A nonempty flat corresponds to a nonempty face. -/
theorem flatIso_nonempty {S : Flat ℒ} (hS : S.1.Nonempty) : (e S).1.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have h1 : e S ≤ e ⟨∅, Incidence.isFlat_empty⟩ := by
    show (e S).1 ⊆ _
    rw [h]; exact empty_subset _
  obtain ⟨p, hp⟩ := hS
  exact (e.le_iff_le.1 h1) hp

/-- A nonempty face corresponds to a nonempty flat. -/
theorem flatIso_symm_nonempty {F : Face K} (hF : F.1.Nonempty) : (e.symm F).1.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have h1 : e.symm F ≤ ⟨∅, Incidence.isFlat_empty⟩ := by
    show (e.symm F).1 ⊆ _
    rw [h]
  rw [e.symm_apply_le, ← Subtype.coe_le_coe, flatIso_empty] at h1
  obtain ⟨x, hx⟩ := hF
  exact h1 hx

/-- Under the isomorphism, a point `p` lies in a flat `S` iff the point of the face `e {p}` lies
in the face `e S`. -/
theorem mem_flat_iff {p : P} {x : U N} (hx : (e ⟨{p}, Incidence.isFlat_singleton p⟩).1 = {x})
    (S : Flat ℒ) : p ∈ S.1 ↔ x ∈ (e S).1 := by
  constructor
  · intro hp
    have h : e ⟨{p}, Incidence.isFlat_singleton p⟩ ≤ e S :=
      e.monotone (show ({p} : Set P) ⊆ S.1 from singleton_subset_iff.2 hp)
    exact h (by rw [hx]; rfl)
  · intro hxS
    have h : e ⟨{p}, Incidence.isFlat_singleton p⟩ ≤ e S := by
      show (e _).1 ⊆ _
      rw [hx]; exact singleton_subset_iff.2 hxS
    exact (e.le_iff_le.1 h) rfl

/-- **Points are extreme points.** If `K` is closed and line-free, the face corresponding
to a point of the projective space is a singleton `{x}` with `x` an extreme point of `K`. -/
theorem flatIso_singleton (hK : IsClosed K) (hline : LineFree K) (p : P) :
    ∃ x ∈ K.extremePoints ℝ, (e ⟨{p}, Incidence.isFlat_singleton p⟩).1 = {x} := by
  set A := e ⟨{p}, Incidence.isFlat_singleton p⟩ with hA
  have hAne : A.1.Nonempty := flatIso_nonempty e ⟨p, rfl⟩
  obtain ⟨x, hx⟩ := exists_extremePoint (isClosed_face hK A.2.2 A.2.1) A.2.1 hAne
    (hline.mono A.2.2.1)
  have hxK : IsExtreme ℝ K {x} := face_trans A.2.2 (isExtreme_singleton.2 hx)
  let X : Face K := ⟨{x}, convex_singleton x, hxK⟩
  have hXA : X ≤ A := singleton_subset_iff.2 hx.1
  have h1 : e.symm X ≤ ⟨{p}, Incidence.isFlat_singleton p⟩ := by rw [e.symm_apply_le]; exact hXA
  obtain ⟨y, hy⟩ := flatIso_symm_nonempty e (F := X) ⟨x, rfl⟩
  have hyp : y = p := h1 hy
  have h3 : e.symm X = ⟨{p}, Incidence.isFlat_singleton p⟩ :=
    Subtype.ext (Subset.antisymm h1 (singleton_subset_iff.2 (hyp ▸ hy)))
  refine ⟨x, isExtreme_singleton.1 hxK, ?_⟩
  have : A = X := by rw [hA, ← h3, e.apply_symm_apply]
  rw [this]

/-- Every extreme point is the point of some singleton flat. -/
theorem exists_flat_singleton (hK : IsClosed K) (hline : LineFree K) {x : U N}
    (hx : x ∈ K.extremePoints ℝ) : ∃ p : P, (e ⟨{p}, Incidence.isFlat_singleton p⟩).1 = {x} := by
  let X : Face K := ⟨{x}, convex_singleton x, isExtreme_singleton.2 hx⟩
  obtain ⟨p, hp⟩ := flatIso_symm_nonempty e (F := X) ⟨x, rfl⟩
  obtain ⟨y, -, hy⟩ := flatIso_singleton e hK hline p
  refine ⟨p, ?_⟩
  have h := (mem_flat_iff e hy _).1 hp
  rw [e.apply_symm_apply] at h
  rw [hy, mem_singleton_iff.1 h]

end Transfer

/-- If `s > 1`, the point `x + u` lies in the open segment from `x` to `x + s u`. -/
theorem mem_openSegment_ray {x u : U N} {s : ℝ} (hs : 1 < s) :
    x + u ∈ openSegment ℝ x (x + s • u) := by
  have hs0 : s ≠ 0 := by positivity
  refine ⟨1 - 1 / s, 1 / s, ?_, by positivity, by ring, ?_⟩
  · rw [sub_pos, div_lt_one (by linarith)]; exact hs
  · rw [smul_add, smul_smul, one_div, inv_mul_cancel₀ hs0, one_smul, ← add_assoc, ← add_smul,
      sub_add_cancel, one_smul]

/-- **Compactness.** A closed convex line-free set in `ℝ^N` whose face lattice is isomorphic to
the lattice of flats of a projective space of projective dimension `r ≥ 2` is compact. -/
theorem isCompact_of_flatIso (hK : IsClosed K) (hcv : Convex ℝ K) (hline : LineFree K)
    (hP : IsProjectiveSpace ℒ) {r : ℕ} (hr : 2 ≤ r) (hdim : HasProjDim ℒ r)
    (e : Flat ℒ ≃o Face K) : IsCompact K := by
  classical
  refine Metric.isCompact_of_isClosed_isBounded hK ?_
  by_contra hunbK
  -- points of the projective space and extreme points
  choose pt hpt_ext hpt using flatIso_singleton e hK hline
  have hmem : ∀ (p : P) (S : Flat ℒ), p ∈ S.1 ↔ pt p ∈ (e S).1 :=
    fun p S => mem_flat_iff e (hpt p) S
  have hpt_inj : ∀ p p' : P, pt p = pt p' → p = p' := by
    intro p p' h
    have h1 : e ⟨{p}, Incidence.isFlat_singleton p⟩ = e ⟨{p'}, Incidence.isFlat_singleton p'⟩ :=
      Subtype.ext (by rw [hpt, hpt, h])
    exact singleton_eq_singleton_iff.1 (congrArg Subtype.val (e.injective h1))
  have hext_pt : ∀ x ∈ K.extremePoints ℝ, ∃ p, pt p = x := by
    intro x hx
    obtain ⟨p, hp⟩ := exists_flat_singleton e hK hline hx
    refine ⟨p, ?_⟩
    have h := hpt p
    rw [hp] at h
    exact (singleton_eq_singleton_iff.1 h).symm
  -- an unbounded face of least dimension
  have hex : ∃ n, ∃ F : Face K, ¬ Bornology.IsBounded F.1 ∧
      finrank ℝ (vectorSpan ℝ F.1) = n :=
    ⟨_, ⟨K, hcv, IsExtreme.refl ℝ K⟩, hunbK, rfl⟩
  obtain ⟨F, hFunb, hFn⟩ := Nat.find_spec hex
  have hFmin : ∀ G : Face K, ¬ Bornology.IsBounded G.1 →
      finrank ℝ (vectorSpan ℝ F.1) ≤ finrank ℝ (vectorSpan ℝ G.1) := by
    intro G hG
    rw [hFn]; exact Nat.find_min' hex ⟨G, hG, rfl⟩
  have hFc : IsClosed F.1 := isClosed_face hK F.2.2 F.2.1
  have hFfaces : ∀ Φ : Set (U N), Convex ℝ Φ → IsExtreme ℝ F.1 Φ → Φ ≠ F.1 →
      Bornology.IsBounded Φ := by
    intro Φ hΦc hΦ hΦF
    by_contra hΦu
    rcases Φ.eq_empty_or_nonempty with h0 | hne
    · exact hΦu (h0 ▸ Bornology.isBounded_empty)
    have hlt := finrank_vectorSpan_lt_of_face hΦ hΦc hne hΦF
    have h2 := hFmin ⟨Φ, hΦc, face_trans F.2.2 hΦ⟩ hΦu
    exact absurd h2 (not_le.2 hlt)
  -- the flat of `F` has two distinct points
  set S := e.symm F with hSdef
  have heS : e S = F := e.apply_symm_apply F
  have hFne : F.1.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hFunb (h ▸ Bornology.isBounded_empty)
  obtain ⟨p₀, hp₀⟩ := flatIso_symm_nonempty e hFne
  have hFS : ∀ p, p ∈ S.1 ↔ pt p ∈ F.1 := fun p => by rw [hmem p S, heS]
  obtain ⟨p₁, hp₁S, hp₁0⟩ : ∃ p₁ ∈ S.1, p₁ ≠ p₀ := by
    by_contra hcon
    push Not at hcon
    have hS1 : S = ⟨{p₀}, Incidence.isFlat_singleton p₀⟩ :=
      Subtype.ext (Subset.antisymm (fun p hp => hcon p hp) (singleton_subset_iff.2 hp₀))
    apply hFunb
    rw [← heS, hS1, hpt]
    exact Bornology.isBounded_singleton
  have ha : pt p₀ ∈ F.1.extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset F.2.2.1 ⟨(hFS p₀).1 hp₀, hpt_ext p₀⟩
  have hb : pt p₁ ∈ F.1.extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset F.2.2.1 ⟨(hFS p₁).1 hp₁S, hpt_ext p₁⟩
  have hab : pt p₀ ≠ pt p₁ := fun h => hp₁0 (hpt_inj _ _ h).symm
  -- the point `q`
  obtain ⟨q, hqS⟩ : ∃ q, q ∉ S.1 ∨ S.1 = univ := by
    by_cases hU : S.1 = univ
    · exact ⟨p₀, Or.inr hU⟩
    · obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 hU
      exact ⟨q, Or.inl hq⟩
  -- the face `G` joining `F` and `q`
  have hT : IsFlat ℒ (joinSet ℒ S.1 {q}) := isFlat_joinSet hP S.2 (Incidence.isFlat_singleton q)
  set T : Flat ℒ := ⟨_, hT⟩ with hTdef
  set G := e T with hGdef
  have hST : S.1 ⊆ T.1 := fun x hx => ⟨x, hx, q, rfl, mem_pj_left⟩
  have hqT : q ∈ T.1 := ⟨p₀, hp₀, q, rfl, mem_pj_right hP⟩
  have hqG : pt q ∈ G.1 := (hmem q T).1 hqT
  have hGmin : ∀ B : Face K, F.1 ⊆ B.1 → pt q ∈ B.1 → G.1 ⊆ B.1 := by
    intro B hFB hqB
    have h1 : S ≤ e.symm B := by rw [e.le_symm_apply, heS]; exact hFB
    have h2 : q ∈ (e.symm B).1 := by rw [hmem, e.apply_symm_apply]; exact hqB
    have h3 : T ≤ e.symm B := joinSet_subset (e.symm B).2 h1 (singleton_subset_iff.2 h2)
    have h4 := e.monotone h3
    rwa [e.apply_symm_apply] at h4
  have hGc : IsClosed G.1 := isClosed_face hK G.2.2 G.2.1
  -- extreme points of `F` escaping to infinity
  have hesc := exists_extremePoint_norm_gt hFc F.2.1 ha hb hab hFfaces hFunb
  choose xs hxs_ext hxs_norm using fun n : ℕ => hesc (n + ‖pt q‖)
  have hxsK : ∀ n, xs n ∈ K.extremePoints ℝ :=
    fun n => F.2.2.extremePoints_subset_extremePoints (hxs_ext n)
  choose ps hps using fun n => hext_pt (xs n) (hxsK n)
  have hpsS : ∀ n, ps n ∈ S.1 := fun n => (hFS _).2 (by rw [hps]; exact (hxs_ext n).1)
  have hpsq : ∀ n, q ≠ ps n := by
    intro n h
    have h1 := hxs_norm n
    rw [← hps n, ← h] at h1
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  -- the line faces `q x_n`
  let Φ : ℕ → Face K := fun n => e ⟨pj ℒ q (ps n), isFlat_pj hP _ _⟩
  have hΦG : ∀ n, (Φ n).1 ⊆ G.1 := fun n =>
    e.monotone (show pj ℒ q (ps n) ⊆ T.1 from pj_subset hT hqT (hST (hpsS n)))
  have hΦne : ∀ n, (Φ n).1 ≠ G.1 := by
    intro n h
    have h1 : (⟨pj ℒ q (ps n), isFlat_pj hP _ _⟩ : Flat ℒ) = T := e.injective (Subtype.ext h)
    exact line_ne_joinSet hP hr hdim S.2 hp₀ hp₁S (Ne.symm hp₁0) hqS (hpsq n)
      (congrArg Subtype.val h1)
  have hsegΦ : ∀ n, segment ℝ (pt q) (xs n) ⊆ (Φ n).1 := by
    intro n
    apply (Φ n).2.1.segment_subset
    · exact (hmem q _).1 mem_pj_left
    · rw [← hps n]; exact (hmem _ _).1 (mem_pj_right hP)
  have hΦfr : ∀ n, (Φ n).1 ⊆ intrinsicFrontier ℝ G.1 := fun n =>
    face_subset_intrinsicFrontier ((subfaceInterval G.2.2 (hΦG n)).1 (Φ n).2.2) (hΦne n)
  -- the limiting direction
  obtain ⟨u, hu1, hlim⟩ := exists_limit_direction xs (fun n => by
    have := hxs_norm n; linarith [norm_nonneg (pt q)])
  have hFrec : ∀ y ∈ F.1, ∀ t : ℝ, 0 ≤ t → y + t • u ∈ F.1 := fun y hy =>
    hlim F.1 y hFc (fun n => F.2.1.segment_subset hy (hxs_ext n).1)
  have hGray : ∀ t : ℝ, 0 ≤ t → pt q + t • u ∈ G.1 :=
    hlim G.1 (pt q) hGc (fun n => (hsegΦ n).trans (hΦG n))
  have hfrc : IsClosed (intrinsicFrontier ℝ G.1) :=
    isClosed_intrinsicFrontier (AffineSubspace.isClosed_of_finiteDimensional _)
  have hqu : pt q + (1 : ℝ) • u ∈ intrinsicFrontier ℝ G.1 :=
    hlim _ _ hfrc (fun n => (hsegΦ n).trans (hΦfr n)) 1 zero_le_one
  rw [one_smul] at hqu
  have hqu' : pt q + u ∉ intrinsicInterior ℝ G.1 := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hqu; exact hqu.2
  have hquG : pt q + u ∈ G.1 := by simpa using hGray 1 zero_le_one
  -- a proper face `H` of `G` through `q + u` contains the ray
  obtain ⟨H, hHc, hH, hquH, hHG⟩ := exists_face_of_not_mem_intrinsicInterior G.2.1 hquG hqu'
  have hqH : pt q ∈ H :=
    hH.left_mem_of_mem_openSegment hqG (hGray 2 (by norm_num)) hquH
      (mem_openSegment_ray (by norm_num))
  have hHray : ∀ t : ℝ, 0 ≤ t → pt q + t • u ∈ H := by
    intro t ht
    rcases le_or_gt t 1 with ht1 | ht1
    · exact mem_of_chord hHc hqH (by simpa using hquH) ht ht1
    · exact hH.right_mem_of_mem_openSegment hqG (hGray t (by linarith)) hquH
        (mem_openSegment_ray ht1)
  -- a maximal proper face `B` of `G` containing `H`
  obtain ⟨B, hBc, hB, hBG, hHB, hBmax⟩ := exists_maximal_face hH hHc hHG
  have hBK : IsExtreme ℝ K B := face_trans G.2.2 hB
  have hBcl : IsClosed B := isClosed_face hGc hB hBc
  have hBrec : ∀ y ∈ B, ∀ t : ℝ, 0 ≤ t → y + t • u ∈ B := fun y hy t ht =>
    recession hBcl hBc (fun t ht => hHB (hHray t ht)) hy ht
  -- the hyperplane `B` meets `F`
  set Bf : Face K := ⟨B, hBc, hBK⟩ with hBfdef
  set R := e.symm Bf with hRdef
  have heR : e R = Bf := e.apply_symm_apply _
  have hRT : R.1 ⊆ T.1 := (e.symm_apply_le.2 (show B ⊆ G.1 from hB.1) : R ≤ T)
  have hqR : q ∈ R.1 := by rw [hmem, heR]; exact hHB hqH
  have hRmax : ∀ J : Set P, IsFlat ℒ J → R.1 ⊆ J → J ⊆ T.1 → J = R.1 ∨ J = T.1 := by
    intro J hJ hRJ hJT
    have h1 : B ⊆ (e ⟨J, hJ⟩).1 := by
      have h := e.monotone (show R ≤ ⟨J, hJ⟩ from hRJ)
      rw [heR] at h; exact h
    have h2 : (e ⟨J, hJ⟩).1 ⊆ G.1 := e.monotone (show (⟨J, hJ⟩ : Flat ℒ) ≤ T from hJT)
    rcases hBmax _ (e ⟨J, hJ⟩).2.1 ((subfaceInterval G.2.2 h2).1 (e ⟨J, hJ⟩).2.2) h1 with h | h
    · left
      have h3 : e ⟨J, hJ⟩ = e R := Subtype.ext (by rw [h, heR])
      exact congrArg Subtype.val (e.injective h3)
    · right
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
  obtain ⟨c, hc, hcR⟩ := exists_mem_line_inter_hyperplane hP R.2 T.2 hRT ⟨q, hqR⟩ hRmax
    (hST hp₀) (hST hp₁S) (Ne.symm hp₁0)
  have hcF : pt c ∈ F.1 := (hFS c).1 (pj_subset S.2 hp₀ hp₁S hc)
  have hcB : pt c ∈ B := by
    have h := (hmem c R).1 hcR
    rw [heR] at h; exact h
  -- `F ∩ B` is a proper, unbounded face of `F`
  have hFB : F.1 ∩ B ≠ F.1 := by
    intro h
    have hFsub : F.1 ⊆ B := h ▸ inter_subset_right
    exact hBG (Subset.antisymm hB.1 (hGmin Bf hFsub (hHB hqH)))
  have hFBunb : ¬ Bornology.IsBounded (F.1 ∩ B) := by
    intro hbd
    obtain ⟨M, hM⟩ := hbd.subset_closedBall (0 : U N)
    set t := |M| + ‖pt c‖ + 1 with htdef
    have ht : 0 ≤ t := by positivity
    have hmemt := hM ⟨hFrec _ hcF t ht, hBrec _ hcB t ht⟩
    rw [mem_closedBall_zero_iff] at hmemt
    have h1 : ‖t • u‖ ≤ ‖pt c + t • u‖ + ‖pt c‖ := by
      have := norm_sub_le (pt c + t • u) (pt c)
      simpa using this
    rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg ht] at h1
    linarith [le_abs_self M]
  have hFBface : IsExtreme ℝ F.1 (F.1 ∩ B) :=
    (subfaceInterval F.2.2 inter_subset_left).1 (F.2.2.inter hBK)
  have hlt := finrank_vectorSpan_lt_of_face hFBface (F.2.1.inter hBc) ⟨pt c, hcF, hcB⟩ hFB
  have h2 := hFmin ⟨F.1 ∩ B, F.2.1.inter hBc, F.2.2.inter hBK⟩ hFBunb
  exact absurd h2 (not_le.2 hlt)

end ProjectiveFaces.Closed
