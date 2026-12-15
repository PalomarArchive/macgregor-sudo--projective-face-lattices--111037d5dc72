module

public import ProjectiveFaces.DiscProduct.Family
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The product of two discs: hypothesis (b) holds and hypothesis (a) fails

The support family of `D × D` at its centre is a compact embedded smooth curve (two circles), so
hypothesis (b) of the theorem on nearby supporting hyperplanes holds. The torus of extreme points
is a compact connected smooth surface. But pairs of distinct points of the torus arbitrarily close
to the diagonal share no support, so hypothesis (a) fails.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.DiscProduct

open ProjectiveFacesTargets ProjectiveFaces.SupportBase Set
open scoped ContDiff

/-- Parametrization of the first circle of functionals. -/
def fam1Pt (t : ℝ) : ℝ × U 4 := (1, ![-Real.cos t, -Real.sin t, 0, 0])

/-- Parametrization of the second circle of functionals. -/
def fam2Pt (t : ℝ) : ℝ × U 4 := (1, ![0, 0, -Real.cos t, -Real.sin t])

theorem contDiff_fam1Pt {n : WithTop ℕ∞} : ContDiff ℝ n fam1Pt :=
  contDiff_const.prodMk (contDiff_vec4 Real.contDiff_cos.neg Real.contDiff_sin.neg contDiff_const
    contDiff_const)

theorem contDiff_fam2Pt {n : WithTop ℕ∞} : ContDiff ℝ n fam2Pt :=
  contDiff_const.prodMk (contDiff_vec4 contDiff_const contDiff_const Real.contDiff_cos.neg
    Real.contDiff_sin.neg)

theorem contDiff_ecoord (i : Fin 4) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun e : ℝ × U 4 => -e.2 i :=
  ((contDiff_coord i).comp contDiff_snd).neg

theorem fam_embedded_aux {i j : Fin 4} (F : Set (ℝ × U 4)) (G : Set (ℝ × U 4))
    (φ : ℝ → ℝ × U 4) (hφ : ContDiff ℝ ∞ φ)
    (hφi : ∀ t, -(φ t).2 i = Real.cos t) (hφj : ∀ t, -(φ t).2 j = Real.sin t)
    (hφF : ∀ t, φ t ∈ F)
    (hF : ∀ e ∈ F, (-e.2 i) ^ 2 + (-e.2 j) ^ 2 = 1 ∧
      ∀ t, Real.cos t = -e.2 i → Real.sin t = -e.2 j → φ t = e)
    (hG : ∀ e ∈ G, e.2 i = 0 ∧ e.2 j = 0) {e : ℝ × U 4} (he : e ∈ F) :
    ∃ (b : ℕ) (f : U 1 → U b), GraphAt ∞ (F ∪ G) e 1 b f := by
  obtain ⟨hu, hpar⟩ := hF e he
  obtain ⟨a, ha0, ha1⟩ := circle_exists hu
  rw [← hpar a ha0 ha1]
  let V : Set ℝ := Ioo (a - Real.pi) (a + Real.pi)
  have hc : ContDiff ℝ ∞ fun e : ℝ × U 4 => cpt (-e.2 i) (-e.2 j) :=
    contDiff_cpt (contDiff_ecoord i) (contDiff_ecoord j)
  let O : Set (ℝ × U 4) := {e | cpt (-e.2 i) (-e.2 j) ∈ angleDom a}
  let ψ : ℝ × U 4 → ℝ := fun e => angleAt a (cpt (-e.2 i) (-e.2 j))
  have hO : IsOpen O := (isOpen_angleDom a).preimage hc.continuous
  have hψ : ContDiffOn ℝ ∞ ψ O := (contDiffOn_angleAt a).comp hc.contDiffOn fun _ h => h
  have hmaps : MapsTo φ V O := fun t ht => by
    show cpt (-(φ t).2 i) (-(φ t).2 j) ∈ angleDom a
    rw [hφi, hφj, cpt_exp]; exact exp_mem_angleDom ht
  have hleft : ∀ t ∈ V, ψ (φ t) = t := fun t ht => by
    show angleAt a (cpt (-(φ t).2 i) (-(φ t).2 j)) = t
    rw [hφi, hφj, cpt_exp, angleAt_exp ht]
  have himg : (F ∪ G) ∩ O = φ '' V := by
    refine Subset.antisymm (fun x ⟨hx, hxO⟩ => ?_) ?_
    · rcases hx with hx | hx
      · obtain ⟨hxu, hxpar⟩ := hF x hx
        refine ⟨ψ x, angleAt_mem hxO, ?_⟩
        obtain ⟨c0, c1⟩ := circle_angle a hxu
        exact hxpar _ c0 c1
      · exfalso
        obtain ⟨h0, h1⟩ := hG x hx
        have : cpt (-x.2 i) (-x.2 j) = 0 := by rw [h0, h1]; apply Complex.ext <;> simp [cpt]
        exact zero_not_mem_angleDom a (this ▸ hxO)
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨Or.inl (hφF t), hmaps ht⟩
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  exact Atlas.graphOfParam (by simp) hfin isOpen_Ioo hO hφ.contDiffOn hψ hmaps hleft himg
    (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : a ∈ V)

theorem fam1Pt_mem (t : ℝ) : fam1Pt t ∈ fam1 :=
  ⟨rfl, by simp [fam1Pt, Real.cos_sq_add_sin_sq], rfl, rfl⟩

theorem fam2Pt_mem (t : ℝ) : fam2Pt t ∈ fam2 :=
  ⟨rfl, rfl, rfl, by simp [fam2Pt, Real.cos_sq_add_sin_sq]⟩

/-- **The support family of `D × D` is an embedded smooth curve.** -/
theorem fam_embedded : Embedded ∞ (fam1 ∪ fam2) 1 := by
  rintro e (he | he)
  · refine fam_embedded_aux (i := 0) (j := 1) fam1 fam2 fam1Pt contDiff_fam1Pt
      (fun t => by simp [fam1Pt]) (fun t => by simp [fam1Pt]) fam1Pt_mem
      (fun e he => ⟨by simpa using he.2.1, fun t h0 h1 => ?_⟩) (fun e he => ⟨he.2.1, he.2.2.1⟩) he
    obtain ⟨h1', -, h2, h3⟩ := he
    ext
    · simp [fam1Pt, h1']
    · rename_i k; fin_cases k <;> simp [fam1Pt, h2, h3] <;> linarith
  · have := fam_embedded_aux (i := 2) (j := 3) fam2 fam1 fam2Pt contDiff_fam2Pt
      (fun t => by simp [fam2Pt]) (fun t => by simp [fam2Pt]) fam2Pt_mem
      (fun e he => ⟨by simpa using he.2.2.2, fun t h0 h1 => by
        obtain ⟨h1', h2, h3, -⟩ := he
        ext
        · simp [fam2Pt, h1']
        · rename_i k; fin_cases k <;> simp [fam2Pt, h2, h3] <;> linarith⟩)
      (fun e he => ⟨he.2.2.1, he.2.2.2⟩) he
    rwa [union_comm] at this

theorem fam_isClosed : IsClosed (fam1 ∪ fam2) := by
  have c : ∀ i : Fin 4, Continuous fun e : ℝ × U 4 => e.2 i :=
    fun i => (continuous_apply i).comp continuous_snd
  refine IsClosed.union ?_ ?_
  · exact (isClosed_eq continuous_fst continuous_const).inter
      ((isClosed_eq (((c 0).pow 2).add ((c 1).pow 2)) continuous_const).inter
        ((isClosed_eq (c 2) continuous_const).inter (isClosed_eq (c 3) continuous_const)))
  · exact (isClosed_eq continuous_fst continuous_const).inter
      ((isClosed_eq (c 0) continuous_const).inter ((isClosed_eq (c 1) continuous_const).inter
        (isClosed_eq (((c 2).pow 2).add ((c 3).pow 2)) continuous_const)))

theorem fam_isCompact : IsCompact (fam1 ∪ fam2) := by
  refine Metric.isCompact_of_isClosed_isBounded fam_isClosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℝ × U 4)) (r := 1)).subset fun e he => ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  have sq1 : ∀ x : ℝ, x ^ 2 ≤ 1 → ‖x‖ ≤ 1 := fun x hx => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]
  rcases he with ⟨h1, hu, h2, h3⟩ | ⟨h1, h0, h1', hu⟩
  · have b0 : ‖e.2 0‖ ≤ 1 := sq1 _ (by nlinarith [sq_nonneg (e.2 1)])
    have b1 : ‖e.2 1‖ ≤ 1 := sq1 _ (by nlinarith [sq_nonneg (e.2 0)])
    refine ⟨by rw [h1]; simp, fun k => ?_⟩
    fin_cases k
    exacts [b0, b1, by simp [h2], by simp [h3]]
  · have b2 : ‖e.2 2‖ ≤ 1 := sq1 _ (by nlinarith [sq_nonneg (e.2 3)])
    have b3 : ‖e.2 3‖ ≤ 1 := sq1 _ (by nlinarith [sq_nonneg (e.2 2)])
    refine ⟨by rw [h1]; simp, fun k => ?_⟩
    fin_cases k
    exacts [by simp [h0], by simp [h1'], b2, b3]

theorem fam_isConnected_fam1 : IsConnected fam1 := by
  have : fam1 = range fam1Pt := by
    refine Subset.antisymm (fun e he => ?_) (range_subset_iff.2 fam1Pt_mem)
    obtain ⟨h1, hu, h2, h3⟩ := he
    obtain ⟨a, ha0, ha1⟩ := circle_exists (x := -e.2 0) (y := -e.2 1) (by linarith [hu])
    refine ⟨a, ?_⟩
    ext
    · simp [fam1Pt, h1]
    · rename_i k; fin_cases k <;> simp [fam1Pt, h2, h3, ha0, ha1]
  rw [this]; exact isConnected_range (contDiff_fam1Pt (n := 0)).continuous

theorem fam_isConnected_fam2 : IsConnected fam2 := by
  have : fam2 = range fam2Pt := by
    refine Subset.antisymm (fun e he => ?_) (range_subset_iff.2 fam2Pt_mem)
    obtain ⟨h1, h2, h3, hu⟩ := he
    obtain ⟨a, ha0, ha1⟩ := circle_exists (x := -e.2 2) (y := -e.2 3) (by linarith [hu])
    refine ⟨a, ?_⟩
    ext
    · simp [fam2Pt, h1]
    · rename_i k; fin_cases k <;> simp [fam2Pt, h2, h3, ha0, ha1]
  rw [this]; exact isConnected_range (contDiff_fam2Pt (n := 0)).continuous

/-- Two points of the torus differing in both coordinates share no support. -/
theorem no_shared_support {p q : U 4} (hp : p ∈ torus) (hq : q ∈ torus)
    (h01 : (p 0, p 1) ≠ (q 0, q 1)) (h23 : (p 2, p 3) ≠ (q 2, q 3)) :
    ¬ SharedSupport discs 0 p q := by
  rintro ⟨e, he, hzp, hzq⟩
  rw [supportFamily_discs] at he
  rcases he with ⟨h1, hu, h2, h3⟩ | ⟨h1, h0, h1', hu⟩
  · -- `e = 1 - a·x`: the first coordinates of `p` and `q` both equal `a`
    rw [affEval_four, h1, h2, h3] at hzp hzq
    have hp' := pair_eq (p0 := -e.2 0) (p1 := -e.2 1) (by linarith [hu]) hp.1.le (by linarith)
    have hq' := pair_eq (p0 := -e.2 0) (p1 := -e.2 1) (by linarith [hu]) hq.1.le (by linarith)
    exact h01 (by rw [hp'.1, hp'.2, hq'.1, hq'.2])
  · rw [affEval_four, h1, h0, h1'] at hzp hzq
    have hp' := pair_eq (p0 := -e.2 2) (p1 := -e.2 3) (by linarith [hu]) hp.2.le (by linarith)
    have hq' := pair_eq (p0 := -e.2 2) (p1 := -e.2 3) (by linarith [hu]) hq.2.le (by linarith)
    exact h23 (by rw [hp'.1, hp'.2, hq'.1, hq'.2])

/-- **Hypothesis (a) fails for `D × D`.** No neighbourhood of the diagonal of the torus has the
property that each of its pairs of distinct points shares a support. -/
theorem not_nearPairs : ¬ NearPairs discs 0 := by
  rw [nearPairs (by rw [extremePoints_discs]; exact torus_isCompact)]
  rintro ⟨δ, hδ, h⟩
  set t := min (δ / 2) 1 with ht
  have ht0 : 0 < t := lt_min (by linarith) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three])
  have hsin' : Real.sin t ≤ t := Real.sin_le ht0.le
  have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have hcos' : Real.cos t ≤ 1 := Real.cos_le_one t
  have hp : torusPt (0, 0) ∈ discs.extremePoints ℝ := by
    rw [extremePoints_discs]; exact torusPt_mem _
  have hq : torusPt (t, t) ∈ discs.extremePoints ℝ := by
    rw [extremePoints_discs]; exact torusPt_mem _
  have hdist : dist (torusPt (0, 0)) (torusPt (t, t)) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro k
    rw [Real.dist_eq]
    fin_cases k <;> simp [torusPt] <;> (try rw [abs_of_nonneg (by linarith)])
    all_goals nlinarith
  have hne : torusPt (0, 0) ≠ torusPt (t, t) := by
    intro h; have := congrFun h 1; simp [torusPt] at this; linarith
  refine no_shared_support (torusPt_mem _) (torusPt_mem _) ?_ ?_
    (h _ hp _ hq hdist hne)
  · intro h; simp [torusPt] at h; linarith [h.2]
  · intro h; simp [torusPt] at h; linarith [h.2]

/-- Lowering the smoothness of an embedded submanifold. -/
theorem embedded_mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {j j' : WithTop ℕ∞}
    (hjj : j' ≤ j) {M : Set X} {m : ℕ} (h : Embedded j M m) : Embedded j' M m := by
  intro p hp
  obtain ⟨b, f, A, Ω, W, h1, h2, h3, h4⟩ := h p hp
  exact ⟨b, f, A, Ω, W, h1, h2, h3.of_le hjj, h4⟩

/-- **Example 8.5 (Hypothesis (a) fails).** For `K = D × D ⊆ ℝ⁴`, the product of two closed unit
discs, and `c = 0`: `K` is a compact convex body of dimension four with `c` interior; its extreme
points form the torus `S¹ × S¹`, a compact connected smooth surface; the support family `E` is the
union of the two disjoint circles `{1 - a·x : |a| = 1}` and `{1 - b·y : |b| = 1}`, a compact
smooth curve, so hypothesis (b) of Theorem 6.1 holds; a support with both linear blocks nonzero
vanishes at one extreme point only; two points of the torus differing in both coordinates share
no support; and hypothesis (a) fails. All hypotheses of Theorem 6.1 other than (a) hold, with
`m = 2` and `e = 1`. -/
theorem productDiscs :
    IsCompact discs ∧ Convex ℝ discs ∧ affineSpan ℝ discs = ⊤ ∧ (0 : U 4) ∈ interior discs ∧
    adim discs = 4 ∧ discs.extremePoints ℝ = torus ∧
    IsCompact torus ∧ IsConnected torus ∧ Embedded ∞ torus 2 ∧
    supportFamily discs 0 = fam1 ∪ fam2 ∧ Disjoint fam1 fam2 ∧
    IsConnected fam1 ∧ IsConnected fam2 ∧
    IsCompact (supportFamily discs 0) ∧ Embedded ∞ (supportFamily discs 0) 1 ∧
    (∀ e : ℝ × U 4, e.1 = 1 → (∀ x ∈ discs, 0 ≤ affEval e x) → (e.2 0, e.2 1) ≠ (0, 0) →
      (e.2 2, e.2 3) ≠ (0, 0) → ∀ p ∈ torus, ∀ q ∈ torus, affEval e p = 0 → affEval e q = 0 →
        p = q) ∧
    (∀ p ∈ torus, ∀ q ∈ torus, (p 0, p 1) ≠ (q 0, q 1) → (p 2, p 3) ≠ (q 2, q 3) →
      ¬ SharedSupport discs 0 p q) ∧
    ¬ NearPairs discs 0 := by
  refine ⟨discs_isCompact, discs_convex, discs_full, zero_mem_interior_discs, adim_discs,
    extremePoints_discs, torus_isCompact, torus_isConnected, torus_embedded, supportFamily_discs,
    fam_disjoint, fam_isConnected_fam1, fam_isConnected_fam2, ?_, ?_,
    fun e h1 hnn ha hb p hp q hq hzp hzq => mixed_single_zero h1 hnn ha hb hp hq hzp hzq,
    fun p hp q hq h01 h23 => no_shared_support hp hq h01 h23, not_nearPairs⟩
  · rw [supportFamily_discs]; exact fam_isCompact
  · rw [supportFamily_discs]; exact fam_embedded

/-- **Example 8.5, as the hypotheses of Theorem 6.1.** Every hypothesis of the forward clause of
Theorem 6.1 holds for `D × D` and `c = 0` with `m = 2` and `e = 1`, except the near-diagonal
condition (a), which fails. -/
theorem productDiscs_hypotheses :
    discs.Nonempty ∧ IsCompact discs ∧ Convex ℝ discs ∧ affineSpan ℝ discs = ⊤ ∧
    (0 : U 4) ∈ interior discs ∧ IsCompact (discs.extremePoints ℝ) ∧
    IsConnected (discs.extremePoints ℝ) ∧ Embedded 2 (discs.extremePoints ℝ) 2 ∧ 0 < 2 ∧
    IsCompact (supportFamily discs 0) ∧ Embedded 1 (supportFamily discs 0) 1 ∧
    ¬ (∃ O : Set (U 4 × U 4), IsOpen O ∧ (∀ p ∈ discs.extremePoints ℝ, (p, p) ∈ O) ∧
        ∀ p ∈ discs.extremePoints ℝ, ∀ q ∈ discs.extremePoints ℝ, (p, q) ∈ O → p ≠ q →
          ∃ ε ∈ supportFamily discs 0, affEval ε p = 0 ∧ affEval ε q = 0) := by
  obtain ⟨hc, hcv, hf, hi, -, hext, htc, htconn, hte, -, -, -, -, hEc, hEe, -, -, hna⟩ :=
    productDiscs
  refine ⟨⟨0, interior_subset hi⟩, hc, hcv, hf, hi, hext ▸ htc, hext ▸ htconn,
    hext ▸ embedded_mono (by simp) hte, two_pos, hEc,
    embedded_mono (by simp) hEe, hna⟩

end ProjectiveFaces.DiscProduct
