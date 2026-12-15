module

public import ProjectiveFaces.Variation.Segment

/-!
# Moving a contact (proof of Lemma 6.6, "For `e ∈ bd D_p` choose `q ∈ Z(e) \ {p}`")

Let `p` be an exposed point with a `C²` local graph `s ↦ p + A⁻¹(s, f s)` of `M = ext K`, let
`g ∈ E` vanish at `p` and at a second extreme point `q`, and let `φ` be an affine functional with
`φ(c) = φ(p) = φ(q) = 0` whose restriction to the tangent space is `-A_g(v, ·)` for some `v`. Then
there are members `ε_t` of `E`, for small `t > 0`, vanishing at `p_t = p + A⁻¹(tv, f(tv))`, with
`ε_t = g + tφ + o(t)` (`variation`).

The construction of the paper: correct `g + tφ` by `o(t)` to a functional `b_t` critical at `p_t`
with `b_t(c) = 1` and `b_t(q) = 0`; take supports `h_t → h` with the single zero `p_t`; let `ε_t`
be the first point of the segment from `b_t` to `h_t` that is nonnegative on `K`. The weight of
`h_t` is `o(t)` because tangent vectors of `E` at `g` vanish at `q`.
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter Asymptotics ProjectiveFacesTargets ProjectiveFaces.SupportBase
  ProjectiveFaces.SupportData ProjectiveFaces.Graph ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

set_option maxHeartbeats 1000000 in
/-- **Variation of a contact.** Under the hypotheses of Theorem 6.1, at an exposed point `p` with a
`C²` local graph, let `g ∈ E` vanish at `p` and at an extreme point `q ≠ p`, and let `φ` vanish at
`c`, `p`, `q` with `φ(A⁻¹(u, 0)) = -A_g(v, u)` for all `u`. Then some members `ε_t ∈ E` (`t > 0`
small) vanish at `p + A⁻¹(tv, f(tv))` and satisfy `(ε_t - g - tφ)/t → 0`. -/
theorem variation {m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hM : Embedded 2 (K.extremePoints ℝ) m)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) {b : ℕ} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)}
    {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W)
    {g : ℝ × U N} (hgE : g ∈ supportFamily K c) (hgp : affEval g p = 0) {q : U N}
    (hqM : q ∈ K.extremePoints ℝ) (hqp : q ≠ p) (hgq : affEval g q = 0)
    {φ : ℝ × U N} {v : U m} (hφc : affEval φ c = 0) (hφp : affEval φ p = 0)
    (hφq : affEval φ q = 0)
    (hφT : ∀ u, linEval φ (A.symm (u, 0)) = -normalDual A g (secondDeriv f v u)) :
    ∃ ε : ℝ → ℝ × U N,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ε t ∈ supportFamily K c ∧
        affEval (ε t) (graphParam p A f (t • v)) = 0) ∧
      Tendsto (fun t => t⁻¹ • (ε t - g - t • φ)) (𝓝[>] 0) (𝓝 0) := by
  classical
  have hM1 : Embedded 1 (K.extremePoints ℝ) m := fun x hx => by
    obtain ⟨b', f', hf'⟩ := hM x hx; exact ⟨b', f', GraphAt.mono hf' (by norm_num)⟩
  have hEcl : IsClosed (supportFamily K c) := hEc.isClosed
  obtain ⟨hpM, h, hh, hz, -⟩ := id hp
  have hhp : affEval h p = 0 := by
    have : p ∈ zeros K h := by rw [hz]; rfl
    exact this.2
  have hg1 : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W := IsGraphAt.mono hg (by norm_num)
  have hgnn : ∀ x ∈ K, 0 ≤ affEval g x := (isSupport_of_mem hgE).1
  have hgc : affEval g c = 1 := (isSupport_of_mem hgE).2.1
  have hgT : ∀ u, linEval g (A.symm (u, 0)) = 0 :=
    (crit_of_support (fun x hx => hgnn x (extremePoints_subset hx)) hgp).2 m b A Ω f W hg1
  have hhT : ∀ u, linEval h (A.symm (u, 0)) = 0 :=
    (crit_of_support (fun x hx => hh.1 x (extremePoints_subset hx)) hhp).2 m b A Ω f W hg1
  have hqK : q ∈ K := extremePoints_subset hqM
  have hhq : 0 < affEval h q := exposing_pos hh hz hqM hqp
  have hev : ∀ x, Continuous fun y : ℝ × U N => affEval y x := fun x => (evalAt x).continuous
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  -- the moving point
  set P : ℝ → U N := fun t => graphParam p A f (t • v) with hP
  have hPlim : Tendsto P (𝓝[>] 0) (𝓝 p) := tendsto_graphParam_ray hg v
  have hΩev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • v ∈ Ω := by
    have : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_smul_zero (w := fun _ : ℝ => v) tendsto_const_nhds
    exact this.eventually (hg.1.mem_nhds hg.2.1)
  have hPM : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t ∈ K.extremePoints ℝ :=
    hΩev.mono fun t ht => (IsGraphAt.param_mem hg ht).1
  have hPq : ∀ᶠ t in 𝓝[>] (0 : ℝ), q ≠ P t :=
    (hPlim.eventually (isOpen_ne.mem_nhds hqp.symm)).mono fun t ht => Ne.symm ht
  -- functionals critical at the moving point
  set νg := normalDual A g with hνg
  set νh := normalDual A h with hνh
  set νφ := normalDual A φ with hνφ
  set B0 : ℝ → ℝ × U N := fun t => bend p A f (t • v) (νg + t • νφ) with hB0def
  set Bg : ℝ → ℝ × U N := fun t => bend p A f (t • v) νg with hBgdef
  set Bh : ℝ → ℝ × U N := fun t => bend p A f (t • v) νh with hBhdef
  have hB0 : Tendsto (fun t => t⁻¹ • (B0 t - g - t • φ)) (𝓝[>] 0) (𝓝 0) :=
    bend_expand hg hgp hgT hφp hφT
  have hBg : Tendsto Bg (𝓝[>] 0) (𝓝 g) := by
    have := tendsto_bend hg v νg; rwa [bend_zero hg hgp hgT] at this
  have hBh : Tendsto Bh (𝓝[>] 0) (𝓝 h) := by
    have := tendsto_bend hg v νh; rwa [bend_zero hg hhp hhT] at this
  have hcr : ∀ β, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Crit (K.extremePoints ℝ) (P t) (bend p A f (t • v) β) :=
    fun β => hΩev.mono fun t ht => crit_bend hg ht β
  -- correction of `B0` to value one at `c` and zero at `q` (Cramer's rule)
  set a11 : ℝ → ℝ := fun t => affEval (Bg t) c with ha11
  set a21 : ℝ → ℝ := fun t => affEval (Bg t) q with ha21
  set a12 : ℝ → ℝ := fun t => affEval (Bh t) c with ha12
  set a22 : ℝ → ℝ := fun t => affEval (Bh t) q with ha22
  set r1 : ℝ → ℝ := fun t => -affEval (t⁻¹ • (B0 t - g - t • φ)) c with hr1
  set r2 : ℝ → ℝ := fun t => -affEval (t⁻¹ • (B0 t - g - t • φ)) q with hr2
  set dt : ℝ → ℝ := fun t => a11 t * a22 t - a12 t * a21 t with hdt
  set xs : ℝ → ℝ := fun t => (r1 t * a22 t - a12 t * r2 t) / dt t with hxs
  set ys : ℝ → ℝ := fun t => (a11 t * r2 t - a21 t * r1 t) / dt t with hys
  have l11 : Tendsto a11 (𝓝[>] 0) (𝓝 1) := by
    have := ((hev c).tendsto g).comp hBg; rwa [hgc] at this
  have l21 : Tendsto a21 (𝓝[>] 0) (𝓝 0) := by
    have := ((hev q).tendsto g).comp hBg; rwa [hgq] at this
  have l12 : Tendsto a12 (𝓝[>] 0) (𝓝 1) := by
    have := ((hev c).tendsto h).comp hBh; rwa [hh.2.1] at this
  have l22 : Tendsto a22 (𝓝[>] 0) (𝓝 (affEval h q)) := ((hev q).tendsto h).comp hBh
  have h00 : ∀ x : U N, affEval (0 : ℝ × U N) x = 0 := fun x => by simp [affEval]
  have lr1 : Tendsto r1 (𝓝[>] 0) (𝓝 0) := by
    have := (((hev c).tendsto 0).comp hB0).neg; rw [h00, neg_zero] at this; exact this
  have lr2 : Tendsto r2 (𝓝[>] 0) (𝓝 0) := by
    have := (((hev q).tendsto 0).comp hB0).neg; rw [h00, neg_zero] at this; exact this
  have ldt : Tendsto dt (𝓝[>] 0) (𝓝 (affEval h q)) := by
    have := (l11.mul l22).sub (l12.mul l21); simpa using this
  have lxs : Tendsto xs (𝓝[>] 0) (𝓝 0) := by
    have := ((lr1.mul l22).sub (l12.mul lr2)).div ldt (ne_of_gt hhq)
    simp only [mul_zero, zero_mul, sub_zero, zero_div, one_mul] at this; exact this
  have lys : Tendsto ys (𝓝[>] 0) (𝓝 0) := by
    have := ((l11.mul lr2).sub (l21.mul lr1)).div ldt (ne_of_gt hhq)
    simp only [mul_zero, zero_mul, sub_zero, zero_div, one_mul] at this; exact this
  have hdtpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < dt t := ldt.eventually (lt_mem_nhds hhq)
  have ha12pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a12 t := l12.eventually (lt_mem_nhds one_pos)
  set bt : ℝ → ℝ × U N := fun t => B0 t + (t * xs t) • Bg t + (t * ys t) • Bh t with hbt
  have hbtexp : Tendsto (fun t => t⁻¹ • (bt t - g - t • φ)) (𝓝[>] 0) (𝓝 0) := by
    have := (hB0.add (lxs.smul hBg)).add (lys.smul hBh)
    rw [zero_smul, zero_smul, add_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    simp only [hbt, smul_sub, smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
    abel
  have hbtlim : Tendsto bt (𝓝[>] 0) (𝓝 g) := by
    have h1 := tendsto_smul_zero (hbtexp.add (tendsto_const_nhds (x := φ)))
    have := (tendsto_const_nhds (x := g)).add h1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
    abel
  have hbtc : ∀ᶠ t in 𝓝[>] (0 : ℝ), affEval (bt t) c = 1 := by
    filter_upwards [self_mem_nhdsWithin, hdtpos] with t ht hd
    have hr : affEval (B0 t) c = 1 - t * r1 t := by
      simp only [hr1, affEval_smul_left, affEval_sub_left, hgc, hφc]
      have ht' : (0 : ℝ) < t := ht
      field_simp [ne_of_gt ht']; ring
    simp only [hbt, affEval_add_left, affEval_smul_left, hr]
    simp only [hxs, hys]
    field_simp [ne_of_gt hd]
    simp only [hdt]; ring
  have hbtq : ∀ᶠ t in 𝓝[>] (0 : ℝ), affEval (bt t) q = 0 := by
    filter_upwards [self_mem_nhdsWithin, hdtpos] with t ht hd
    have hr : affEval (B0 t) q = -(t * r2 t) := by
      simp only [hr2, affEval_smul_left, affEval_sub_left, hgq, hφq]
      have ht' : (0 : ℝ) < t := ht
      field_simp [ne_of_gt ht']; ring
    simp only [hbt, affEval_add_left, affEval_smul_left, hr]
    simp only [hxs, hys]
    field_simp [ne_of_gt hd]
    simp only [hdt]; ring
  have hbtcrit : ∀ᶠ t in 𝓝[>] (0 : ℝ), Crit (K.extremePoints ℝ) (P t) (bt t) := by
    filter_upwards [hΩev] with t ht
    exact crit_add (crit_add (crit_bend hg ht _) (crit_smul (crit_bend hg ht _) _))
      (crit_smul (crit_bend hg ht _) _)
  -- supports with the single zero `P t`
  set ht : ℝ → ℝ × U N := fun t => (a12 t)⁻¹ • Bh t with hhtdef
  have hhtlim : Tendsto ht (𝓝[>] 0) (𝓝 h) := by
    have := (l12.inv₀ one_ne_zero).smul hBh
    rwa [inv_one, one_smul] at this
  obtain ⟨V, hV, V', hV', hgood⟩ := singleZeroOpen hKc hcv hfull hc hM1 hEcl hh hz
  have hhtcrit : ∀ᶠ t in 𝓝[>] (0 : ℝ), Crit (K.extremePoints ℝ) (P t) (ht t) :=
    (hcr νh).mono fun t h5 => crit_smul h5 _
  have hhtsupp : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsSupport K c (ht t) ∧ zeros K (ht t) = {P t} := by
    filter_upwards [hPM, hPlim.eventually hV, hhtlim.eventually hV', ha12pos, hhtcrit] with
      t h1 h2 h3 h4 h5
    refine hgood (P t) ⟨h1, h2⟩ (ht t) h3 h5 ?_
    simp only [hhtdef, affEval_smul_left]; exact inv_mul_cancel₀ (ne_of_gt h4)
  -- the first nonnegative point of the segment from `bt t` to `ht t`
  set α : ℝ → ℝ := fun t => firstNonneg K (bt t) (ht t) with hαdef
  set ε' : ℝ → ℝ × U N := fun t => (1 - α t) • bt t + α t • ht t with hεdef
  have hcontact : ∀ᶠ t in 𝓝[>] (0 : ℝ), ε' t ∈ supportFamily K c ∧ affEval (ε' t) (P t) = 0 := by
    filter_upwards [hPM, hPq, hbtcrit, hbtc, hbtq, hhtsupp] with t h1 h2 h3 h4 h5 h6
    exact segment_contact hKc hcv hfull hc hM1 hEcl h1 hqM h2 h3 h4 h5 h6.1 h6.2
  have hαmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), α t ∈ segSet K (bt t) (ht t) :=
    hhtsupp.mono fun t h6 => firstNonneg_mem h6.1.1
  -- the weight of `ht t` tends to zero
  have hαlim : Tendsto α (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set a := min (δ / 2) 1 with hadef
    have ha0 : 0 < a := lt_min (by linarith) one_pos
    have ha1 : a ≤ 1 := min_le_right _ _
    set w := (1 - a) • g + a • h with hwdef
    have hwsupp : IsSupport K c w := by
      refine ⟨fun x hx => ?_, ?_, p, extremePoints_subset hpM, ?_⟩
      · rw [hwdef, affEval_seg]
        have := hgnn x hx; have := hh.1 x hx
        have : 0 ≤ 1 - a := by linarith
        positivity
      · rw [hwdef, affEval_seg, hgc, hh.2.1]; ring
      · rw [hwdef, affEval_seg, hgp, hhp]; ring
    have hwz : zeros K w = {p} := by
      ext x; constructor
      · rintro ⟨hxM, hx0'⟩
        have hx0 : affEval ((1 - a) • g + a • h) x = 0 := hx0'
        rw [affEval_seg] at hx0
        have hx1 := hgnn x (extremePoints_subset hxM)
        have hx2 := hh.1 x (extremePoints_subset hxM)
        have h1a : 0 ≤ 1 - a := by linarith
        have hx3 : affEval h x = 0 := by
          by_contra hne
          have : 0 < affEval h x := lt_of_le_of_ne hx2 (Ne.symm hne)
          nlinarith [mul_nonneg h1a hx1, mul_pos ha0 this]
        have : x ∈ zeros K h := ⟨hxM, hx3⟩
        rw [hz] at this; exact this
      · intro hx
        rw [Set.mem_singleton_iff.1 hx]
        exact ⟨hpM, show affEval ((1 - a) • g + a • h) p = 0 by rw [affEval_seg, hgp, hhp]; ring⟩
    obtain ⟨Va, hVa, Va', hVa', hgooda⟩ := singleZeroOpen hKc hcv hfull hc hM1 hEcl hwsupp hwz
    have hseg : Tendsto (fun t => (1 - a) • bt t + a • ht t) (𝓝[>] 0) (𝓝 w) :=
      (hbtlim.const_smul _).add (hhtlim.const_smul _)
    filter_upwards [hPM, hPlim.eventually hVa, hseg.eventually hVa', hbtcrit, hbtc, hhtsupp,
      hαmem, hhtcrit] with t h1 h2 h3 h4 h5 h6 h7 h8
    have hcrit : Crit (K.extremePoints ℝ) (P t) ((1 - a) • bt t + a • ht t) :=
      crit_add (crit_smul h4 _) (crit_smul h8 _)
    have hval : affEval ((1 - a) • bt t + a • ht t) c = 1 := by
      rw [affEval_seg, h5, h6.1.2.1]; ring
    have hs := (hgooda (P t) ⟨h1, h2⟩ _ h3 hcrit hval).1
    have hle : α t ≤ a := firstNonneg_le ⟨⟨ha0.le, ha1⟩, hs.1⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h7.1.1]
    have : a ≤ δ / 2 := min_le_left _ _
    linarith
  have hεlim : Tendsto ε' (𝓝[>] 0) (𝓝 g) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hαlim).smul hbtlim).add (hαlim.smul hhtlim)
    simpa using this
  -- the weight is `o(t)`, because tangent vectors of `E` at `g` vanish at `q`
  obtain ⟨b', γ, AE, ΩE, WE, hgch⟩ := hE g hgE
  have hL : ∀ u, evalAt q (AE.symm (u, 0)) = 0 := tangent_zero_of_min hgch (evalAt q)
    (fun y hy => by simpa [hgq] using hy.1 q hqK)
  have hslope : Tendsto (fun t => t⁻¹ • (bt t - g)) (𝓝[>] 0) (𝓝 φ) := by
    have := hbtexp.add (tendsto_const_nhds (x := φ))
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have : (0 : ℝ) < t := ht'
    rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt this), one_smul, sub_add_cancel]
  have hratio : ∀ δ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), α t ≤ δ * t := by
    intro δ hδ
    set Cφ := ‖φ‖ + 1 with hCφ
    set Ch := ‖h - g‖ + 1 with hCh
    set κ := affEval h q / 2 with hκ
    have hCφp : 0 < Cφ := by positivity
    have hChp : 0 < Ch := by positivity
    have hκp : 0 < κ := by positivity
    set η := min (δ * κ / (2 * Cφ)) (κ / (2 * Ch)) with hηdef
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hlo := eval_littleO hgch (evalAt q) hL hη
    have hb1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (bt t - g)‖ < Cφ :=
      hslope.norm.eventually (gt_mem_nhds (lt_add_one _))
    have hb2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖ht t - bt t‖ < Ch :=
      (hhtlim.sub hbtlim).norm.eventually (gt_mem_nhds (lt_add_one _))
    have hb3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), κ < affEval (ht t) q :=
      (((hev q).tendsto h).comp hhtlim).eventually (lt_mem_nhds (by linarith))
    filter_upwards [hεlim.eventually hlo, hcontact, hb1, hb2, hb3, hαmem, hbtq,
      self_mem_nhdsWithin] with t h1 h2 h3 h4 h5 h6 h7 h8
    have htp : (0 : ℝ) < t := h8
    have hα0 : 0 ≤ α t := h6.1.1
    have hq1 := h1 h2.1
    have hεq : evalAt q (ε' t) - evalAt q g = α t * affEval (ht t) q := by
      simp only [evalAt_apply, hεdef, affEval_seg, h7, hgq]; ring
    rw [hεq] at hq1
    have hbt1 : ‖bt t - g‖ ≤ Cφ * t := by
      have : ‖bt t - g‖ = t * ‖t⁻¹ • (bt t - g)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htp), ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt htp), one_mul]
      rw [this]; nlinarith
    have hεn : ‖ε' t - g‖ ≤ Cφ * t + α t * Ch := by
      have : ε' t - g = (bt t - g) + α t • (ht t - bt t) := by
        simp only [hεdef, smul_sub, sub_smul, one_smul]; abel
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add hbt1 ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0]
      exact mul_le_mul_of_nonneg_left h4.le hα0
    have hk1 : α t * κ ≤ α t * affEval (ht t) q := mul_le_mul_of_nonneg_left h5.le hα0
    have hk2 : α t * affEval (ht t) q ≤ η * (Cφ * t + α t * Ch) := by
      have := le_abs_self (α t * affEval (ht t) q)
      exact this.trans (hq1.trans (mul_le_mul_of_nonneg_left hεn hη.le))
    have hη1 : η * Cφ ≤ δ * κ / 2 := by
      have := min_le_left (δ * κ / (2 * Cφ)) (κ / (2 * Ch))
      calc η * Cφ ≤ δ * κ / (2 * Cφ) * Cφ := mul_le_mul_of_nonneg_right this hCφp.le
        _ = δ * κ / 2 := by field_simp
    have hη2 : η * Ch ≤ κ / 2 := by
      have := min_le_right (δ * κ / (2 * Cφ)) (κ / (2 * Ch))
      calc η * Ch ≤ κ / (2 * Ch) * Ch := mul_le_mul_of_nonneg_right this hChp.le
        _ = κ / 2 := by field_simp
    have e1 : η * (Cφ * t + α t * Ch) = (η * Cφ) * t + (η * Ch) * α t := by ring
    have e2 : (η * Cφ) * t ≤ δ * t * κ / 2 :=
      (mul_le_mul_of_nonneg_right hη1 htp.le).trans (le_of_eq (by ring))
    have e3 : (η * Ch) * α t ≤ α t * κ / 2 :=
      (mul_le_mul_of_nonneg_right hη2 hα0).trans (le_of_eq (by ring))
    have : α t * κ ≤ δ * t * κ := by linarith
    exact le_of_mul_le_mul_right this hκp
  have hαt : Tendsto (fun t => t⁻¹ * α t) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hratio (δ / 2) (by linarith), hαmem, self_mem_nhdsWithin] with t h1 h2 h3
    have htp : (0 : ℝ) < t := h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_pos.2 htp).le h2.1.1)]
    calc t⁻¹ * α t ≤ t⁻¹ * (δ / 2 * t) := mul_le_mul_of_nonneg_left h1 (inv_pos.2 htp).le
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  refine ⟨ε', hcontact, ?_⟩
  have := hbtexp.add (hαt.smul (hhtlim.sub hbtlim))
  rw [zero_smul, add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [hεdef, smul_sub, sub_smul, one_smul, smul_add, mul_smul]
  abel

end ProjectiveFaces.Variation
