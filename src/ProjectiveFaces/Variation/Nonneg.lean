module

public import ProjectiveFaces.Variation.Criterion

/-!
# Nonnegativity from the Hessian (proof of Lemma 6.6, "Consequently ...")

At an exposed point `p`, under the hypotheses of Theorem 6.1, a functional critical at `p` with
positive definite Hessian is nonnegative on `K` (`nonneg_of_posDef`): along the segment from the
exposing support, the last functional nonnegative on `K` would otherwise be a positive multiple of
a support with a positive definite Hessian, which is impossible both when its only zero is `p`
(`singleZeroOpen`) and when it lies in `E` (`boundary_not_posDef`). Adding small multiples of the
exposing support gives the semidefinite case (`nonneg_of_psd`).
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter Asymptotics ProjectiveFacesTargets ProjectiveFaces.SupportBase
  ProjectiveFaces.SupportData ProjectiveFaces.Graph ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

theorem normalDual_zero {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (k : U b) :
    normalDual A 0 k = 0 := by
  simp [normalDual_apply, linEval]

theorem embedded_one_of_two {M : Set (U N)} {m : ℕ} (hM : Embedded 2 M m) : Embedded 1 M m :=
  fun x hx => by
    obtain ⟨b, f, hf⟩ := hM x hx
    exact ⟨b, f, GraphAt.mono hf (by norm_num)⟩

/-- **Positive definite Hessians give nonnegative functionals** at an exposed point. -/
theorem nonneg_of_posDef {N m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) {b : ℕ} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)}
    {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W)
    {β : ℝ × U N} (hβ : Crit (K.extremePoints ℝ) p β)
    (hpd : (pencilMat f (normalDual A β)).PosDef) : ∀ x ∈ K, 0 ≤ affEval β x := by
  classical
  set M := K.extremePoints ℝ with hMdef
  obtain ⟨hpM, h, hh, hz, hhess⟩ := id hp
  have hhp : affEval h p = 0 := by
    have : p ∈ zeros K h := by rw [hz]; rfl
    exact this.2
  have hhcrit : Crit M p h :=
    crit_of_support (fun y hy => hh.1 y (extremePoints_subset hy)) hhp
  have hpdh := hhess m b A Ω f W hg
  set B : ℝ → ℝ × U N := fun l => (1 - l) • h + l • β with hBdef
  have hBcont : Continuous B := by
    simp only [hBdef]; fun_prop
  have hBcrit : ∀ l, Crit M p (B l) := fun l => crit_add (crit_smul hhcrit _) (crit_smul hβ _)
  have hBquad : ∀ l x, normalDual A (B l) (secondDeriv f x x) =
      (1 - l) * normalDual A h (secondDeriv f x x) + l * normalDual A β (secondDeriv f x x) := by
    intro l x; simp only [hBdef, normalDual_add, normalDual_smul]
  have hBpd : ∀ l ∈ Icc (0 : ℝ) 1, (pencilMat f (normalDual A (B l))).PosDef := by
    intro l hl
    refine (posDef_iff_quad hg _).2 fun x hx => ?_
    have h1 := (posDef_iff_quad hg _).1 hpdh x hx
    have h2 := (posDef_iff_quad hg _).1 hpd x hx
    rw [hBquad]
    nlinarith [hl.1, hl.2, mul_nonneg hl.1 h2.le, mul_nonneg (sub_nonneg.2 hl.2) h1.le]
  set S : Set ℝ := Icc 0 1 ∩ ⋂ x ∈ K, {l | 0 ≤ affEval (B l) x} with hSdef
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_biInter fun x _ =>
    isClosed_le continuous_const ((evalAt x).continuous.comp hBcont))
  have hmemS : ∀ l, l ∈ S ↔ l ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ K, 0 ≤ affEval (B l) x := by
    intro l; simp [hSdef]
  have h0S : (0 : ℝ) ∈ S := (hmemS 0).2 ⟨⟨le_rfl, zero_le_one⟩, fun x hx => by
    simpa [hBdef] using hh.1 x hx⟩
  have hbdd : BddAbove S := ⟨1, fun l hl => ((hmemS l).1 hl).1.2⟩
  set L := sSup S with hLdef
  have hLS : L ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hbdd
  obtain ⟨⟨hL0, hL1⟩, hLnn⟩ := (hmemS L).1 hLS
  suffices hL : L = 1 by
    intro x hx
    have := hLnn x hx
    rw [hL] at this
    simpa [hBdef] using this
  by_contra hL
  have hLlt : L < 1 := lt_of_le_of_ne hL1 hL
  set g0 := B L with hg0
  have hg0p : affEval g0 p = 0 := (hBcrit L).1
  have hg0ne : g0 ≠ 0 := by
    intro h0
    set x0 : U m := Pi.single ⟨0, hm⟩ 1
    have hx0 : x0 ≠ 0 := fun h' => by have := congrFun h' ⟨0, hm⟩; simp [x0] at this
    have := (posDef_iff_quad hg _).1 (hBpd L ⟨hL0, hL1⟩) x0 hx0
    rw [← hg0, h0, normalDual_zero] at this
    exact lt_irrefl _ this
  obtain ⟨hg0c, hsupp, hzeq⟩ := renormalize hfull hg0ne hLnn ⟨p, extremePoints_subset hpM, hg0p⟩ hc
  set gn := renormAt c g0 with hgn
  have hgnp : affEval gn p = 0 := (hzeq p).2 hg0p
  have hgnpd : (pencilMat f (normalDual A gn)).PosDef := by
    refine (posDef_iff_quad hg _).2 fun x hx => ?_
    have := (posDef_iff_quad hg _).1 (hBpd L ⟨hL0, hL1⟩) x hx
    simp only [hgn, renormAt, normalDual_smul]
    exact mul_pos (inv_pos.2 hg0c) this
  by_cases hzn : zeros K gn = {p}
  · -- nearby functionals on the segment are still supports
    obtain ⟨V, hV, V', hV', hgood⟩ :=
      singleZeroOpen hKc hcv hfull hc (embedded_one_of_two hM) hEc.isClosed hsupp hzn
    have hcB : ContinuousAt (fun l => affEval (B l) c) L :=
      ((evalAt c).continuous.comp hBcont).continuousAt
    have hR : Tendsto (fun l => renormAt c (B l)) (𝓝 L) (𝓝 gn) := by
      have h1 : Tendsto (fun l => (affEval (B l) c)⁻¹) (𝓝 L) (𝓝 (affEval g0 c)⁻¹) :=
        (hcB.inv₀ (ne_of_gt hg0c)).tendsto
      exact h1.smul (hBcont.tendsto L)
    have hev := (hR.eventually hV').and
      (hcB.eventually (lt_mem_nhds hg0c))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set l' := min 1 (L + δ / 2) with hl'
    have hl'L : L < l' := lt_min hLlt (by linarith)
    have hl'd : dist l' L < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hl'L)]
      have : l' ≤ L + δ / 2 := min_le_right _ _
      linarith
    obtain ⟨hV'l, hcl⟩ := hball hl'd
    have hl'S : l' ∈ S := by
      refine (hmemS l').2 ⟨⟨by linarith, min_le_left _ _⟩, fun x hx => ?_⟩
      have hcr : Crit M p (renormAt c (B l')) := crit_smul (hBcrit l') _
      have h1 : affEval (renormAt c (B l')) c = 1 := by
        rw [affEval_renormAt]; exact inv_mul_cancel₀ (ne_of_gt hcl)
      have hs := (hgood p ⟨hpM, mem_of_mem_nhds hV⟩ _ hV'l hcr h1).1.1 x hx
      rw [affEval_renormAt] at hs
      exact (mul_nonneg_iff_of_pos_left (inv_pos.2 hcl)).1 hs
    have := le_csSup hbdd hl'S
    linarith
  · -- otherwise the normalized functional lies in `E`
    have hpz : p ∈ zeros K gn := ⟨hpM, hgnp⟩
    obtain ⟨q, hqz, hqp⟩ : ∃ q ∈ zeros K gn, q ≠ p := by
      by_contra hcon
      push_neg at hcon
      exact hzn (Set.eq_singleton_iff_unique_mem.2 ⟨hpz, hcon⟩)
    have hgnE : gn ∈ supportFamily K c :=
      ⟨hsupp.1, hsupp.2.1, p, hpM, q, hqz.1, fun h' => hqp h'.symm, hgnp, hqz.2⟩
    exact boundary_not_posDef hne hKc hcv hfull hc hM hm ha hEc hE hp hg hgnE hgnp hgnpd

/-- **Positive semidefinite Hessians give nonnegative functionals** at an exposed point (the
forward half of the criterion). -/
theorem nonneg_of_psd {N m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) {b : ℕ} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)}
    {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W)
    {β : ℝ × U N} (hβ : Crit (K.extremePoints ℝ) p β)
    (hpsd : (pencilMat f (normalDual A β)).PosSemidef) : ∀ x ∈ K, 0 ≤ affEval β x := by
  obtain ⟨hpM, h, hh, hz, hhess⟩ := id hp
  have hhp : affEval h p = 0 := by
    have : p ∈ zeros K h := by rw [hz]; rfl
    exact this.2
  have hhcrit : Crit (K.extremePoints ℝ) p h :=
    crit_of_support (fun y hy => hh.1 y (extremePoints_subset hy)) hhp
  have hpdh := hhess m b A Ω f W hg
  have hε : ∀ ε : ℝ, 0 < ε → ∀ x ∈ K, 0 ≤ affEval (β + ε • h) x := by
    intro ε hε
    refine nonneg_of_posDef hne hKc hcv hfull hc hM hm ha hEc hE hp hg
      (crit_add hβ (crit_smul hhcrit ε)) ((posDef_iff_quad hg _).2 fun x hx => ?_)
    have h1 := (posDef_iff_quad hg _).1 hpdh x hx
    have h2 := (psd_iff_quad hg _).1 hpsd x
    rw [normalDual_add, normalDual_smul]
    nlinarith
  intro x hx
  by_contra hneg
  push_neg at hneg
  have hhx : 0 ≤ affEval h x := hh.1 x hx
  have hpos : 0 < -affEval β x / (affEval h x + 1) := div_pos (by linarith) (by linarith)
  have := hε _ hpos x hx
  rw [affEval_add_left, affEval_smul_left] at this
  have hd : 0 < affEval h x + 1 := by linarith
  have : -affEval β x / (affEval h x + 1) * affEval h x < -affEval β x := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]; nlinarith
  linarith

end ProjectiveFaces.Variation
