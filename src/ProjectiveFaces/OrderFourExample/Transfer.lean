module

public import ProjectiveFaces.Atlas.GraphParam
public import ProjectiveFaces.SupportBase.Change

/-!
# Smooth maps with a smooth left inverse carry embedded submanifolds; change of normalization

If `R` is `C^j` (`j ≥ 1`) on an open set containing `M`, takes `M` into an open set on which a
`C^j` map `S` is defined, and `S ∘ R` is the identity on `M`, then `R(M)` is an embedded `C^j`
submanifold whenever `M` is, of the same dimension: a local graph parametrization of `M`
composed with `R` has the smooth left inverse "tangent coordinate after `S`".

Applied to the normalization change `e ↦ e/e(c')` of the paper's Example 8.8: it is smooth where
`e(c') > 0`, with smooth inverse `f ↦ f/f(c)` where `f(c) > 0`; these are mutually inverse between
the open parts of the hyperplanes `e(c) = 1` and `f(c') = 1` where the other value is positive, the
two support families lie in these open parts, and the map carries one family onto the other.
So it is a diffeomorphism between those open parts, and each family is an embedded submanifold
exactly when the other is.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets ProjectiveFaces.SupportBase Set

set_option linter.unusedSectionVars false

/-- **Images of embedded submanifolds under a smooth map with a smooth left inverse.** -/
theorem embedded_image {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {j : WithTop ℕ∞} (hj : 1 ≤ j) {M : Set X} {m : ℕ} {R : X → Y} {S : Y → X} {D : Set X}
    {D' : Set Y} (hD' : IsOpen D') (hR : ContDiffOn ℝ j R D) (hS : ContDiffOn ℝ j S D')
    (hMD : M ⊆ D) (hRM : MapsTo R M D') (hSR : ∀ y ∈ M, S (R y) = y) (h : Embedded j M m) :
    Embedded j (R '' M) m := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨b, f, A, Ω, W, hΩ, h0, hf, hf0, -, hW, hpW, hMW⟩ := h p hp
  let φ : U m → X := fun s => p + A.symm (s, f s)
  have hφ : ContDiffOn ℝ j φ Ω :=
    contDiffOn_const.add (A.symm.contDiff.comp_contDiffOn (contDiffOn_id.prodMk hf))
  have hφM : ∀ s ∈ Ω, φ s ∈ M ∩ W := fun s hs => by
    rw [hMW]; exact ⟨s, hs, rfl⟩
  let ψ : X → U m := fun x => (A (x - p)).1
  have hψ : ContDiff ℝ j ψ :=
    contDiff_fst.comp (A.contDiff.comp (contDiff_id.sub contDiff_const))
  have hψφ : ∀ s ∈ Ω, ψ (φ s) = s := fun s _ => by simp [ψ, φ]
  have hO : IsOpen (D' ∩ S ⁻¹' W) := hS.continuousOn.isOpen_inter_preimage hD' hW
  have hfin : Module.finrank ℝ (U m) = m := by simp
  have key := Atlas.graphOfParam (X := Y) (E := U m) hj hfin (M := R '' M) (O := D' ∩ S ⁻¹' W)
    (V := Ω) (φ := R ∘ φ) (ψ := ψ ∘ S) hΩ hO
    (hR.comp hφ fun s hs => hMD (hφM s hs).1)
    (hψ.contDiffOn.comp (hS.mono inter_subset_left) fun _ _ => mem_univ _)
    (fun s hs => ⟨hRM (hφM s hs).1, by
      show S (R (φ s)) ∈ W; rw [hSR _ (hφM s hs).1]; exact (hφM s hs).2⟩)
    (fun s hs => by
      show ψ (S (R (φ s))) = s; rw [hSR _ (hφM s hs).1]; exact hψφ s hs)
    (by
      ext x; constructor
      · rintro ⟨⟨y, hy, rfl⟩, -, hSy⟩
        have hyW : y ∈ W := by rw [mem_preimage, hSR y hy] at hSy; exact hSy
        have : y ∈ φ '' Ω := by rw [← hMW]; exact ⟨hy, hyW⟩
        obtain ⟨s, hs, rfl⟩ := this
        exact ⟨s, hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨⟨φ s, (hφM s hs).1, rfl⟩, hRM (hφM s hs).1, by
          show S (R (φ s)) ∈ W; rw [hSR _ (hφM s hs).1]; exact (hφM s hs).2⟩) h0
  have hφ0 : (R ∘ φ) 0 = R p := by
    simp only [Function.comp_apply, φ, hf0]
    rw [show ((0 : U m), (0 : U b)) = 0 from rfl, map_zero, add_zero]
  rw [hφ0] at key
  exact key

variable {N : ℕ}

theorem contDiffOn_renormAt (c' : U N) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (renormAt c') {e : ℝ × U N | 0 < affEval e c'} := by
  have hev : ContDiff ℝ n fun e : ℝ × U N => affEval e c' := (evalAt c').contDiff
  have hinv : ContDiffOn ℝ n (fun e : ℝ × U N => (affEval e c')⁻¹)
      {e : ℝ × U N | 0 < affEval e c'} :=
    hev.contDiffOn.inv fun e he => ne_of_gt he
  exact hinv.smul contDiffOn_id

theorem isOpen_pos (c : U N) : IsOpen {e : ℝ × U N | 0 < affEval e c} :=
  isOpen_lt continuous_const (evalAt c).continuous

/-- **Example 8.8, change of normalizing point.** For two interior points `c, c'` of `K`, the map
`e ↦ e/e(c')` is smooth on the open set `e(c') > 0`, and `f ↦ f/f(c)` is smooth on `f(c) > 0`. They
are mutually inverse between `{e(c) = 1, e(c') > 0}` and `{f(c') = 1, f(c) > 0}`; the family
normalized at `c` lies in the first set, the first map carries it onto the family normalized at
`c'`, and each family is an embedded `C^j` submanifold (`j ≥ 1`) of dimension `m` exactly when the
other is. -/
theorem renorm_diffeo {K : Set (U N)} {c c' : U N} (hc : c ∈ interior K)
    (hc' : c' ∈ interior K) :
    (∀ n : WithTop ℕ∞, ContDiffOn ℝ n (renormAt c') {e : ℝ × U N | 0 < affEval e c'}) ∧
    (∀ n : WithTop ℕ∞, ContDiffOn ℝ n (renormAt c) {e : ℝ × U N | 0 < affEval e c}) ∧
    (∀ e : ℝ × U N, affEval e c = 1 → 0 < affEval e c' →
      affEval (renormAt c' e) c' = 1 ∧ 0 < affEval (renormAt c' e) c ∧
        renormAt c (renormAt c' e) = e) ∧
    (∀ f : ℝ × U N, affEval f c' = 1 → 0 < affEval f c →
      affEval (renormAt c f) c = 1 ∧ 0 < affEval (renormAt c f) c' ∧
        renormAt c' (renormAt c f) = f) ∧
    supportFamily K c ⊆ {e | affEval e c = 1 ∧ 0 < affEval e c'} ∧
    supportFamily K c' ⊆ {f | affEval f c' = 1 ∧ 0 < affEval f c} ∧
    renormAt c' '' supportFamily K c = supportFamily K c' ∧
    ∀ j : WithTop ℕ∞, 1 ≤ j → ∀ m : ℕ,
      (Embedded j (supportFamily K c) m ↔ Embedded j (supportFamily K c') m) := by
  have inv1 : ∀ {a b : U N} (e : ℝ × U N), affEval e a = 1 → 0 < affEval e b →
      affEval (renormAt b e) b = 1 ∧ 0 < affEval (renormAt b e) a ∧
        renormAt a (renormAt b e) = e := fun {a b} e h1 hpos => by
    refine ⟨?_, ?_, renormAt_renormAt h1 hpos.ne'⟩
    · rw [affEval_renormAt, inv_mul_cancel₀ hpos.ne']
    · rw [affEval_renormAt, h1, mul_one]; exact inv_pos.2 hpos
  have sub : ∀ {a b : U N}, a ∈ interior K → b ∈ interior K →
      supportFamily K a ⊆ {e | affEval e a = 1 ∧ 0 < affEval e b} := fun {a b} ha hb e he =>
    ⟨(isSupport_of_mem he).2.1, (isSupport_renorm (interior_subset ha) hb (isSupport_of_mem he)).1⟩
  have img : ∀ {a b : U N}, a ∈ interior K → b ∈ interior K →
      renormAt b '' supportFamily K a = supportFamily K b := fun {a b} ha hb => by
    obtain ⟨Φ, hΦ, -⟩ := E_change_c ha hb
    ext f; constructor
    · rintro ⟨e, he, rfl⟩; rw [← hΦ ⟨e, he⟩]; exact (Φ ⟨e, he⟩).2
    · intro hf
      refine ⟨Φ.symm ⟨f, hf⟩, (Φ.symm ⟨f, hf⟩).2, ?_⟩
      rw [← hΦ, Φ.apply_symm_apply]
  have emb : ∀ {a b : U N}, a ∈ interior K → b ∈ interior K → ∀ j : WithTop ℕ∞, 1 ≤ j →
      ∀ m : ℕ, Embedded j (supportFamily K a) m → Embedded j (supportFamily K b) m :=
    fun {a b} ha hb j hj m h => by
      rw [← img ha hb]
      exact embedded_image hj (isOpen_pos a) (contDiffOn_renormAt b j) (contDiffOn_renormAt a j)
        (fun e he => (sub ha hb he).2)
        (fun e he => (inv1 e (sub ha hb he).1 (sub ha hb he).2).2.1)
        (fun e he => (inv1 e (sub ha hb he).1 (sub ha hb he).2).2.2) h
  exact ⟨contDiffOn_renormAt c', contDiffOn_renormAt c, fun e => inv1 e, fun f => inv1 f,
    sub hc hc', sub hc' hc, img hc hc', fun j hj m => ⟨emb hc hc' j hj m, emb hc' hc j hj m⟩⟩

end ProjectiveFaces.OrderFourExample
