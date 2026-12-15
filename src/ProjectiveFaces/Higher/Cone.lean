module

public import ProjectiveFaces.Glue.Rays
public import ProjectiveFaces.Normalize
public import ProjectiveFaces.Hull

/-!
# From the glued block arrays to a cone equivalence and an affine isomorphism

The last step of the proof of Theorem 5.2. Suppose that for the whole frame (`m = n`) the gauge `y`
satisfies the induction statement `Glued`. Then `v ↦ bmat y (crd v)` is a linear equivalence of the
lifted span `E_K` onto `Herm_n(D)` carrying the cone over `K` exactly onto the positive cone
(`coneEquiv_of_glued`): extreme points go to nonnegative multiples of idempotents, and `K` is the
convex hull of its extreme points (Krein–Milman in finite dimension); conversely the positive cone
consists of the nonnegative combinations of trace-one idempotents (Lemma 2.7(i)). The trace
adjustment of Proposition 4.8 (`ProjectiveFaces.Normalize.normalizeSection`) then gives the affine
isomorphism of `K` with `St_n(D)` (`affIsoOn_of_glued`).

`affIsoOn_of_coneN` extends `ProjectiveFaces.Plane.affIsoOn_of_cone` from order three to
arbitrary allowed orders by the same proof.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Higher

open Set Module
open ProjectiveFacesTargets (U Flat Face Coef Mat coef Herm PosCone Idem htr Allowed St AffIsoOn)
open ProjectiveFaces.Homogeneous ProjectiveFaces.Incidence ProjectiveFaces.Frame
  ProjectiveFaces.Compression ProjectiveFaces.Minors ProjectiveFaces.Herm ProjectiveFaces.Glue
  ProjectiveFaces.Scalar
open ProjectiveFaces.Projection (spanLift)

set_option linter.unusedSectionVars false

section Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}

/-- **From a cone equivalence to an affine isomorphism**, in every order `n` (the proof of
`ProjectiveFaces.Plane.affIsoOn_of_cone` with `3` replaced by `n`). If a linear equivalence `Φ` of
the lifted span `E_K` onto `Herm_n(D)` maps the cone over a convex `K` exactly onto the positive
cone and the height to the trace, then `K` is affinely isomorphic to `St_n(D)`. -/
theorem affIsoOn_of_coneN {n d : ℕ} (hcv : Convex ℝ K) (Φ : spanLift K ≃ₗ[ℝ] hermSub n d)
    (hC : ∀ v : spanLift K, (v : ℝ × V) ∈ liftCone K ↔ (Φ v : Mat n) ∈ PosCone n d)
    (htrΦ : ∀ v : spanLift K, htr (Φ v : Mat n) = (v : ℝ × V).1) : AffIsoOn K (St n d) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (spanLift K)
  obtain ⟨q', hq'⟩ := Submodule.exists_isCompl (hermSub n d)
  let pr := Submodule.projectionOnto (spanLift K) q hq
  let pr' := Submodule.projectionOnto (hermSub n d) q' hq'
  let L : ℝ × V →ₗ[ℝ] Mat n := (hermSub n d).subtype ∘ₗ Φ.toLinearMap ∘ₗ pr
  let M : Mat n →ₗ[ℝ] V :=
    LinearMap.snd ℝ ℝ V ∘ₗ (spanLift K).subtype ∘ₗ Φ.symm.toLinearMap ∘ₗ pr'
  have hL : ∀ v : spanLift K, L v = Φ v := fun v => by
    show ((Φ (pr v) : hermSub n d) : Mat n) = _
    rw [Submodule.projectionOnto_apply_left]
  have hM : ∀ A : hermSub n d, M A = (Φ.symm A : ℝ × V).2 := fun A => by
    show ((Φ.symm (pr' A) : spanLift K) : ℝ × V).2 = _
    rw [Submodule.projectionOnto_apply_left]
  have hmem : ∀ x ∈ K, liftPt x ∈ spanLift K := fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
  let f : V →ᵃ[ℝ] Mat n :=
    { toFun := fun x => L (liftPt x)
      linear := L ∘ₗ LinearMap.inr ℝ ℝ V
      map_vadd' := fun p v => by
        show L (liftPt (v + p)) = L (LinearMap.inr ℝ ℝ V v) + L (liftPt p)
        rw [← map_add]
        congr 1
        ext <;> simp [liftPt] }
  have hf : ∀ x (hx : x ∈ K), f x = Φ ⟨liftPt x, hmem x hx⟩ := fun x hx =>
    hL ⟨liftPt x, hmem x hx⟩
  have hback : ∀ A ∈ St n d, ∃ x ∈ K, ∃ hA : A ∈ hermSub n d,
      (Φ.symm ⟨A, hA⟩ : ℝ × V) = liftPt x := by
    intro A ⟨hpos, htr1⟩
    have hA : A ∈ hermSub n d := hpos.1
    set w := Φ.symm ⟨A, hA⟩
    have hw : (Φ w : Mat n) = A := by simp [w]
    have hwc : (w : ℝ × V) ∈ liftCone K := (hC w).2 (hw ▸ hpos)
    have hw1 : (w : ℝ × V).1 = 1 := by rw [← htrΦ w, hw, htr1]
    rcases (mem_liftCone hcv).1 hwc with h0 | ⟨t, ht, x, hx, hxe⟩
    · rw [h0] at hw1; simp at hw1
    · have ht1 : t = 1 := by rw [hxe] at hw1; simpa [liftPt] using hw1
      exact ⟨x, hx, hA, by rw [hxe, ht1, one_smul]⟩
  refine ⟨f, M.toAffineMap, fun x hx => ?_, fun A hA => ?_, fun x hx => ?_, fun A hA => ?_⟩
  · rw [hf x hx]
    exact ⟨(hC _).1 (liftPt_mem_liftCone hx), by rw [htrΦ]; rfl⟩
  · obtain ⟨x, hx, hA', hxe⟩ := hback A hA
    show M A ∈ K
    rw [show M A = M ((⟨A, hA'⟩ : hermSub n d) : Mat n) from rfl, hM, hxe]
    exact hx
  · show M (f x) = x
    rw [hf x hx, hM, LinearEquiv.symm_apply_apply]
    rfl
  · obtain ⟨x, hx, hA', hxe⟩ := hback A hA
    show f (M A) = A
    have hMA : M A = x := by
      rw [show M A = M ((⟨A, hA'⟩ : hermSub n d) : Mat n) from rfl, hM, hxe]
      rfl
    rw [hMA, hf x hx]
    have : (⟨liftPt x, hmem x hx⟩ : spanLift K) = Φ.symm ⟨A, hA'⟩ := Subtype.ext hxe.symm
    rw [this, LinearEquiv.apply_symm_apply]

end Affine


section Glued

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}
  {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {e : Fin n → U N} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}

theorem dims_of_allowed {n d : ℕ} (h : Allowed n d) : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
  rcases h with ⟨-, h⟩ | ⟨-, rfl⟩ <;> omega

theorem cone_smul_mem {S : Set (U N)} {z : ℝ × U N} (hz : z ∈ liftCone S) {c : ℝ} (hc : 0 ≤ c) :
    c • z ∈ liftCone S :=
  (liftCone S).smul_mem hc hz

/-- An extreme point of `K` is the extreme point of a point flat. -/
theorem exists_pt_of_extreme (hKc : IsCompact K) (hP : ProjectiveFacesTargets.IsProjectiveSpace ℒ) {x : U N}
    (hx : x ∈ K.extremePoints ℝ) : ∃ b : P, (hf (pt ℒ b)).1 = {x} := by
  have := isModularLattice hP
  obtain ⟨A, hA, hAx⟩ := exists_isAtom_of_extreme hf hKc hx
  obtain ⟨b, rfl⟩ := isAtom_iff.1 hA
  exact ⟨b, hAx⟩

/-- **The cone equivalence** at the end of the proof of Theorem 5.2: if the gauge `y` glues the
whole frame, `v ↦ bmat y (crd v)` is a linear equivalence of `E_K` onto `Herm_n(D)` carrying the
cone over `K` exactly onto the positive cone. -/
theorem coneEquiv_of_glued (C : Ctx hf r p e a) {d : ℕ} (h : Allowed n d)
    {y : Gauge hf p a (le_refl n)} (hG : Glued C (le_refl n) d y) :
    ∃ Φ : spanLift K ≃ₗ[ℝ] hermSub n d,
      ∀ v : spanLift K, (v : ℝ × U N) ∈ liftCone K ↔ (Φ v : Mat n) ∈ PosCone n d := by
  obtain ⟨hinj, hR, hS⟩ := hG
  have hd := dims_of_allowed h
  have hd1 : 1 ≤ d := by omega
  have hn3 : 3 ≤ n := by have := C.hn; have := C.hr; omega
  have hy : ∀ s t : Fin n, s < t → ∀ x, y s t x ∈ coef d := fun s t hst x => by
    rw [← (hinj s t hst).2]; exact ⟨x, rfl⟩
  let Φ0 : spanLift K →ₗ[ℝ] hermSub n d :=
    LinearMap.codRestrict (hermSub n d) ((bmatL (le_refl n) y).comp C.crd)
      (fun v => bmat_mem_herm hd1 (le_refl n) y hy _)
  have hΦ0 : ∀ v, (Φ0 v : Mat n) = bmat (le_refl n) y (C.crd v) := fun v => rfl
  have hΦinj : Function.Injective Φ0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : bmat (le_refl n) y (C.crd v) = 0 := by
      rw [← hΦ0, hv]; rfl
    have hc : C.crd v = 0 := by
      refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
      · have := congrFun (congrFun hv' i) i
        rw [bmat_diag] at this
        have h1 := congrArg (fun z : Coef => z.1.re) this
        simpa [cone] using h1
      · have := congrFun (congrFun hv' q.1.1) q.1.2
        rw [bmat_lt (le_refl n) y _ q.2] at this
        exact (hinj _ _ q.2).1 (this.trans (map_zero _).symm)
    exact C.crd_injective (hc.trans (map_zero _).symm)
  obtain ⟨-, -, -, -, dF, -, -, hX, hfin, -⟩ :=
    frameDecomp C.hP C.hKc C.hcv C.hd C.hr C.hn C.hF C.ha
  have i0 : (0 : ℕ) < n := by omega
  have i1 : (1 : ℕ) < n := by omega
  have hdF : dF = d := by
    have h01 : (⟨0, i0⟩ : Fin n) < ⟨1, i1⟩ := by simp [Fin.lt_def]
    have hr1 := LinearMap.finrank_range_of_inj (hinj _ _ h01).1
    have hrange : LinearMap.range (y ⟨0, i0⟩ ⟨1, i1⟩) = coefSub d := by
      ext z; rw [LinearMap.mem_range]; exact (Set.ext_iff.1 (hinj _ _ h01).2 z)
    rw [hrange, (subalgebra hd).1] at hr1
    rw [hr1]
    exact (hX _ _ (by simp [Fin.ext_iff])).symm
  have hdim : finrank ℝ (spanLift K) = finrank ℝ (hermSub n d) := by
    have h2 := hermDim (n := n) hd
    have hc2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have : d * (n * (n - 1)) = 2 * (d * n.choose 2) := by rw [← hc2]; ring
    rw [hfin, hdF]
    omega
  let Φ := LinearMap.linearEquivOfInjective Φ0 hΦinj hdim
  have hΦ : ∀ v, (Φ v : Mat n) = bmat (le_refl n) y (C.crd v) := fun v => rfl
  have htop : (hf (cflatP ℒ p (Gs n n))).1 = K := by
    have : Gs n n = Finset.univ := by ext i; simp [mem_Gs, i.2]
    rw [this, cflatP_univ C.hP C.hd C.hn C.hF]
    exact coe_top_face hf C.hcv
  refine ⟨Φ, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · -- the cone over `K` goes into the positive cone
    rw [hΦ]
    have hext : ∀ x (hx : x ∈ K.extremePoints ℝ),
        bmat (le_refl n) y (C.crd ⟨liftPt x, liftPt_mem hx.1⟩) ∈ PosCone n d := by
      intro x hx
      obtain ⟨b, hb⟩ := exists_pt_of_extreme C.hKc C.hP hx
      obtain ⟨t, A, hA, hAe⟩ := hR b x hb (by
        have : Gs n n = Finset.univ := by ext i; simp [mem_Gs, i.2]
        rw [this, cflatP_univ C.hP C.hd C.hn C.hF]; exact le_top)
      have ht : 0 ≤ t := by
        have h1 := htr_bmat (le_refl n) y (C.crd ⟨liftPt x, liftPt_mem hx.1⟩)
        rw [hAe, htr_smul, hA.2.2, mul_one] at h1
        rw [h1]
        exact Finset.sum_nonneg fun i _ => by
          rw [Ctx.crd_fst]; exact a_nonneg C.ha _ hx.1
      rw [hAe]
      exact posCone_smul h (idem_mem_posCone h hA) ht
    rcases (mem_liftCone C.hcv).1 hv with h0 | ⟨t, ht, x, hx, hxe⟩
    · have : v = 0 := Subtype.ext h0
      rw [this, map_zero, show bmat (le_refl n) y 0 = bmatL (le_refl n) y 0 from rfl, map_zero]
      exact posCone_zero h
    · have hx' := ProjectiveFaces.Hull.exactExt C.hKc C.hcv ▸ hx
      obtain ⟨ι, _, w, z, hw0, hw1, hz, hxz⟩ := mem_convexHull_iff_exists_fintype.1 hx'
      have hvz : v = ∑ i, (t * w i) • (⟨liftPt (z i), liftPt_mem (hz i).1⟩ : spanLift K) := by
        apply Subtype.ext
        rw [hxe]
        simp only [Submodule.coe_sum, Submodule.coe_smul, liftPt]
        ext
        · rw [Prod.fst_sum]; simp [← Finset.mul_sum, hw1]
        · rw [Prod.snd_sum]; simp [← hxz, Finset.smul_sum, mul_smul]
      rw [hvz, map_sum]
      simp only [map_smul]
      rw [show bmat (le_refl n) y (∑ i, (t * w i) • C.crd ⟨liftPt (z i), liftPt_mem (hz i).1⟩) =
        bmatL (le_refl n) y (∑ i, (t * w i) • C.crd ⟨liftPt (z i), liftPt_mem (hz i).1⟩) from rfl,
        map_sum]
      refine posCone_sum h _ _ fun i _ => ?_
      rw [map_smul]
      exact posCone_smul h (hext _ (hz i)) (mul_nonneg ht.le (hw0 i))
  · -- the positive cone comes from the cone over `K`
    have hpc := (ProjectiveFaces.Spectral.coneByIdempotents h).2.1
    rw [hpc] at hv
    obtain ⟨m, c, Q, hc, hQ, hvQ⟩ := hv
    choose z hz hzc hzQ using fun k => hS (Q k) (hQ k)
    set w : spanLift K := ∑ k, c k • (⟨z k, hz k⟩ : spanLift K)
    have hw : Φ w = Φ v := by
      apply Subtype.ext
      rw [hvQ, hΦ]
      simp only [w, map_sum, map_smul]
      rw [show bmat (le_refl n) y (∑ k, c k • C.crd ⟨z k, hz k⟩) =
        bmatL (le_refl n) y (∑ k, c k • C.crd ⟨z k, hz k⟩) from rfl, map_sum]
      simp only [map_smul]
      exact Finset.sum_congr rfl fun k _ => by rw [← hzQ k]; rfl
    rw [← Φ.injective hw]
    simp only [w, Submodule.coe_sum, Submodule.coe_smul]
    exact Submodule.sum_mem _ fun k _ => cone_smul_mem (htop ▸ hzc k) (hc k)

end Glued

end ProjectiveFaces.Higher
