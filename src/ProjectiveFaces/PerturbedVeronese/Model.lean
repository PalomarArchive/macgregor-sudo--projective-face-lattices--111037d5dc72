module

public import ProjectiveFaces.PerturbedVeronese.Support
public import ProjectiveFaces.PerturbedVeronese.Third
public import ProjectiveFaces.ModelFaces.Join
public import ProjectiveFaces.Spectral.Main
public import ProjectiveFaces.Minors.Main

/-!
# Example 8.4: `K_ε` is not the real model

In `St₃(ℝ)` any two distinct extreme points `P, Q` have a third trace-one idempotent `R` orthogonal
to both (`ModelFaces.join`), and `⟨R, ·⟩` is nonnegative on the positive cone and positive at `R`.
Pulling it back along an affine isomorphism, or along a projective equivalence of `M_ε` with
`Idem₃(ℝ)` (after fixing the sign by the trace, which never vanishes on the lifted surface and so
has constant sign on the connected `M_ε`), gives a nonzero affine function nonnegative on `M_ε`
vanishing at `Y(a)` and `Ŷ(b)`, which `no_common_support` forbids. The same lemma makes
hypothesis (a) of Theorem 6.1 fail near `Y(a)` for every centre.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace ProjectiveFaces.PerturbedVeronese

open ProjectiveFacesTargets ProjectiveFaces.PointwiseExamples ProjectiveFaces.Herm
    ProjectiveFaces.Spectral
  ProjectiveFaces.Minors

/-- The affine function `x ↦ L(1, x)` in the coordinates of `affEval`. -/
def pairOf (L : ℝ × U 5 →ₗ[ℝ] ℝ) : ℝ × U 5 := (L (1, 0), fun i => L (0, Pi.single i 1))

theorem affEval_pairOf (L : ℝ × U 5 →ₗ[ℝ] ℝ) (x : U 5) : affEval (pairOf L) x = L (lift x) := by
  have h1 : L (lift x) = L (1, 0) + (L ∘ₗ LinearMap.inr ℝ ℝ (U 5)) x := by
    rw [LinearMap.comp_apply, ← map_add]; simp [lift]
  rw [h1, dual_expand (L ∘ₗ LinearMap.inr ℝ ℝ (U 5)) x]
  simp [affEval, pairOf, mul_comm]

theorem eq_zero_of_pairOf {L : ℝ × U 5 →ₗ[ℝ] ℝ} (h : pairOf L = 0) : L = 0 := by
  have h0 : L (1, 0) = 0 := congrArg Prod.fst h
  have hi : ∀ i, L (0, Pi.single i 1) = 0 := fun i => congrFun (congrArg Prod.snd h) i
  refine LinearMap.ext fun z => ?_
  obtain ⟨a, x⟩ := z
  have hx : (L ∘ₗ LinearMap.inr ℝ ℝ (U 5)) x = 0 := by
    rw [dual_expand]; simp [hi]
  have : (a, x) = a • ((1 : ℝ), (0 : U 5)) + LinearMap.inr ℝ ℝ (U 5) x := by simp
  rw [this, map_add, map_smul, h0]
  simpa using hx

/-- The affine function `x ↦ φ x` in the coordinates of `affEval`. -/
theorem exists_pair_of_affine (φ : U 5 →ᵃ[ℝ] ℝ) : ∃ e : ℝ × U 5, ∀ x, affEval e x = φ x := by
  refine ⟨(φ 0, fun i => φ.linear (Pi.single i 1)), fun x => ?_⟩
  have h := φ.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at h
  rw [h, dual_expand φ.linear x]
  simp [affEval, mul_comm, add_comm]

theorem ptA_mem (ε : ℝ) : ymap ε ptA ∈ surf ε := ⟨ptA, mem_unitSphere.2 rr_ptA, rfl⟩

theorem allowed31 : Allowed 3 1 := Or.inl ⟨by norm_num, Or.inl rfl⟩

theorem idem_ne_zero {R : Mat 3} (hR : R ∈ Idem 3 1) : R ≠ 0 := by
  rintro rfl
  have := hR.2.2
  simp [htr] at this

/-- An affine bijection between two sets maps extreme points to extreme points. -/
theorem extreme_of_affIso {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {K : Set E} {L : Set F} {f : E →ᵃ[ℝ] F} {g : F →ᵃ[ℝ] E} (hf : Set.MapsTo f K L)
    (hg : Set.MapsTo g L K) (hgf : ∀ x ∈ K, g (f x) = x) (hfg : ∀ y ∈ L, f (g y) = y) {x : E}
    (hx : x ∈ Set.extremePoints ℝ K) : f x ∈ Set.extremePoints ℝ L := by
  rw [mem_extremePoints] at hx ⊢
  refine ⟨hf hx.1, fun y1 hy1 y2 hy2 hseg => ?_⟩
  have hs : g (f x) ∈ openSegment ℝ (g y1) (g y2) := by
    rw [← image_openSegment]; exact ⟨_, hseg, rfl⟩
  rw [hgf x hx.1] at hs
  obtain ⟨h1, h2⟩ := hx.2 _ (hg hy1) _ (hg hy2) hs
  refine ⟨?_, ?_⟩
  · rw [← hfg y1 hy1, h1]
  · rw [← hfg y2 hy2, h2]

/-- **`K_ε` is not affinely isomorphic to `St₃(ℝ)`.** -/
theorem not_affIso {ε : ℝ} (hε0 : ε ≠ 0) (hε : |ε| < 1 / 2) : ¬ AffIsoOn (body ε) (St 3 1) := by
  rintro ⟨f, g, hf, hg, hgf, hfg⟩
  have pkg := allowedPackage allowed31
  obtain ⟨-, -, hext, -⟩ := body_facts hε
  have hsub : surf ε ⊆ body ε := hext ▸ fun _ h => h.1
  have hx1 : ymap ε ptA ∈ Set.extremePoints ℝ (body ε) := hext ▸ ptA_mem ε
  have hx2 : yhat ε (ptB 1) ∈ Set.extremePoints ℝ (body ε) := hext ▸ yhat_mem ε _
  have hP := extreme_of_affIso hf hg hgf hfg hx1
  have hQ := extreme_of_affIso hf hg hgf hfg hx2
  rw [pkg.extremePoints_st] at hP hQ
  have hPQ : f (ymap ε ptA) ≠ f (yhat ε (ptB 1)) := by
    intro h
    have := congrArg g h
    rw [hgf _ hx1.1, hgf _ hx2.1] at this
    exact yhat_ptB_ne ε one_ne_zero this.symm
  obtain ⟨R, hR, hRP, hRQ, -⟩ := ProjectiveFaces.ModelFaces.join allowed31 hP hQ hPQ
  obtain ⟨e, he⟩ := exists_pair_of_affine ((hinnerBil 3 R).toAffineMap.comp f)
  have hpos : ∀ x ∈ surf ε, 0 ≤ affEval e x := by
    intro x hx
    rw [he]
    simp only [AffineMap.coe_comp, Function.comp_apply, LinearMap.coe_toAffineMap, hinnerBil_apply]
    rw [hinner_comm]
    exact pkg.pair_nonneg _ (hf (hsub hx)).1 R hR
  have h1 : affEval e (ymap ε ptA) = 0 := by rw [he]; simpa using hRP
  have h2 : affEval e (yhat ε (ptB 1)) = 0 := by rw [he]; simpa using hRQ
  have he0 := no_common_support hε0 one_ne_zero e hpos h1 h2
  have hRst := pkg.idem_subset_st hR
  have := he (g R)
  rw [he0] at this
  simp only [AffineMap.coe_comp, Function.comp_apply, LinearMap.coe_toAffineMap, hinnerBil_apply,
    hfg R hRst] at this
  have hpos' := hinner_self_pos (idem_ne_zero hR)
  simp [affEval] at this
  linarith

/-- On a connected set, a continuous nowhere-zero real function has constant sign. -/
theorem const_sign {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {g : X → ℝ} (hg : ContinuousOn g S) (h0 : ∀ x ∈ S, g x ≠ 0) :
    (∀ x ∈ S, 0 < g x) ∨ ∀ x ∈ S, g x < 0 := by
  by_contra hc
  simp only [not_or, not_forall, not_lt] at hc
  obtain ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩ := hc
  obtain ⟨x, hx, hgx⟩ := hS.intermediate_value hx1 hx2 hg ⟨h1, h2⟩
  exact h0 x hx hgx

/-- **`M_ε` is not projectively equivalent to `Idem₃(ℝ)`.** -/
theorem not_projEquiv {ε : ℝ} (hε0 : ε ≠ 0) :
    ¬ ProjEquiv (surf ε) (Idem 3 1) := by
  rintro ⟨Φ, hinj, hspan, hto, -⟩
  have pkg := allowedPackage allowed31
  -- the sign of the trace
  let L1 : ℝ × U 5 →ₗ[ℝ] ℝ := htrL 3 ∘ₗ Φ
  have hcont : Continuous fun x => L1 (lift x) := by
    have hc : Continuous fun z : ℝ × U 5 => L1 z := LinearMap.continuous_of_finiteDimensional L1
    exact hc.comp (continuous_const.prodMk continuous_id)
  have hne : ∀ x ∈ surf ε, L1 (lift x) ≠ 0 := by
    intro x hx
    obtain ⟨P, hP, t, ht, hΦ⟩ := hto x hx
    simp only [L1, LinearMap.comp_apply, hΦ, htrL_apply, htr_smul, hP.2.2, mul_one]
    exact ht
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ x ∈ surf ε, 0 < σ * L1 (lift x) := by
    rcases const_sign (isConnected_surf ε).isPreconnected hcont.continuousOn hne with h | h
    · exact ⟨1, one_ne_zero, fun x hx => by simpa using h x hx⟩
    · exact ⟨-1, by norm_num, fun x hx => by simpa using h x hx⟩
  -- two distinct idempotents
  obtain ⟨P, hP, t1, ht1, hΦ1⟩ := hto _ (ptA_mem ε)
  obtain ⟨Q, hQ, t2, ht2, hΦ2⟩ := hto _ (yhat_mem ε (ptB 1))
  have hPQ : P ≠ Q := by
    rintro rfl
    have hm1 : lift (ymap ε ptA) ∈ liftSpan (surf ε) :=
      Submodule.subset_span ⟨_, ptA_mem ε, rfl⟩
    have hm2 : (t1 / t2) • lift (yhat ε (ptB 1)) ∈ liftSpan (surf ε) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, yhat_mem ε _, rfl⟩)
    have heq := hinj hm1 hm2 (by rw [map_smul, hΦ1, hΦ2, smul_smul, div_mul_cancel₀ _ ht2])
    have hfst := congrArg Prod.fst heq
    simp only [lift, Prod.smul_fst, smul_eq_mul, mul_one] at hfst
    have hsnd := congrArg Prod.snd heq
    simp only [lift, ← hfst, one_smul] at hsnd
    exact yhat_ptB_ne ε one_ne_zero hsnd.symm
  obtain ⟨R, hR, hRP, hRQ, -⟩ := ProjectiveFaces.ModelFaces.join allowed31 hP hQ hPQ
  let L2 : ℝ × U 5 →ₗ[ℝ] ℝ := σ • (hinnerBil 3 R ∘ₗ Φ)
  have hL2 : ∀ z, L2 z = σ * hinner R (Φ z) := fun z => rfl
  have hpos : ∀ x ∈ surf ε, 0 ≤ affEval (pairOf L2) x := by
    intro x hx
    obtain ⟨P', hP', t, ht, hΦ⟩ := hto x hx
    have hs := hσ x hx
    simp only [L1, LinearMap.comp_apply, hΦ, htrL_apply, htr_smul, hP'.2.2, mul_one] at hs
    rw [affEval_pairOf, hL2, hΦ, hinner_smul_right, ← mul_assoc]
    refine mul_nonneg hs.le ?_
    rw [hinner_comm]
    exact pkg.pair_nonneg _ (pkg.idem_mem hP') R hR
  have h1 : affEval (pairOf L2) (ymap ε ptA) = 0 := by
    rw [affEval_pairOf, hL2, hΦ1, hinner_smul_right, hRP]; ring
  have h2 : affEval (pairOf L2) (yhat ε (ptB 1)) = 0 := by
    rw [affEval_pairOf, hL2, hΦ2, hinner_smul_right, hRQ]; ring
  have hL20 := eq_zero_of_pairOf (no_common_support hε0 one_ne_zero _ hpos h1 h2)
  have hRmem : R ∈ (liftSpan (surf ε)).map Φ := by
    rw [hspan]; exact Submodule.subset_span hR
  obtain ⟨z, -, rfl⟩ := hRmem
  have := congrArg (fun L => L z) hL20
  simp only [hL2, LinearMap.zero_apply, mul_eq_zero, hσ0, false_or] at this
  exact (hinner_self_pos (idem_ne_zero hR)).ne' this

/-- **Hypothesis (a) of Theorem 6.1 fails** for `K_ε` and every centre `c`: no open set around the
diagonal of `M_ε` consists of pairs with a common supporting function from the family `E`. -/
theorem not_nearbySupports {ε : ℝ} (hε0 : ε ≠ 0) (hε : |ε| < 1 / 2) (c : U 5) :
    ¬ ∃ O : Set (U 5 × U 5), IsOpen O ∧
      (∀ p ∈ Set.extremePoints ℝ (body ε), (p, p) ∈ O) ∧
      ∀ p ∈ Set.extremePoints ℝ (body ε), ∀ q ∈ Set.extremePoints ℝ (body ε), (p, q) ∈ O →
        p ≠ q → ∃ e ∈ supportFamily (body ε) c, affEval e p = 0 ∧ affEval e q = 0 := by
  rintro ⟨O, hO, hdiag, hsupp⟩
  obtain ⟨-, -, hext, -⟩ := body_facts hε
  have hsub : surf ε ⊆ body ε := hext ▸ fun _ h => h.1
  have hA : ymap ε ptA ∈ Set.extremePoints ℝ (body ε) := hext ▸ ptA_mem ε
  have hT : Tendsto (fun t => (yhat ε (ptB t), ymap ε ptA)) (𝓝 0)
      (𝓝 (ymap ε ptA, ymap ε ptA)) := (tendsto_ptB ε).prodMk_nhds tendsto_const_nhds
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (yhat ε (ptB t), ymap ε ptA) ∈ O ∧ t ≠ 0 :=
    ((hT.eventually_mem (hO.mem_nhds (hdiag _ hA))).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨t, hto, ht⟩ := hev.exists
  have hB : yhat ε (ptB t) ∈ Set.extremePoints ℝ (body ε) := hext ▸ yhat_mem ε _
  obtain ⟨e, ⟨hpos, hc, -⟩, h1, h2⟩ := hsupp _ hB _ hA hto (yhat_ptB_ne ε ht)
  have := no_common_support hε0 ht e (fun x hx => hpos x (hsub hx)) h2 h1
  rw [this] at hc
  simp [affEval] at hc

end ProjectiveFaces.PerturbedVeronese
