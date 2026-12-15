module

public import ProjectiveFaces.SupportData.Exposure

/-!
# Supports parametrized by their linear parts

Let `K ⊆ ℝ^N` be compact and `c ∈ ℝ^N`. For a linear form `ℓ` put `σ(ℓ) = sup_{y ∈ K} ℓ(y - c)`, the
support function of `K - c`, and `g_ℓ(y) = σ(ℓ) - ℓ(y - c)`. Then `g_ℓ ≥ 0` on `K`, `g_ℓ` vanishes
somewhere on `K`, and `g_ℓ(c) = σ(ℓ)`; when `σ(ℓ) > 0`, `g_ℓ / σ(ℓ)` is a normalized support. Every
normalized support `h` is `g_ℓ` for `ℓ = -(linear part of h)` (`gfun_of_support`).

On the open set `Dom K c` of those `ℓ` with `σ(ℓ) > 0` whose normalized support has a single zero
among the extreme points, the zero set of `g_ℓ` on `K` is a single extreme point `zpt K c ℓ`, and
`ℓ ↦ zpt K c ℓ` is continuous there (`continuousOn_zpt`). These are the ingredients of the
invariance-of-domain argument in `ProjectiveFaces.SupportData.Open`.

We also record two facts about functionals critical along a local graph: criticality may be checked
in one `C¹` chart (`crit_of_chart`), and in a fixed chart at `p` a functional critical at a point
`q` of the chart is determined by its value at `q` and its restriction to the normal coordinates
(`crit_unique`).

Reference: the support function and polar body, R. T. Rockafellar, *Convex analysis*, §13.
-/

@[expose] public section

namespace ProjectiveFaces.SupportData

open Set Filter ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.Graph
open scoped _root_.Topology

variable {N : ℕ}

/-! ### The face of zeros -/

/-- The affine map `y ↦ e(y)`. -/
noncomputable def affOf (e : ℝ × U N) : U N →ᵃ[ℝ] ℝ :=
  (linForm e).toAffineMap + AffineMap.const ℝ (U N) e.1

@[simp] theorem affOf_apply (e : ℝ × U N) (y : U N) : affOf e y = affEval e y := by
  simp [affOf, affEval_eq, add_comm]

/-- The zeros on `K` of a function nonnegative on `K` form an extreme subset of `K`. -/
theorem isExtreme_zeroSet {K : Set (U N)} {e : ℝ × U N} (h0 : ∀ x ∈ K, 0 ≤ affEval e x) :
    IsExtreme ℝ K {y ∈ K | affEval e y = 0} := by
  refine ⟨fun y hy => hy.1, fun x₁ hx₁ x₂ hx₂ y hy hyseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hyseg
  have h1 := h0 x₁ hx₁
  have h2 := h0 x₂ hx₂
  have hlin : affEval e (a • x₁ + b • x₂) = a * affEval e x₁ + b * affEval e x₂ := by
    obtain rfl : a = 1 - b := by linarith
    have : (1 - b) • x₁ + b • x₂ = x₁ + b • (x₂ - x₁) := by module
    rw [this, affEval_add_vec, linEval_smul, ← affEval_sub]; ring
  rw [hy.2] at hlin
  exact ⟨hx₁, by nlinarith⟩

/-- If a function nonnegative on the compact convex set `K` has exactly one zero `x₀` among the
extreme points of `K`, then `x₀` is its only zero on `K`: the zero set is a compact face, the convex
hull of its extreme points (Minkowski), and these are extreme points of `K`. -/
theorem zero_eq_of_zeros {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K) {e : ℝ × U N}
    (h0 : ∀ x ∈ K, 0 ≤ affEval e x) {x₀ : U N} (hz : zeros K e = {x₀}) {y : U N} (hy : y ∈ K)
    (hey : affEval e y = 0) : y = x₀ := by
  set F := {y ∈ K | affEval e y = 0}
  have hF := isExtreme_zeroSet h0
  have hFc : IsCompact F :=
    hKc.inter_right (isClosed_eq (by unfold affEval; fun_prop) continuous_const)
  have hFv : Convex ℝ F := by
    have : F = K ∩ affOf e ⁻¹' {0} := by ext; simp [F]
    rw [this]; exact hcv.inter ((convex_singleton (0 : ℝ)).affine_preimage (affOf e))
  have hext : F.extremePoints ℝ ⊆ {x₀} := by
    intro z hz'
    rw [← hz]
    exact ⟨hF.extremePoints_subset_extremePoints hz', (extremePoints_subset hz').2⟩
  have hyF : y ∈ convexHull ℝ (F.extremePoints ℝ) := by
    rw [ProjectiveFaces.Hull.exactExt hFc hFv]; exact ⟨hy, hey⟩
  have := convexHull_mono hext hyF
  rwa [convexHull_singleton, mem_singleton_iff] at this

/-! ### The support function and the functionals `g_ℓ` -/

/-- `ℓ(y - c) = ∑ ℓᵢ (yᵢ - cᵢ)`. -/
def lv (c ℓ y : U N) : ℝ := ∑ i, ℓ i * (y i - c i)

theorem continuous_lv (c : U N) : Continuous fun z : U N × U N => lv c z.1 z.2 := by
  unfold lv; fun_prop

theorem continuous_lv_right (c ℓ : U N) : Continuous (lv c ℓ) := by
  unfold lv; fun_prop

/-- The support function `σ(ℓ) = sup_{y ∈ K} ℓ(y - c)` of `K - c`. -/
noncomputable def sig (K : Set (U N)) (c ℓ : U N) : ℝ := sSup (lv c ℓ '' K)

theorem continuous_sig {K : Set (U N)} (hKc : IsCompact K) (c : U N) : Continuous (sig K c) :=
  hKc.continuous_sSup (f := lv c) (continuous_lv c)

theorem lv_le_sig {K : Set (U N)} (hKc : IsCompact K) (c ℓ : U N) {y : U N} (hy : y ∈ K) :
    lv c ℓ y ≤ sig K c ℓ :=
  le_csSup (hKc.image (continuous_lv_right c ℓ)).bddAbove ⟨y, hy, rfl⟩

theorem exists_lv_eq_sig {K : Set (U N)} (hKc : IsCompact K) (hne : K.Nonempty) (c ℓ : U N) :
    ∃ y ∈ K, lv c ℓ y = sig K c ℓ :=
  (hKc.image (continuous_lv_right c ℓ)).sSup_mem (hne.image _)

/-- The functional `g_ℓ(y) = σ(ℓ) - ℓ(y - c)`. -/
noncomputable def gfun (K : Set (U N)) (c ℓ : U N) : ℝ × U N :=
  (sig K c ℓ + ∑ i, ℓ i * c i, -ℓ)

theorem affEval_gfun (K : Set (U N)) (c ℓ y : U N) :
    affEval (gfun K c ℓ) y = sig K c ℓ - lv c ℓ y := by
  simp only [affEval, gfun, lv, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub,
    Finset.sum_sub_distrib]
  ring

theorem gfun_nonneg {K : Set (U N)} (hKc : IsCompact K) (c ℓ : U N) {y : U N} (hy : y ∈ K) :
    0 ≤ affEval (gfun K c ℓ) y := by
  rw [affEval_gfun]; linarith [lv_le_sig hKc c ℓ hy]

theorem gfun_at_c (K : Set (U N)) (c ℓ : U N) : affEval (gfun K c ℓ) c = sig K c ℓ := by
  rw [affEval_gfun]; simp [lv]

theorem continuous_gfun {K : Set (U N)} (hKc : IsCompact K) (c : U N) :
    Continuous (gfun K c) :=
  ((continuous_sig hKc c).add (by fun_prop)).prodMk continuous_neg

theorem continuous_affEval_gfun {K : Set (U N)} (hKc : IsCompact K) (c : U N) :
    Continuous fun z : U N × U N => affEval (gfun K c z.1) z.2 := by
  simp only [affEval_gfun]
  exact ((continuous_sig hKc c).comp continuous_fst).sub (continuous_lv c)

/-- Every normalized support is `g_ℓ` for `ℓ` the negative of its linear part, with `σ(ℓ) = 1`. -/
theorem gfun_of_support {K : Set (U N)} {c : U N} {h : ℝ × U N} (hh : IsSupport K c h) :
    sig K c (-h.2) = 1 ∧ gfun K c (-h.2) = h := by
  have hlv : ∀ y, lv c (-h.2) y = 1 - affEval h y := by
    intro y
    have h1 := affEval_sub h y c
    rw [hh.2.1] at h1
    simp only [lv, linEval, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.sub_apply] at h1 ⊢
    linarith
  obtain ⟨hnn, -, x, hxK, hx⟩ := hh
  have hsig : sig K c (-h.2) = 1 := by
    refine IsGreatest.csSup_eq ⟨⟨x, hxK, by rw [hlv, hx]; ring⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hlv]; linarith [hnn y hy]
  refine ⟨hsig, affEval_ext fun y => ?_⟩
  rw [affEval_gfun, hsig, hlv]; ring

/-- The normalized support `g_ℓ / σ(ℓ)`. -/
noncomputable def nsup (K : Set (U N)) (c ℓ : U N) : ℝ × U N := (sig K c ℓ)⁻¹ • gfun K c ℓ

theorem isSupport_nsup {K : Set (U N)} (hKc : IsCompact K) (hne : K.Nonempty) {c ℓ : U N}
    (hσ : 0 < sig K c ℓ) : IsSupport K c (nsup K c ℓ) := by
  obtain ⟨y, hy, hyσ⟩ := exists_lv_eq_sig hKc hne c ℓ
  refine ⟨fun x hx => ?_, ?_, y, hy, ?_⟩
  · rw [nsup, affEval_smul_left]
    exact mul_nonneg (inv_nonneg.2 hσ.le) (gfun_nonneg hKc c ℓ hx)
  · rw [nsup, affEval_smul_left, gfun_at_c, inv_mul_cancel₀ hσ.ne']
  · rw [nsup, affEval_smul_left, affEval_gfun, hyσ, sub_self, mul_zero]

theorem zeros_nsup {K : Set (U N)} {c ℓ : U N} (hσ : 0 < sig K c ℓ) :
    zeros K (nsup K c ℓ) = zeros K (gfun K c ℓ) :=
  zeros_smul (inv_ne_zero hσ.ne')

/-! ### The single-zero domain and the zero map -/

/-- The linear forms `ℓ` with `σ(ℓ) > 0` whose normalized support has at most one extreme zero. -/
def Dom (K : Set (U N)) (c : U N) : Set (U N) :=
  {ℓ | 0 < sig K c ℓ ∧ nsup K c ℓ ∉ supportFamily K c}

theorem isOpen_Dom {K : Set (U N)} (hKc : IsCompact K) {c : U N}
    (hE : IsClosed (supportFamily K c)) : IsOpen (Dom K c) := by
  have hpos : IsOpen {ℓ : U N | 0 < sig K c ℓ} := isOpen_lt continuous_const (continuous_sig hKc c)
  have hcont : ContinuousOn (nsup K c) {ℓ : U N | 0 < sig K c ℓ} := by
    unfold nsup
    exact ((continuous_sig hKc c).continuousOn.inv₀ fun ℓ hℓ => ne_of_gt hℓ).smul
      (continuous_gfun hKc c).continuousOn
  exact hcont.isOpen_inter_preimage hpos hE.isOpen_compl

/-- A zero of `g_ℓ` on `K` (chosen). -/
noncomputable def zpt (K : Set (U N)) (c ℓ : U N) : U N :=
  Classical.epsilon fun y => y ∈ K ∧ affEval (gfun K c ℓ) y = 0

theorem zpt_spec {K : Set (U N)} (hKc : IsCompact K) (hne : K.Nonempty) (c ℓ : U N) :
    zpt K c ℓ ∈ K ∧ affEval (gfun K c ℓ) (zpt K c ℓ) = 0 := by
  obtain ⟨y, hy, hyσ⟩ := exists_lv_eq_sig hKc hne c ℓ
  exact Classical.epsilon_spec (p := fun y => y ∈ K ∧ affEval (gfun K c ℓ) y = 0)
    ⟨y, hy, by rw [affEval_gfun, hyσ, sub_self]⟩

/-- On `Dom K c` the only zero of `g_ℓ` on `K` is the extreme point `zpt K c ℓ`. -/
theorem zpt_unique {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K) (hne : K.Nonempty)
    {c ℓ : U N} (hℓ : ℓ ∈ Dom K c) :
    zpt K c ℓ ∈ K.extremePoints ℝ ∧ zeros K (gfun K c ℓ) = {zpt K c ℓ} ∧
      ∀ y ∈ K, affEval (gfun K c ℓ) y = 0 → y = zpt K c ℓ := by
  obtain ⟨hσ, hnE⟩ := hℓ
  have hsup := isSupport_nsup hKc hne hσ
  obtain ⟨x₀, hx₀⟩ := zeros_nonempty hKc hsup
  have hsing : zeros K (nsup K c ℓ) = {x₀} := by
    rw [fullFamily] at hnE
    have hnt : ¬ (zeros K (nsup K c ℓ)).Nontrivial := fun hnt => hnE ⟨hsup, hnt⟩
    rw [Set.not_nontrivial_iff] at hnt
    exact hnt.eq_singleton_of_mem hx₀
  rw [zeros_nsup hσ] at hsing
  have huniq : ∀ y ∈ K, affEval (gfun K c ℓ) y = 0 → y = x₀ := fun y hy hey =>
    zero_eq_of_zeros hKc hcv (fun x hx => gfun_nonneg hKc c ℓ hx) hsing hy hey
  have hz := zpt_spec hKc hne c ℓ
  have hzx : zpt K c ℓ = x₀ := huniq _ hz.1 hz.2
  have hx₀' : x₀ ∈ zeros K (gfun K c ℓ) := by rw [hsing]; rfl
  refine ⟨hzx ▸ hx₀'.1, hzx ▸ hsing, fun y hy hey => hzx ▸ huniq y hy hey⟩

/-- The zero map is continuous on the single-zero domain. -/
theorem continuousOn_zpt {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hne : K.Nonempty) (c : U N) : ContinuousOn (zpt K c) (Dom K c) := by
  intro ℓ hℓ
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, (nhds_basis_opens (zpt K c ℓ)).tendsto_right_iff]
  rintro V ⟨hzV, hV⟩
  obtain ⟨-, -, huniq⟩ := zpt_unique hKc hcv hne hℓ
  have hcomp : IsCompact (K \ V) := hKc.diff hV
  have hev : ∀ᶠ ℓ' in 𝓝 ℓ, ∀ y ∈ K \ V, 0 < affEval (gfun K c ℓ') y := by
    refine hcomp.eventually_forall_of_forall_eventually fun y hy => ?_
    have hpos : 0 < affEval (gfun K c ℓ) y := by
      rcases (gfun_nonneg hKc c ℓ hy.1).lt_or_eq with h | h
      · exact h
      · exact absurd (huniq y hy.1 h.symm ▸ hzV) hy.2
    exact (continuous_affEval_gfun hKc c).continuousAt.eventually (lt_mem_nhds hpos)
  filter_upwards [hev] with ℓ' hℓ'
  by_contra hnV
  have hz := zpt_spec hKc hne c ℓ'
  have := hℓ' _ ⟨hz.1, hnV⟩
  rw [hz.2] at this
  exact lt_irrefl _ this

/-! ### Critical functionals in a chart -/

/-- Criticality can be checked in a single `C¹` local graph: the tangent space is chart
independent. -/
theorem crit_of_chart {M : Set (U N)} {q : U N} {m b : ℕ} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 1 M q A Ω f W)
    {e : ℝ × U N} (h0 : affEval e q = 0) (hlin : ∀ u, linEval e (A.symm (u, 0)) = 0) :
    Crit M q e := by
  refine ⟨h0, fun m' b' A' Ω' f' W' hg' u => ?_⟩
  have hT := tangent le_rfl hg' hg
  have hmem : A'.symm (u, 0) ∈ graphTangent A' := (mem_graphTangent A' _).2 ⟨u, rfl⟩
  rw [hT, mem_graphTangent] at hmem
  obtain ⟨s, hs⟩ := hmem
  rw [← hs]; exact hlin s

/-- The normal coordinates of the linear part of `e` in the chart `A`, as a vector. -/
noncomputable def betaV {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (e : ℝ × U N) : U b :=
  fun k => linEval e (A.symm (0, Pi.single k 1))

theorem continuous_betaV {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) : Continuous (betaV A) := by
  unfold betaV linEval; fun_prop

theorem dual_ext_single {b : ℕ} {φ ψ : Module.Dual ℝ (U b)}
    (h : ∀ k, φ (Pi.single k 1) = ψ (Pi.single k 1)) : φ = ψ := by
  ext k; exact h k

/-- The linear part of `e` on the tangent space at `q = param a` of the recentred chart. -/
theorem recentre_symm_apply {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (L : U m →L[ℝ] U b)
    (u : U m) (k : U b) :
    (A.trans (shearEquiv L)).symm (u, k) = A.symm (u, k + L u) := by
  simp [ContinuousLinearEquiv.symm_trans_apply, shearEquiv_symm_apply]

/-- **Critical functionals are determined by their normal part.** In a `C¹` chart at `p`, two
functionals critical along `M` at the same point `q` of the chart window with the same normal
coordinates coincide. -/
theorem crit_unique {M : Set (U N)} {p q : U N} {m b : ℕ} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 1 M p A Ω f W)
    (hqM : q ∈ M) (hqW : q ∈ W) {e e' : ℝ × U N} (he : Crit M q e) (he' : Crit M q e')
    (hβ : betaV A e = betaV A e') : e = e' := by
  obtain ⟨ha, hqa⟩ := IsGraphAt.coord_mem hg hqM hqW
  set a := graphCoord p A q
  have hr := recentre le_rfl hg ha
  rw [hqa] at hr
  set L := fderiv ℝ f a
  have hν : normalDual A e = normalDual A e' := by
    refine dual_ext_single fun k => ?_
    simpa [betaV] using congrFun hβ k
  have hlin : ∀ x, linEval e x = linEval e' x := by
    intro x
    set s := (A x).1
    set k := (A x).2
    have hx : x = A.symm (s, k) := by simp [s, k]
    have hsplit : A.symm (s, k) = A.symm (s, 0 + L s) + A.symm (0, k - L s) := by
      rw [← map_add]; congr 1; ext <;> simp
    have h1 := he.2 m b _ _ _ W hr s
    have h1' := he'.2 m b _ _ _ W hr s
    rw [recentre_symm_apply] at h1 h1'
    have h2 : linEval e (A.symm (0, k - L s)) = linEval e' (A.symm (0, k - L s)) := by
      have := congrArg (fun φ : Module.Dual ℝ (U b) => φ (k - L s)) hν
      simpa using this
    rw [hx, hsplit, linEval_add, linEval_add, h1, h1', h2]
  have h2 : e.2 = e'.2 := by
    funext i
    have := hlin (Pi.single i 1)
    simpa [linEval, Pi.single_apply] using this
  have h1 : e.1 = e'.1 := by
    have a1 := he.1
    have a2 := he'.1
    rw [affEval_eq] at a1 a2
    rw [hlin q] at a1
    linarith
  exact Prod.ext h1 h2

end ProjectiveFaces.SupportData
