module

public import ProjectiveFaces.TwoCentre.Convert
public import ProjectiveFaces.TwoCentre.Open
public import ProjectiveFaces.Atlas.Sign
public import ProjectiveFaces.Normalize.Main
public import ProjectiveFaces.Hull.Exact

/-!
# The two-centre lemma

The paper's Lemma 6.5. Let `K ⊆ ℝ^N` be a compact convex body with full affine hull whose extreme
points form a compact connected embedded manifold `M`, covered by patches in the sense of
`IsPatch`. Then one linear isomorphism `Φ : ℝ × ℝ^N ≃ Herm₃(D)` maps the cone over `K` onto the
positive cone `𝒫₃(D)` and the rays over `M` bijectively onto the rays over the trace-one
idempotents `J₃(D)`; in particular `M` is projectively equivalent to `J₃(D)` and `K` is affinely
isomorphic to `S₃(D)`, and `N = 3d + 2`, `dim M = 2d`.

Route: `patchEquiv` on each patch, `propagateRayCharts` from one patch to all of `M`, the sign
of Lemma 2.7(iii) (`Atlas.raySign`), and the trace adjustment of Proposition 4.8
(`Normalize.normalizeSection`) for the affine isomorphism. Krein–Milman in finite dimension
(`Hull.exactExt`) identifies the cone over `K` with the cone over `M`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.TwoCentre

open ProjectiveFacesTargets ProjectiveFaces.Minors ProjectiveFaces.Herm ProjectiveFaces.Scalar
  ProjectiveFaces.Atlas ProjectiveFaces.Spectral ProjectiveFaces.Graph Set
open scoped _root_.Topology Matrix.Norms.Elementwise

variable {N d : ℕ}

/-- The lift `x ↦ (1, x)` as an affine map. -/
def liftAff (N : ℕ) : U N →ᵃ[ℝ] ℝ × U N :=
  (LinearMap.inr ℝ ℝ (U N)).toAffineMap + AffineMap.const ℝ (U N) ((1 : ℝ), (0 : U N))

theorem liftAff_apply (x : U N) : liftAff N x = lift x := by
  simp [liftAff, lift]

theorem coe_liftAff : (liftAff N : U N → ℝ × U N) = lift := funext liftAff_apply

/-- A point of the cone over a convex set at height one is the lift of a point of the set. -/
theorem cone_slice {K : Set (U N)} (hcv : Convex ℝ K) {v : ℝ × U N}
    (hv : v ∈ coneOf (lift '' K)) (h1 : v.1 = 1) : v = lift v.2 ∧ v.2 ∈ K := by
  obtain ⟨n, c, p, hc, hp, rfl⟩ := hv
  choose x hx hpx using hp
  have hfst : ∀ k, (p k).1 = 1 := fun k => by rw [← hpx k]; rfl
  have hsnd : ∀ k, (p k).2 = x k := fun k => by rw [← hpx k]; rfl
  have hsum : ∑ k, c k = 1 := by
    rw [← h1, Prod.fst_sum]; simp [hfst]
  refine ⟨Prod.ext (by rw [h1]; rfl) rfl, ?_⟩
  rw [Prod.snd_sum]
  simp only [Prod.smul_snd, hsnd]
  exact hcv.sum_mem (fun k _ => hc k) hsum (fun k _ => hx k)

/-- The height is positive on the cone over a set at height one, away from zero. -/
theorem cone_height_pos {K : Set (U N)} {v : ℝ × U N} (hv : v ∈ coneOf (lift '' K))
    (hne : v ≠ 0) : 0 < v.1 := by
  obtain ⟨n, c, p, hc, hp, rfl⟩ := hv
  have hfst : ∀ k, (p k).1 = 1 := fun k => by obtain ⟨x, -, hx⟩ := hp k; rw [← hx]; rfl
  have h1 : (∑ k, c k • p k).1 = ∑ k, c k := by rw [Prod.fst_sum]; simp [hfst]
  rw [h1]
  rcases (Finset.sum_nonneg fun k _ => hc k).lt_or_eq with h | h
  · exact h
  · exfalso; apply hne
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hc k).1 h.symm
    exact Finset.sum_eq_zero fun k hk => by rw [this k hk, zero_smul]

/-- The tangent dimension of a centre chart is `2d`. -/
theorem centreChart_dim (hd : Allowed 3 d) {m : ℕ} (σ : U m →ₗ[ℝ] (Fin 2 → Coef)) (hσ : Function.Injective σ)
    (hσr : Set.range σ = Col 2 d) : m = 2 * d := by
  have hcol : ∀ s i, σ s i ∈ coefSub d := fun s i => by
    have : σ s ∈ Col 2 d := hσr ▸ Set.mem_range_self s
    exact this i
  let τ : U m →ₗ[ℝ] (Fin 2 → coefSub d) :=
    { toFun := fun s i => ⟨σ s i, hcol s i⟩
      map_add' := fun s t => by funext i; apply Subtype.ext; simp
      map_smul' := fun c s => by funext i; apply Subtype.ext; simp }
  have hτ : Function.Bijective τ := by
    constructor
    · intro s t h
      apply hσ; funext i
      exact congrArg Subtype.val (congrFun h i)
    · intro y
      have : (fun i => (y i : Coef)) ∈ Set.range σ := hσr ▸ fun i => (y i).2
      obtain ⟨s, hs⟩ := this
      exact ⟨s, funext fun i => Subtype.ext (congrFun hs i)⟩
  have hfin : Module.finrank ℝ (coefSub d) = d := (subalgebra (dsub_of_allowed hd)).1
  haveI : FiniteDimensional ℝ (coefSub d) :=
    Module.finite_of_finrank_pos (by have := one_le_of_allowed hd; omega)
  have h1 := (LinearEquiv.ofBijective τ hτ).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at h1
  simpa [hfin, mul_comm] using h1

/-- **Lemma 6.5 (two centres).** Let `K ⊆ ℝ^N` be a compact convex set with full affine hull,
`(3, d)` allowed, and suppose the extreme points `M` of `K` form a compact connected embedded
manifold (of some class `C^j` and dimension `m`) covered by patches `IsPatch M P d`: each `P` is
relatively open in `M`, every nonempty relatively open part of `P` spans, and some centre `p ∈ P`
has linear coordinates `(w, s, H) ∈ ℝ × D² × Herm₂(D)` in which `M` is the graph of
`s ↦ (1, s, J(s) + o(|s|²))`, while for each `q ∈ M` near `p` some nondegenerate quadratic form
on `V / T̂_q` vanishes on the image of `P`.

Then `N = 3d + 2`, `m = 2d`, and some linear isomorphism `Φ : ℝ × ℝ^N ≃ Herm₃(D)` maps the cone
over `K` onto the positive cone `𝒫₃(D)` and the lifts of the points of `M` onto positive multiples
of trace-one idempotents, reaching each of them. Consequently `M` is projectively equivalent to
`J₃(D)` and `K` is affinely isomorphic to `S₃(D)`. -/
theorem twoCentre (hd : Allowed 3 d) (K : Set (U N)) (hK : IsCompact K) (hcv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤) (hMc : IsCompact (Set.extremePoints ℝ K))
    (hMconn : IsConnected (Set.extremePoints ℝ K)) {j : WithTop ℕ∞} {m : ℕ}
    (hM : Embedded j (Set.extremePoints ℝ K) m)
    (hcover : ∀ x ∈ Set.extremePoints ℝ K, ∃ P : Set (U N), x ∈ P ∧
      IsPatch (Set.extremePoints ℝ K) P d) :
    N = 3 * d + 2 ∧ m = 2 * d ∧
      ∃ Φ : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d,
        (fun v => (Φ v : Mat 3)) '' coneOf (lift '' K) = PosCone 3 d ∧
        (∀ x ∈ Set.extremePoints ℝ K, ∃ P ∈ Idem 3 d, ∃ t : ℝ, 0 < t ∧
          (Φ (lift x) : Mat 3) = t • P) ∧
        (∀ P ∈ Idem 3 d, ∃ x ∈ Set.extremePoints ℝ K, ∃ t : ℝ, 0 < t ∧
          (Φ (lift x) : Mat 3) = t • P) ∧
        ProjEquiv (Set.extremePoints ℝ K) (Idem 3 d) ∧ AffIsoOn K (St 3 d) := by
  set M := Set.extremePoints ℝ K with hMdef
  obtain ⟨x₀, hx₀⟩ := hMconn.nonempty
  obtain ⟨P₀, hx₀P₀, hP₀⟩ := hcover x₀ hx₀
  -- the dimension of `M`
  have hm : m = 2 * d := by
    obtain ⟨⟨OP, -, hPeq⟩, -, p, hpP, ⟨m', b', f', hG', σ, χ, hσ, hσr, -⟩, -⟩ := hP₀
    obtain ⟨b, f, hG⟩ := hM p (hPeq ▸ hpP).2
    rw [(graphDimEq hG hG').1]
    exact centreChart_dim hd σ hσ hσr
  subst hm
  -- one patch, propagated to all of `M`
  have hloc : ∀ x ∈ M, ∃ O : Set (U N), IsOpen O ∧ x ∈ O ∧
      ∃ B' : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d, ∀ y ∈ O ∩ M, (B' (lift y) : Mat 3) ∈ rankOne 3 d := by
    intro x hx
    obtain ⟨P, hxP, hP⟩ := hcover x hx
    obtain ⟨O, hO, rfl⟩ := hP.1
    obtain ⟨B', hB'⟩ := patchEquiv hd hP
    exact ⟨O, hO, hxP.1, B', hB'⟩
  obtain ⟨O₀, hO₀, hO₀x, B, hB⟩ := hloc x₀ hx₀
  obtain ⟨hto, honto⟩ := propagateRayCharts hd hMc hMconn hM hloc B hO₀ ⟨x₀, hO₀x, hx₀⟩ hB
  -- the sign
  have hpre : IsPreconnected (lift '' M) :=
    hMconn.isPreconnected.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hsign := raySign hd (lift '' M) hpre B
    (by rintro _ ⟨x, hx, rfl⟩; exact hto x hx)
    (by intro P hP; obtain ⟨x, hx, t, ht, h⟩ := honto P hP; exact ⟨lift x, ⟨x, hx, rfl⟩, t, ht, h⟩)
  obtain ⟨Φ, hΦcone, hΦto, hΦonto⟩ : ∃ Φ : (ℝ × U N) ≃ₗ[ℝ] hermSub 3 d,
      (fun v => (Φ v : Mat 3)) '' coneOf (lift '' M) = PosCone 3 d ∧
      (∀ x ∈ M, ∃ P ∈ Idem 3 d, ∃ t : ℝ, t ≠ 0 ∧ (Φ (lift x) : Mat 3) = t • P) ∧
      (∀ P ∈ Idem 3 d, ∃ x ∈ M, ∃ t : ℝ, t ≠ 0 ∧ (Φ (lift x) : Mat 3) = t • P) := by
    rcases hsign with h | h
    · exact ⟨B, h, hto, honto⟩
    · refine ⟨B.trans (LinearEquiv.neg ℝ), by simpa using h, fun x hx => ?_, fun P hP => ?_⟩
      · obtain ⟨P, hP, t, ht, h⟩ := hto x hx
        exact ⟨P, hP, -t, neg_ne_zero.2 ht, by simp [h]⟩
      · obtain ⟨x, hx, t, ht, h⟩ := honto P hP
        exact ⟨x, hx, -t, neg_ne_zero.2 ht, by simp [h]⟩
  -- the cone over `K` is the cone over `M`
  have hKM : convexHull ℝ M = K := ProjectiveFaces.Hull.exactExt hK hcv
  have hconeKM : coneOf (lift '' K) = coneOf (lift '' M) := by
    rw [← hKM, ← coe_liftAff, AffineMap.image_convexHull, coneOf_convexHull]
  rw [← hconeKM] at hΦcone
  have hMK : M ⊆ K := fun x hx => hx.1
  -- positivity of the multiples
  have hpos : ∀ x ∈ K, ∀ P ∈ Idem 3 d, ∀ t : ℝ, t ≠ 0 → (Φ (lift x) : Mat 3) = t • P → 0 < t := by
    intro x hx P hP t ht h
    have hmem : (Φ (lift x) : Mat 3) ∈ PosCone 3 d :=
      hΦcone ▸ ⟨lift x, subset_coneOf ⟨x, hx, rfl⟩, rfl⟩
    have := (tracePos hd hmem).1
    rw [h, htr_smul', hP.2.2, mul_one] at this
    exact lt_of_le_of_ne this (Ne.symm ht)
  have hΦinj : Function.Injective fun v => (Φ v : Mat 3) := fun v w h =>
    Φ.injective (Subtype.ext h)
  -- dimension count
  have hN : N = 3 * d + 2 := by
    have h1 := Φ.finrank_eq
    have h2 := hermDim (n := 3) (dsub_of_allowed hd)
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at h1
    omega
  refine ⟨hN, rfl, Φ, hΦcone, fun x hx => ?_, fun P hP => ?_, ?_, ?_⟩
  · obtain ⟨P, hP, t, ht, h⟩ := hΦto x hx
    exact ⟨P, hP, t, hpos x (hMK hx) P hP t ht h, h⟩
  · obtain ⟨x, hx, t, ht, h⟩ := hΦonto P hP
    exact ⟨x, hx, t, hpos x (hMK hx) P hP t ht h, h⟩
  · -- projective equivalence
    refine ⟨(hermSub 3 d).subtype ∘ₗ (Φ : (ℝ × U N) →ₗ[ℝ] hermSub 3 d),
      fun v _ w _ h => hΦinj h, ?_, hΦto, hΦonto⟩
    have hspanM : liftSpan M = ⊤ := by
      apply span_lift_eq_top
      rw [← affineSpan_convexHull, hKM, hfull]
    rw [hspanM, Submodule.map_top, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      Submodule.range_subtype]
    exact ((openSpan hd isOpen_univ (by
      obtain ⟨P, hP⟩ := (pivotAtlas hd).2.1.nonempty; exact ⟨P, hP, mem_univ _⟩)).symm.trans
      (by rw [inter_univ]))
  · -- the affine isomorphism
    set C := coneOf (lift '' K) with hCdef
    have hC : ∀ v, v ∈ C ↔ (Φ v : Mat 3) ∈ PosCone 3 d := by
      intro v
      constructor
      · intro hv; exact hΦcone ▸ ⟨v, hv, rfl⟩
      · intro hv
        rw [← hΦcone] at hv
        obtain ⟨w, hw, hwv⟩ := hv
        rwa [hΦinj hwv] at hw
    obtain ⟨Ψ, -, -, hΨst⟩ := ProjectiveFaces.Normalize.normalizeSection hd Φ
      (LinearMap.fst ℝ ℝ (U N)) C hC (fun v hv hne => cone_height_pos hv hne)
    set F := Φ.trans Ψ with hFdef
    obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective (hermSub 3 d).subtype
      (Submodule.ker_subtype _)
    have hRX : ∀ X (hX : X ∈ Herm 3 d), R X = ⟨X, hX⟩ := fun X hX =>
      LinearMap.congr_fun hR ⟨X, hX⟩
    let Fm : (ℝ × U N) →ₗ[ℝ] Mat 3 := (hermSub 3 d).subtype ∘ₗ (F : (ℝ × U N) →ₗ[ℝ] hermSub 3 d)
    let f : U N →ᵃ[ℝ] Mat 3 := Fm.toAffineMap.comp (liftAff N)
    let g : Mat 3 →ᵃ[ℝ] U N :=
      ((LinearMap.snd ℝ ℝ (U N)) ∘ₗ (F.symm : hermSub 3 d →ₗ[ℝ] ℝ × U N) ∘ₗ R).toAffineMap
    have hf : ∀ x, f x = (F (lift x) : Mat 3) := fun x => by
      simp [f, Fm, liftAff_apply]
    have hg : ∀ X (hX : X ∈ Herm 3 d), g X = (F.symm ⟨X, hX⟩).2 := fun X hX => by
      simp [g, hRX X hX]
    have hst : ∀ v, (v ∈ C ∧ v.1 = 1) ↔ (F v : Mat 3) ∈ St 3 d := hΨst
    have hherm : ∀ X ∈ St 3 d, X ∈ Herm 3 d := fun X hX => hX.1.1
    refine ⟨f, g, fun x hx => ?_, fun X hX => ?_, fun x _ => ?_, fun X hX => ?_⟩
    · rw [hf]
      exact (hst (lift x)).1 ⟨subset_coneOf ⟨x, hx, rfl⟩, rfl⟩
    · rw [hg X (hherm X hX)]
      have h1 := (hst (F.symm ⟨X, hherm X hX⟩)).2 (by simpa using hX)
      exact (cone_slice hcv h1.1 h1.2).2
    · have hmem : (F (lift x) : Mat 3) ∈ Herm 3 d := (F (lift x)).2
      rw [hf, hg _ hmem]
      simp [lift]
    · have h1 := (hst (F.symm ⟨X, hherm X hX⟩)).2 (by simpa using hX)
      have h2 := (cone_slice hcv h1.1 h1.2).1
      rw [hg X (hherm X hX), hf, ← h2]
      simp

end ProjectiveFaces.TwoCentre
