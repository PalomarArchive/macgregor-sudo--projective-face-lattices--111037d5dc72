module

public import ProjectiveFaces.Variation.Null
public import ProjectiveFaces.Variation.Conditions
public import ProjectiveFaces.Variation.Kernel
public import ProjectiveFaces.Pencil.Point

/-!
# How supports move (Lemma 6.6)

Hypotheses of Theorem 6.1 (forward direction): `K ⊆ ℝ^N` nonempty, compact, convex, with full
affine hull; `c` interior; `M = ext K` compact, connected, an embedded `C²` submanifold of dimension
`m > 0`; (a) nearby pairs of distinct extreme points share a support (`NearPairs K c`); (b) the
family `E = supportFamily K c` is compact and an embedded `C¹` submanifold of dimension `e`.

Lemma 6.6 of the paper. The points `p` admitting a support whose only zero is `p` and whose Hessian
is positive definite form a dense open set `U = exposedSet K c` (`exposedOpenDense`). At each
`p ∈ U` conditions (i)–(iii) of Proposition 6.3 hold with `k = d ∈ {1, 2, 4, 8}` and `dim E = 2d`
(`pencilConds`). In the coordinates of Proposition 6.3 the normal coordinate of every point of `M`
sharing a support with `p` is a Hermitian `2 × 2` matrix of determinant zero (`sharedNull`).
`supportBoundary` collects these conclusions in the form used for the proof of Theorem 6.1.

`exposedOpenDense` comes from `ProjectiveFaces.SupportData`; `psdCriterion` and `sharedNull` from
`nonneg_of_psd`; conditions (ii) and (iii) from `condII_of_exposed` and `condIII_of_exposed`;
condition (i) and `dim E = 2d` (`kernelDim`) from `condI_of_exposed` (kernel dimension
`N - dim E - 2`) together with Proposition 6.3 (`firstNormalForm`, `normalCount`).
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.SupportData
  ProjectiveFaces.Graph ProjectiveFaces.Jet ProjectiveFaces.Pencil ProjectiveFaces.Herm
open scoped _root_.Topology

/-- **Lemma 6.6, first sentence.** Under the hypotheses of Theorem 6.1 (only compactness of `E`
is used from (b), and (a) is not used), the exposed points form a relatively open dense subset of
the extreme points. -/
theorem exposedOpenDense {N m : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hMc : IsCompact (K.extremePoints ℝ)) (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m)
    (hEc : IsCompact (supportFamily K c)) :
    (∃ O : Set (U N), IsOpen O ∧ O ∩ K.extremePoints ℝ = exposedSet K c) ∧
      ∀ O : Set (U N), IsOpen O → (O ∩ K.extremePoints ℝ).Nonempty →
        (O ∩ exposedSet K c).Nonempty := by
  obtain ⟨p, hp⟩ := hKc.extremePoints_nonempty hne
  obtain ⟨b, f, hf⟩ := hM p hp
  have hN : 0 < N := by have := dim_eq_of_graphAt hf; omega
  exact exposureOpenDense hKc hcv hfull hN hc hMc hM hEc.isClosed

/-- **The Hessian criterion** (proof of Lemma 6.6, fourth paragraph). At an exposed point, under
the hypotheses of Theorem 6.1, a functional critical along `M` at `p` has positive semidefinite
Hessian exactly when it is nonnegative on `K`. -/
theorem psdCriterion {N m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hMc : IsCompact (K.extremePoints ℝ)) (hMconn : IsConnected (K.extremePoints ℝ))
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) {b : ℕ} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)}
    {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W)
    {β : ℝ × U N} (hβ : Crit (K.extremePoints ℝ) p β) :
    (pencilMat f (normalDual A β)).PosSemidef ↔ ∀ x ∈ K, 0 ≤ affEval β x := by
  exact ⟨fun hpsd => nonneg_of_psd hne hKc hcv hfull hc hM hm ha hEc hE hp hg hβ hpsd,
    fun hnn => psd_of_nonneg hg (fun x hx => hnn x (extremePoints_subset hx)) hβ.1⟩

/-- **Lemma 6.6, condition (i) and the dimension of `E`.** At every exposed point the nonzero
singular positive semidefinite members of the Hessian pencil all have kernel dimension
`d ∈ {1, 2, 4, 8}`, in every `C²` local graph, and `dim E = 2d`.

Proof: `condI_of_exposed` gives condition (i) with `d = N - dim E - 2` in every chart;
Proposition 6.3 (`firstNormalForm`, `normalCount`, with conditions (ii) and (iii)) gives
`d ∈ {1, 2, 4, 8}` and `N = 3d + 2`, and `dim E + 3 ≤ N` (`dim_add_three_le`) gives `dim E = 2d`. -/
theorem kernelDim {N m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hMc : IsCompact (K.extremePoints ℝ)) (hMconn : IsConnected (K.extremePoints ℝ))
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) :
    ∃ d : ℕ, (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧ e = 2 * d ∧
      ∀ (b : ℕ) (A : U N ≃L[ℝ] U m × U b) (Ω : Set (U m)) (f : U m → U b) (W : Set (U N)),
        IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W → CondI f d := by
  obtain ⟨b₀, f₀, A₀, Ω₀, W₀, hg₀⟩ := hM p hp.1
  have he3 := dim_add_three_le ha hEc hE hp (IsGraphAt.mono hg₀ (by norm_num)) hm
  have hI : ∀ (b : ℕ) (A : U N ≃L[ℝ] U m × U b) (Ω : Set (U m)) (f : U m → U b)
      (W : Set (U N)), IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W → CondI f (N - e - 2) :=
    fun b A Ω f W hg => condI_of_exposed hne hKc hcv hfull hc hM hm ha hEc hE hp hg
  have hgr₀ : GraphAt 2 (K.extremePoints ℝ) p m b₀ f₀ := ⟨A₀, Ω₀, W₀, hg₀⟩
  have hi₀ := hI b₀ A₀ Ω₀ f₀ W₀ hg₀
  have hii₀ := condII_of_exposed hne hKc hcv hfull hc hM hm ha hEc hE hp hg₀
  have hiii₀ := condIII_of_exposed hne hKc hcv hfull hc hM hm ha hEc hE hp hg₀
  obtain ⟨⟨-, hd, -⟩, -⟩ := firstNormalForm (contDiffAt_of_graphAt hgr₀) hi₀ hii₀
  have hN := ((normalCount hgr₀ hi₀ hii₀).2).2 hiii₀
  exact ⟨N - e - 2, hd, by omega, hI⟩

/-- **Lemma 6.6, conditions (i)–(iii).** At every exposed point conditions (i)–(iii) of
Proposition 6.3 hold in every `C²` local graph, with kernel dimension `d ∈ {1, 2, 4, 8}`, and
`dim E = 2d`. Conditions (ii) and (iii) are `condII_of_exposed` and `condIII_of_exposed`;
condition (i) and `dim E = 2d` are `kernelDim`. -/
theorem pencilConds {N m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hMc : IsCompact (K.extremePoints ℝ)) (hMconn : IsConnected (K.extremePoints ℝ))
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) :
    ∃ d : ℕ, (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧ e = 2 * d ∧
      ∀ (b : ℕ) (A : U N ≃L[ℝ] U m × U b) (Ω : Set (U m)) (f : U m → U b) (W : Set (U N)),
        IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W → CondI f d ∧ CondII f ∧ CondIII f := by
  obtain ⟨d, hd, he, hI⟩ := kernelDim hne hKc hcv hfull hc hMc hMconn hM hm ha hEc hE hp
  exact ⟨d, hd, he, fun b A Ω f W hg => ⟨hI b A Ω f W hg,
    condII_of_exposed hne hKc hcv hfull hc hM hm ha hEc hE hp hg,
    condIII_of_exposed hne hKc hcv hfull hc hM hm ha hEc hE hp hg⟩⟩

/-- **Lemma 6.6, last sentence.** At an exposed point, in any `C²` local graph and any coordinates
`σ`, `χ` of Proposition 6.3 in which `χ (J (σ s)) = ½ D²f(0)(s, s)` and `χ` maps `Herm 2 d` onto
the normal space, the normal coordinate `(A (y - p))₂` of every extreme point `y` sharing a support
with `p` is `χ H` for a Hermitian `H` of determinant zero.

Proof: `H` lies in the cone generated by the `J(t)`, since every functional nonnegative on the
`J(σ s)` gives, through `χ`, a critical functional with positive semidefinite Hessian, hence (by
`psdCriterion`) nonnegative on `K` and at `y`; and the shared support is a nonzero functional of the
dual cone vanishing at `H` (`hdet_zero_of_cone`). The hypothesis `d ∈ {1, 2, 4, 8}` (supplied by
`pencilConds`) makes `J(σ s)` Hermitian. -/
theorem sharedNull {N m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hMc : IsCompact (K.extremePoints ℝ)) (hMconn : IsConnected (K.extremePoints ℝ))
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) {b : ℕ} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)}
    {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W) {d : ℕ}
    {σ : U m →ₗ[ℝ] (Fin 2 → Coef)} {χ : Mat 2 →ₗ[ℝ] U b} (hσ : Function.Injective σ)
    (hσr : Set.range σ = Col 2 d) (hχ : Set.InjOn χ (Herm 2 d)) (hχr : χ '' Herm 2 d = Set.univ)
    (hJ : ∀ s, χ (Jmap (σ s)) = (1 / 2 : ℝ) • secondDeriv f s s)
    (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) {y : U N}
    (hy : y ∈ K.extremePoints ℝ) (hsh : SharedSupport K c p y) :
    ∃ H ∈ Herm 2 d, χ H = (A (y - p)).2 ∧ hdet H = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hg1 : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W := IsGraphAt.mono hg (by norm_num)
  have hsplit : ∀ x, x = A.symm ((A x).1, 0) + A.symm (0, (A x).2) := by
    intro x; rw [← map_add]; simp
  have hJh : ∀ s, Jmap (σ s) ∈ Herm 2 d := fun s =>
    Jmap_mem_herm hd (by rw [← hσr]; exact ⟨s, rfl⟩)
  -- `χ` is a linear isomorphism from `Herm 2 d` onto the normal space
  have hinj : Function.Injective (χ.domRestrict (hermSub 2 d)) :=
    fun X Y h => Subtype.ext (hχ X.2 Y.2 h)
  have hsurj : Function.Surjective (χ.domRestrict (hermSub 2 d)) := fun k => by
    have : k ∈ χ '' Herm 2 d := hχr ▸ trivial
    obtain ⟨X, hX, rfl⟩ := this; exact ⟨⟨X, hX⟩, rfl⟩
  set Φ := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩ with hΦdef
  have hΦ : ∀ X (hX : X ∈ Herm 2 d), Φ.symm (χ X) = ⟨X, hX⟩ := fun X hX =>
    Φ.symm_apply_eq.2 rfl
  -- the functional `x ↦ ν ((A (x - p))₂)`
  let mkβ : Module.Dual ℝ (U b) → ℝ × U N := fun ν =>
    SupportData.ofCLM ((LinearMap.toContinuousLinearMap ν).comp
      ((ContinuousLinearMap.snd ℝ (U m) (U b)).comp (A : U N →L[ℝ] U m × U b))) p
  have hlinβ : ∀ ν x, linEval (mkβ ν) x = ν (A x).2 := by
    intro ν x; simp [mkβ, SupportData.linEval_ofCLM]
  have haffβ : ∀ ν x, affEval (mkβ ν) x = ν (A (x - p)).2 := by
    intro ν x; simp [mkβ, SupportData.affEval_ofCLM]
  have hcritβ : ∀ ν, Crit (K.extremePoints ℝ) p (mkβ ν) := fun ν =>
    crit_of_chart hg1 (by rw [haffβ]; simp) (fun u => by rw [hlinβ]; simp)
  have hnd : ∀ ν, normalDual A (mkβ ν) = ν := fun ν =>
    LinearMap.ext fun k => by rw [normalDual_apply, hlinβ]; simp
  obtain ⟨H, hH, hHχ⟩ : (A (y - p)).2 ∈ χ '' Herm 2 d := hχr ▸ trivial
  -- the shared support
  obtain ⟨g, hgE, hgp, hgy⟩ := hsh
  have hgnn : ∀ x ∈ K, 0 ≤ affEval g x := (isSupport_of_mem hgE).1
  have hgc : affEval g c = 1 := (isSupport_of_mem hgE).2.1
  have hgcrit := (crit_of_support (fun x hx => hgnn x (extremePoints_subset hx)) hgp).2
    m b A Ω f W hg1
  have hglin : ∀ x, linEval g x = normalDual A g (A x).2 := by
    intro x
    conv_lhs => rw [hsplit x]
    rw [linEval_add, hgcrit, normalDual_apply, zero_add]
  have hgpsd := (psd_iff_quad hg _).1
    (psd_of_nonneg hg (fun x hx => hgnn x (extremePoints_subset hx)) hgp)
  refine ⟨H, hH, hHχ, hdet_zero_of_cone hd1 hH ?_ (normalDual A g ∘ₗ χ) ?_ ?_ ?_⟩
  · -- `H` lies in the closed cone generated by the `J(t)`
    intro ψ hψ
    set ν := (ψ.domRestrict (hermSub 2 d)) ∘ₗ Φ.symm.toLinearMap with hν
    have hνχ : ∀ X ∈ Herm 2 d, ν (χ X) = ψ X := by
      intro X hX
      rw [hν, LinearMap.comp_apply, LinearEquiv.coe_coe, hΦ X hX]; rfl
    have hpsd : (pencilMat f (normalDual A (mkβ ν))).PosSemidef := by
      rw [hnd, psd_iff_quad hg]
      intro x
      have h2 : secondDeriv f x x = (2 : ℝ) • χ (Jmap (σ x)) := by
        rw [hJ, smul_smul]; norm_num
      rw [h2, map_smul, hνχ _ (hJh x), smul_eq_mul]
      exact mul_nonneg (by norm_num) (hψ _)
    have := nonneg_of_psd hne hKc hcv hfull hc hM hm ha hEc hE hp hg (hcritβ ν) hpsd y
      (extremePoints_subset hy)
    rwa [haffβ, ← hHχ, hνχ H hH] at this
  · -- the shared support is nonnegative on the `J(σ s)`
    intro t ht
    rw [← hσr] at ht
    obtain ⟨s, rfl⟩ := ht
    rw [LinearMap.comp_apply, hJ, map_smul, smul_eq_mul]
    exact mul_nonneg (by norm_num) (hgpsd s)
  · -- and vanishes at `H`
    rw [LinearMap.comp_apply, hHχ, ← hglin, ← SupportBase.affEval_sub, hgy, hgp, sub_zero]
  · -- but not on all of `Herm 2 d`
    by_contra hcon
    push_neg at hcon
    have h0 : ∀ k, normalDual A g k = 0 := by
      intro k
      have : k ∈ χ '' Herm 2 d := hχr ▸ trivial
      obtain ⟨X, hX, rfl⟩ := this
      exact hcon X hX
    have := SupportBase.affEval_sub g c p
    rw [hgc, hgp, hglin, h0] at this
    norm_num at this

/-- **How supports move (Lemma 6.6).** Under the hypotheses of Theorem 6.1: the exposed set `U` is
relatively open and dense in `M`; at each `p ∈ U` there is `d ∈ {1, 2, 4, 8}` with `m = 2d`,
`dim E = 2d` and `N = 3d + 2`, and in every `C²` local graph at `p` conditions (i)–(iii) of
Proposition 6.3 hold with `k = d`, and there are coordinates `σ`, `χ` of that proposition
(`χ (J (σ s)) = ½ D²f(0)(s, s)`, `χ` onto the normal space) in which every extreme point sharing a
support with `p` has normal coordinate of determinant zero. -/
theorem supportBoundary {N m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hMc : IsCompact (K.extremePoints ℝ)) (hMconn : IsConnected (K.extremePoints ℝ))
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e) :
    (∃ O : Set (U N), IsOpen O ∧ O ∩ K.extremePoints ℝ = exposedSet K c) ∧
    (∀ O : Set (U N), IsOpen O → (O ∩ K.extremePoints ℝ).Nonempty →
      (O ∩ exposedSet K c).Nonempty) ∧
    ∀ p ∈ exposedSet K c, ∃ d : ℕ, (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧ m = 2 * d ∧ e = 2 * d ∧
      N = 3 * d + 2 ∧
      ∀ (b : ℕ) (A : U N ≃L[ℝ] U m × U b) (Ω : Set (U m)) (f : U m → U b) (W : Set (U N)),
        IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W →
          CondI f d ∧ CondII f ∧ CondIII f ∧
          ∃ (σ : U m →ₗ[ℝ] (Fin 2 → Coef)) (χ : Mat 2 →ₗ[ℝ] U b),
            Function.Injective σ ∧ Set.range σ = Col 2 d ∧ Set.InjOn χ (Herm 2 d) ∧
            χ '' Herm 2 d = Set.univ ∧
            (∀ s, χ (Jmap (σ s)) = (1 / 2 : ℝ) • secondDeriv f s s) ∧
            ∀ y ∈ K.extremePoints ℝ, SharedSupport K c p y →
              ∃ H ∈ Herm 2 d, χ H = (A (y - p)).2 ∧ hdet H = 0 := by
  obtain ⟨hO, hD⟩ := exposedOpenDense hne hKc hcv hfull hc hMc hM hm hEc
  refine ⟨hO, hD, fun p hp => ?_⟩
  obtain ⟨d, hd, he, hcond⟩ :=
    pencilConds hne hKc hcv hfull hc hMc hMconn hM hm ha hEc hE hp
  obtain ⟨b₀, f₀, A₀, Ω₀, W₀, hg₀⟩ := hM p hp.1
  have hgr₀ : GraphAt 2 (K.extremePoints ℝ) p m b₀ f₀ := ⟨A₀, Ω₀, W₀, hg₀⟩
  obtain ⟨hi₀, hii₀, hiii₀⟩ := hcond b₀ A₀ Ω₀ f₀ W₀ hg₀
  obtain ⟨⟨hm2, -⟩, -⟩ := firstNormalForm (contDiffAt_of_graphAt hgr₀) hi₀ hii₀
  have hN := ((normalCount hgr₀ hi₀ hii₀).2).2 hiii₀
  refine ⟨d, hd, hm2, he, hN, fun b A Ω f W hg => ?_⟩
  have hgr : GraphAt 2 (K.extremePoints ℝ) p m b f := ⟨A, Ω, W, hg⟩
  obtain ⟨hi, hii, hiii⟩ := hcond b A Ω f W hg
  obtain ⟨-, σ, χ, hσ, hσr, hχ, hχr, hJ⟩ := firstNormalForm (contDiffAt_of_graphAt hgr) hi hii
  have hχu : χ '' Herm 2 d = Set.univ := by
    rw [hχr, (condIII_iff f).1 hiii]; rfl
  exact ⟨hi, hii, hiii, σ, χ, hσ, hσr, hχ, hχu, hJ, fun y hy hsh =>
    sharedNull hne hKc hcv hfull hc hMc hMconn hM hm ha hEc hE hp hg hσ hσr hχ hχu hJ hd hy hsh⟩

end ProjectiveFaces.Variation
