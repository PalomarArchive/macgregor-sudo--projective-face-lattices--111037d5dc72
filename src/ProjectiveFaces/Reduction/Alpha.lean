module

public import ProjectiveFaces.Reduction.Smooth
public import ProjectiveFaces.Reduction.Constant

/-!
# The second normal component is a constant multiple of the first

For a smooth graph `f` whose Hessians have type `D` (`dim D ≥ 2`), split `ℝ^b = W ⊕ W'` with `W`
the first normal space at `0`. Near `0` the second component of `D²f(a)` is `α(a)` applied to the
first, for a smooth `α`. Differentiating gives that `(Dα(a) y)(B(x, z))` is symmetric in `x, y`,
so `Dα = 0` by `constantFactor` in model coordinates. Hence `α = α₀` near `0`, and
`f` takes values in the `(d + 2)`-dimensional space `S = {y | κ y = α₀ (π y)}`, which is the first
normal space at every nearby point (`graphLinear`). This is the last analytic step of Lemma 7.4.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Reduction

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.SpinBasic Module Filter
  CompositionAlgebra
open scoped ContDiff

variable {D : Type*} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D] {d : ℕ}

/-- If `(Dα y)(B(x, z))` is symmetric in `x, y` for `B` of model type (`dim D ≥ 2`), then
`Dα = 0`. -/
theorem deriv_eq_zero_of_symm {V W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (hD : 2 ≤ finrank ℝ D) {B : V →L[ℝ] V →L[ℝ] W} (hB : Symbol.IsModelType D B)
    (A : V →L[ℝ] W →L[ℝ] W') (hsym : ∀ x y z, A y (B x z) = A x (B y z)) : A = 0 := by
  obtain ⟨γ, h, hγh⟩ := hB
  let A' : (D × D) →ₗ[ℝ] Herm2 D →ₗ[ℝ] W' :=
    LinearMap.mk₂ ℝ (fun u n => A (γ.symm u) (h n)) (by intros; simp) (by intros; simp)
      (by intros; simp) (by intros; simp)
  have hA' : A' = 0 := by
    refine constantFactor hD A' fun x y z => ?_
    show A (γ.symm y) (h (Jpair x z)) = A (γ.symm x) (h (Jpair y z))
    have h1 := hγh (γ.symm x) (γ.symm z)
    have h2 := hγh (γ.symm y) (γ.symm z)
    simp only [LinearEquiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2, hsym]
  ext y w
  obtain ⟨n, rfl⟩ := h.surjective w
  have := congrArg (fun T => T (γ y) n) hA'
  simpa [A'] using this

/-- A function with values near `a` in a subspace has its derivative at `a` in the subspace. -/
theorem hasFDerivAt_mem {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (Δ : Submodule ℝ X)
    {g : E → X} {L : E →L[ℝ] X} {a : E} (hg : HasFDerivAt g L a)
    (hev : ∀ᶠ s in nhds a, g s ∈ Δ) (v : E) : L v ∈ Δ := by
  by_contra hv
  obtain ⟨ℓ, hℓv, hℓΔ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let ℓc : X →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  have h1 : HasFDerivAt (fun s => ℓc (g s)) (ℓc.comp L) a := ℓc.hasFDerivAt.comp a hg
  have h2 : HasFDerivAt (fun s => ℓc (g s)) (0 : E →L[ℝ] ℝ) a := by
    refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) a).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    have : ℓ (g s) ∈ Submodule.map ℓ Δ := ⟨g s, hs, rfl⟩
    rw [hℓΔ] at this
    simpa [ℓc] using this
  have := congrArg (fun T => T v) (h1.unique h2)
  exact hℓv (by simpa [ℓc] using this)

/-- **Lemma 7.4, linear reduction.** A smooth graph `f` on `Ω ∋ 0` with `f 0 = 0`, `Df(0) = 0`,
whose Hessians have type `D` (`dim D ≥ 2`), takes values near `0` in a subspace `S` of dimension
`d + 2`, which is the span of the values of `D²f(a)` at every nearby `a`. -/
theorem graphLinear (e : CoefEmb D d) (hD : 2 ≤ finrank ℝ D)
    (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) {m b : ℕ} {f : U m → U b} {Ω : Set (U m)}
    (hΩ : IsOpen Ω) (h0 : (0 : U m) ∈ Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hT : ∀ a ∈ Ω, HessType (fderiv ℝ (fderiv ℝ f) a) d) (hf0 : f 0 = 0)
    (hDf0 : fderiv ℝ f 0 = 0) :
    ∃ Ω₃ ⊆ Ω, IsOpen Ω₃ ∧ (0 : U m) ∈ Ω₃ ∧ ∃ S : Submodule ℝ (U b),
      finrank ℝ S = d + 2 ∧ (∀ s ∈ Ω₃, f s ∈ S) ∧
        ∀ a ∈ Ω₃, valueSpan (fderiv ℝ (fderiv ℝ f) a) = S := by
  set H := fun a => fderiv ℝ (fderiv ℝ f) a with hHdef
  set N₀ := valueSpan (H 0)
  obtain ⟨N', hc⟩ := Submodule.exists_isCompl N₀
  let eW : U b ≃L[ℝ] N₀ × N' :=
    (Submodule.prodEquivOfIsCompl N₀ N' hc).symm.toContinuousLinearEquiv
  have heW : ∀ y, (eW y).1 = N₀.projectionOnto N' hc y := fun y => by
    simp [eW, Submodule.prodEquivOfIsCompl_symm_apply]
  have hπ0 : Set.InjOn (fun y => (eW y).1) (valueSpan (H 0)) := by
    intro x hx y hy hxy
    simp only [heW] at hxy
    rw [show x = ((⟨x, hx⟩ : N₀) : U b) from rfl, show y = ((⟨y, hy⟩ : N₀) : U b) from rfl,
      Submodule.projectionOnto_apply_left, Submodule.projectionOnto_apply_left] at hxy
    exact congrArg Subtype.val hxy
  have hπs0 : ∀ w : N₀, ∃ y ∈ valueSpan (H 0), (eW y).1 = w := fun w =>
    ⟨w, w.2, by rw [heW, Submodule.projectionOnto_apply_left]⟩
  have hf2 : ContDiffOn ℝ 2 f Ω := hf.of_le (by simp)
  obtain ⟨Ω₁, hΩ₁, hΩ₁o, h0₁, hsplit⟩ := split_nearby e hd hΩ h0 hf2 hT eW hπ0 hπs0
  let π : U b →L[ℝ] N₀ := (ContinuousLinearMap.fst ℝ N₀ N').comp (eW : U b →L[ℝ] N₀ × N')
  let κ : U b →L[ℝ] N' := (ContinuousLinearMap.snd ℝ N₀ N').comp (eW : U b →L[ℝ] N₀ × N')
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by simp)
  have hHs : ContDiffOn ℝ ∞ H Ω := hDf.fderiv_of_isOpen hΩ (by simp)
  have hN₀ : finrank ℝ N₀ = d + 2 := finrank_valueSpan hd (hT 0 h0)
  -- basis pairs at `0`
  have hspan0 : Submodule.span ℝ (Set.range fun uv : U m × U m => (eW (H 0 uv.1 uv.2)).1) = ⊤ := by
    refine eq_top_iff.mpr fun w _ => ?_
    obtain ⟨y, hy, rfl⟩ := hπs0 w
    have hle : (valueSpan (H 0)).map (π : U b →ₗ[ℝ] N₀) ≤
        Submodule.span ℝ (Set.range fun uv : U m × U m => (eW (H 0 uv.1 uv.2)).1) := by
      rw [valueSpan, Submodule.map_span_le]
      rintro _ ⟨uv, rfl⟩
      exact Submodule.subset_span ⟨uv, rfl⟩
    exact hle ⟨y, hy, rfl⟩
  obtain ⟨t, hti, -⟩ := ProjectiveFaces.FiniteTests.spanningTests _ hspan0
  let t₁ := fun k => (t k).1
  let t₂ := fun k => (t k).2
  let Lc : (U m →L[ℝ] U m →L[ℝ] U b) →L[ℝ] ((Fin (finrank ℝ N₀) → ℝ) →L[ℝ] N₀) :=
    (Symbol.pairSys t₁ t₂).comp (Symbol.bPart eW)
  let Pc : (U m →L[ℝ] U m →L[ℝ] U b) →L[ℝ] ((Fin (finrank ℝ N₀) → ℝ) →L[ℝ] N') :=
    (Symbol.pairSys t₁ t₂).comp (Symbol.cPart eW)
  let L : U m → (Fin (finrank ℝ N₀) → ℝ) →L[ℝ] N₀ := fun a => Lc (H a)
  have hL : ContDiffOn ℝ ∞ L Ω := by
    have h := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := U m →L[ℝ] U m →L[ℝ] U b)
      (F := (Fin (finrank ℝ N₀) → ℝ) →L[ℝ] N₀) Lc).comp_contDiffOn hHs
    exact h
  have hP : ContDiffOn ℝ ∞ (fun a => Pc (H a)) Ω := by
    have h := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := U m →L[ℝ] U m →L[ℝ] U b)
      (F := (Fin (finrank ℝ N₀) → ℝ) →L[ℝ] N') Pc).comp_contDiffOn hHs
    exact h
  have hL0 : Function.Injective (L 0) := by
    intro c c' hcc
    have := hti
    rw [linearIndependent_iff'] at this
    have h1 : ∑ k, (c - c') k • (eW (H 0 (t k).1 (t k).2)).1 = 0 := by
      have h : L 0 (c - c') = 0 := by rw [map_sub, hcc, sub_self]
      simpa only [L, Lc, t₁, t₂, ContinuousLinearMap.comp_apply, Symbol.pairSys_apply,
        Symbol.bPart_apply] using h
    have h2 := this Finset.univ (c - c') (by simpa using h1)
    funext k
    have := h2 k (Finset.mem_univ k)
    simpa [sub_eq_zero] using this
  obtain ⟨Ω₄, hΩ₄, hΩ₄o, h0₄, R, hR, hRL⟩ :=
    ProjectiveFaces.FiniteTests.invertMinor hΩ₁o h0₁ (hL.mono hΩ₁) hL0
  let αf : U m → N₀ →L[ℝ] N' := fun a => (Pc (H a)).comp (R a)
  have hαs : ContDiffOn ℝ ∞ αf Ω₄ :=
    (hP.mono fun a ha => hΩ₁ (hΩ₄ ha)).clm_comp hR
  -- the identity `κ ∘ D²f = α ∘ π ∘ D²f`
  have hid : ∀ a ∈ Ω₄, ∀ x z, κ (H a x z) = αf a (π (H a x z)) := by
    intro a ha x z
    obtain ⟨-, α', hα'⟩ := hsplit a (hΩ₄ ha)
    have hsurj : Function.Surjective (L a) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (L a : (Fin (finrank ℝ N₀) → ℝ) →ₗ[ℝ] N₀)) (by simp)).mp (hRL a ha).2
    have hαeq : αf a = α' := by
      ext1 w
      obtain ⟨c, rfl⟩ := hsurj w
      have hRc : R a (L a c) = c := by
        have := congrArg (fun T => T c) (hRL a ha).1
        simpa using this
      simp only [αf, ContinuousLinearMap.comp_apply, hRc]
      simp only [L, Lc, Pc, ContinuousLinearMap.comp_apply, Symbol.pairSys_apply, map_sum,
        map_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hα']
    rw [hαeq]
    exact hα' x z
  -- `Dα = 0` on `Ω₄`
  have hdα : ∀ a ∈ Ω₄, fderiv ℝ αf a = 0 := by
    intro a ha
    have hαd : HasFDerivAt αf (fderiv ℝ αf a) a :=
      ((hαs.contDiffAt (hΩ₄o.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
    have hHd : HasFDerivAt H (fderiv ℝ H a) a :=
      ((hHs.contDiffAt (hΩ.mem_nhds (hΩ₁ (hΩ₄ ha)))).differentiableAt (by simp)).hasFDerivAt
    have hsymm3 : ∀ x y, fderiv ℝ H a x y = fderiv ℝ H a y x := by
      intro x y
      have hc : ContDiffAt ℝ 2 (fderiv ℝ f) a :=
        (hDf.contDiffAt (hΩ.mem_nhds (hΩ₁ (hΩ₄ ha)))).of_le (by simp)
      exact (hc.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq x y
    have hkey : ∀ x y z, κ (fderiv ℝ H a y x z) =
        αf a (π (fderiv ℝ H a y x z)) + fderiv ℝ αf a y (π (H a x z)) := by
      intro x y z
      have hHxz : HasFDerivAt (fun s => H s x z)
          (((H a x).comp (0 : U m →L[ℝ] U m)) +
            ((H a).comp (0 : U m →L[ℝ] U m) + (fderiv ℝ H a).flip x).flip z) a :=
        (hHd.clm_apply (hasFDerivAt_const x a)).clm_apply (hasFDerivAt_const z a)
      have hl := κ.hasFDerivAt.comp a hHxz
      have hr := hαd.clm_apply (π.hasFDerivAt.comp a hHxz)
      have hev : (fun s => αf s (π (H s x z))) =ᶠ[nhds a] fun s => κ (H s x z) := by
        filter_upwards [hΩ₄o.mem_nhds ha] with s hs
        exact (hid s hs x z).symm
      have hu := (hl.congr_of_eventuallyEq hev).unique hr
      have := congrArg (fun T => T y) hu
      simpa using this
    obtain ⟨hmod, -⟩ := hsplit a (hΩ₄ ha)
    refine deriv_eq_zero_of_symm hD hmod (fderiv ℝ αf a) fun x y z => ?_
    simp only [Symbol.bPart_apply]
    have h1 := hkey x y z
    have h2 := hkey y x z
    rw [hsymm3 y x] at h1
    show fderiv ℝ αf a y (π (H a x z)) = fderiv ℝ αf a x (π (H a y z))
    exact add_left_cancel (h1.symm.trans h2)
  -- `α` is constant on a ball
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ₄o 0 h0₄
  set Ω₃ := Metric.ball (0 : U m) ε
  have hconst : ∀ s ∈ Ω₃, αf s = αf 0 := fun s hs =>
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (hαs.differentiableOn (by simp) |>.mono hball) (fun x hx => hdα x (hball hx)) hs
      (Metric.mem_ball_self hε)
  set α₀ := αf 0
  let Λ : U b →L[ℝ] N' := κ - α₀.comp π
  have hΛH : ∀ s ∈ Ω₃, ∀ x z, Λ (H s x z) = 0 := by
    intro s hs x z
    simp only [Λ, sub_apply, ContinuousLinearMap.comp_apply]
    rw [hid s (hball hs) x z, hconst s hs, sub_self]
  -- `Λ ∘ f = 0` on the ball
  have hΩ₃Ω : Ω₃ ⊆ Ω := fun s hs => hΩ₁ (hΩ₄ (hball hs))
  have hDfv : ∀ v, ∀ s ∈ Ω₃, Λ (fderiv ℝ f s v) = 0 := by
    intro v s hs
    have hd1 : ∀ x ∈ Ω₃, HasFDerivAt (fun s => Λ (fderiv ℝ f s v)) (0 : U m →L[ℝ] N') x := by
      intro x hx
      have hDd : HasFDerivAt (fderiv ℝ f) (H x) x :=
        ((hDf.contDiffAt (hΩ.mem_nhds (hΩ₃Ω hx))).differentiableAt (by simp)).hasFDerivAt
      have h1 := Λ.hasFDerivAt.comp x (hDd.clm_apply (hasFDerivAt_const v x))
      refine h1.congr_fderiv ?_
      ext w
      simp [hΛH x hx w v]
    have := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball _ _).isPreconnected
      (fun x hx => (hd1 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd1 x hx).fderiv) hs (Metric.mem_ball_self hε)
    rw [this, hDf0]; simp
  have hfS : ∀ s ∈ Ω₃, Λ (f s) = 0 := by
    intro s hs
    have hd1 : ∀ x ∈ Ω₃, HasFDerivAt (fun s => Λ (f s)) (0 : U m →L[ℝ] N') x := by
      intro x hx
      have hfd : HasFDerivAt f (fderiv ℝ f x) x :=
        ((hf.contDiffAt (hΩ.mem_nhds (hΩ₃Ω hx))).differentiableAt (by simp)).hasFDerivAt
      refine (Λ.hasFDerivAt.comp x hfd).congr_fderiv ?_
      ext v
      simp [hDfv v x hx]
    have := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball _ _).isPreconnected
      (fun x hx => (hd1 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd1 x hx).fderiv) hs (Metric.mem_ball_self hε)
    rw [this, hf0, map_zero]
  -- the space `S`
  let S : Submodule ℝ (U b) := LinearMap.ker (Λ : U b →ₗ[ℝ] N')
  have hSle : ∀ a ∈ Ω₃, valueSpan (H a) ≤ S := by
    intro a ha
    rw [valueSpan, Submodule.span_le]
    rintro _ ⟨uv, rfl⟩
    exact hΛH a ha uv.1 uv.2
  have hSinj : Function.Injective ((π : U b →ₗ[ℝ] N₀).comp S.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hy1 : π y = 0 := hy
    have hy2 : Λ y = 0 := y.2
    have hκ : κ y = 0 := by
      simpa [Λ, hy1] using hy2
    apply Subtype.ext
    apply eW.injective
    simp only [map_zero, ZeroMemClass.coe_zero]
    exact Prod.ext hy1 hκ
  have hSdim : finrank ℝ S ≤ d + 2 := hN₀ ▸ LinearMap.finrank_le_finrank_of_injective hSinj
  have hvs : ∀ a ∈ Ω₃, valueSpan (H a) = S := by
    intro a ha
    refine Submodule.eq_of_le_of_finrank_eq (hSle a ha) (le_antisymm ?_ ?_)
    · exact Submodule.finrank_mono (hSle a ha)
    · rw [finrank_valueSpan hd (hT a (hΩ₃Ω ha))]; exact hSdim
  refine ⟨Ω₃, hΩ₃Ω, Metric.isOpen_ball, Metric.mem_ball_self hε, S, ?_, hfS, hvs⟩
  rw [← hvs 0 (Metric.mem_ball_self hε), finrank_valueSpan hd (hT 0 h0)]

end ProjectiveFaces.Reduction
