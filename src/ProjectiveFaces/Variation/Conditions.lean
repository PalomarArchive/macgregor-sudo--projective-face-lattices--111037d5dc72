module

public import ProjectiveFaces.Variation.Nonneg
public import ProjectiveFaces.Variation.Coalesce

/-!
# Conditions (ii) and (iii) of Proposition 6.3 at an exposed point

Under the hypotheses of Theorem 6.1, at an exposed point `p` and in a `C²` local graph:

* (iii) `ν ↦ ν ∘ D²f(0)` is injective (`condIII_of_exposed`): if the Hessian pencil vanishes at
  `ν`, then the functionals `±(x ↦ ν((A (x - p))₂))` both have positive semidefinite Hessian, hence
  are both nonnegative on `K` (the Hessian criterion), hence vanish on `K`, and `ν = 0` since `K`
  has full affine hull;
* (ii) every vector is in the kernel of a nonzero singular positive semidefinite member of the
  pencil (`condII_of_exposed`): for `v ≠ 0`, the limit support `F` of coalescing zeros along `v`
  vanishes at `p`, its Hessian is positive semidefinite and kills `v`, and it is nonzero by (iii).

Both rest on `nonneg_of_psd`, hence on `variation`.
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.SupportData
  ProjectiveFaces.Graph ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

/-- The affine function `x ↦ ν((A (x - p))₂)`. -/
noncomputable def normalFun {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (p : U N)
    (ν : Module.Dual ℝ (U b)) : ℝ × U N :=
  ofCLM ((LinearMap.toContinuousLinearMap ν).comp
    ((ContinuousLinearMap.snd ℝ (U m) (U b)).comp (A : U N →L[ℝ] U m × U b))) p

theorem linEval_normalFun {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (p : U N)
    (ν : Module.Dual ℝ (U b)) (x : U N) : linEval (normalFun A p ν) x = ν (A x).2 := by
  simp [normalFun, linEval_ofCLM]

theorem affEval_normalFun {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (p : U N)
    (ν : Module.Dual ℝ (U b)) (x : U N) : affEval (normalFun A p ν) x = ν (A (x - p)).2 := by
  simp [normalFun, affEval_ofCLM]

theorem normalDual_normalFun {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (p : U N)
    (ν : Module.Dual ℝ (U b)) : normalDual A (normalFun A p ν) = ν :=
  LinearMap.ext fun k => by rw [normalDual_apply, linEval_normalFun]; simp

theorem crit_normalFun {M : Set (U N)} {p : U N} {m b : ℕ} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 1 M p A Ω f W)
    (ν : Module.Dual ℝ (U b)) : Crit M p (normalFun A p ν) :=
  crit_of_chart hg (by rw [affEval_normalFun]; simp) (fun u => by rw [linEval_normalFun]; simp)

/-- A support vanishing at `p` has nonzero normal part: its linear part vanishes on the tangent
space, and it is not constant since it equals `1` at `c` and `0` at `p`. -/
theorem normalDual_ne_zero {m b : ℕ} {K : Set (U N)} {c p : U N} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)}
    (hg : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W) {g : ℝ × U N} (hgE : g ∈ supportFamily K c)
    (hgp : affEval g p = 0) : normalDual A g ≠ 0 := by
  intro h0
  have hgnn : ∀ x ∈ K, 0 ≤ affEval g x := (isSupport_of_mem hgE).1
  have hgc : affEval g c = 1 := (isSupport_of_mem hgE).2.1
  have hgcrit := (crit_of_support (fun x hx => hgnn x (extremePoints_subset hx)) hgp).2
    m b A Ω f W hg
  have hs : ∀ x, x = A.symm ((A x).1, 0) + A.symm (0, (A x).2) := by
    intro x; rw [← map_add]; simp
  have hsplit := hs (c - p)
  have := affEval_sub g c p
  rw [hgc, hgp, hsplit, linEval_add, hgcrit, ← normalDual_apply, h0] at this
  norm_num at this

/-- **Condition (iii) at an exposed point.** -/
theorem condIII_of_exposed {N m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) {b : ℕ} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)}
    {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W) :
    CondIII f := by
  have hg1 : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W := IsGraphAt.mono hg (by norm_num)
  intro ν ν' hνν
  set μ := ν - ν' with hμ
  have hq : ∀ x, μ (secondDeriv f x x) = 0 := by
    intro x
    have h := congrArg (fun Q => star x ⬝ᵥ Q.mulVec x) hνν
    simp only [dot_pencilMat] at h
    rw [hμ, LinearMap.sub_apply, h, sub_self]
  have hnn : ∀ κ : Module.Dual ℝ (U b), (∀ x, κ (secondDeriv f x x) = 0) →
      ∀ x ∈ K, 0 ≤ affEval (normalFun A p κ) x := by
    intro κ hκ
    refine nonneg_of_psd hne hKc hcv hfull hc hM hm ha hEc hE hp hg (crit_normalFun hg1 κ) ?_
    rw [normalDual_normalFun, psd_iff_quad hg]
    intro x; rw [hκ]
  have h1 := hnn μ hq
  have h2 := hnn (-μ) (fun x => by rw [LinearMap.neg_apply, hq, neg_zero])
  have h0 : normalFun A p μ = 0 := eq_zero_of_full hfull fun x hx => by
    have a1 := h1 x hx
    have a2 := h2 x hx
    rw [affEval_normalFun] at a1 a2
    rw [affEval_normalFun]
    rw [LinearMap.neg_apply] at a2
    linarith
  have hμ0 : μ = 0 := by
    rw [← normalDual_normalFun A p μ, h0]
    exact LinearMap.ext fun k => by simp [normalDual_apply, linEval]
  exact sub_eq_zero.1 hμ0

/-- **Condition (ii) at an exposed point.** -/
theorem condII_of_exposed {N m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) {b : ℕ} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)}
    {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W) :
    CondII f := by
  have hg1 : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W := IsGraphAt.mono hg (by norm_num)
  have hIII := condIII_of_exposed hne hKc hcv hfull hc hM hm ha hEc hE hp hg
  -- the kernel statement for a nonzero vector
  have key : ∀ v : U m, v ≠ 0 →
      ∃ Q ∈ Set.range (pencilMat f), SingularPSD Q ∧ Q.mulVec v = 0 := by
    intro v hv
    obtain ⟨F, hFE, hFp, τ, x, hτ, hτ0, hx, hP⟩ := coalesce ha hEc hp.1 hg1 hv
    have hFh := coalesce_hess hg hτ hτ0 hx hP
    have hpsd : (pencilMat f (normalDual A F)).PosSemidef :=
      psd_of_nonneg hg (fun y hy => (isSupport_of_mem hFE).1 y (extremePoints_subset hy)) hFp
    have hker : (pencilMat f (normalDual A F)).mulVec v = 0 := by
      rw [← hpsd.dotProduct_mulVec_zero_iff, dot_pencilMat, hFh]
    have hne0 : pencilMat f (normalDual A F) ≠ 0 := by
      intro h0
      have hz : pencilMat f (normalDual A F) = pencilMat f 0 := by
        rw [h0]; funext i j; simp [pencilMat]
      exact normalDual_ne_zero hg1 hFE hFp (hIII hz)
    exact ⟨_, ⟨_, rfl⟩, ⟨hne0, hpsd, v, hv, hker⟩, hker⟩
  intro v
  by_cases hv : v = 0
  · obtain ⟨Q, hQ, hQs, -⟩ := key (Pi.single ⟨0, hm⟩ 1) (by
      intro h; have := congrFun h ⟨0, hm⟩; simp at this)
    exact ⟨Q, hQ, hQs, by rw [hv, Matrix.mulVec_zero]⟩
  · exact key v hv

end ProjectiveFaces.Variation
