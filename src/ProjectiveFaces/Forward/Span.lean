module

public import ProjectiveFaces.Variation.Boundary

/-!
# Open parts of the extreme set span the space

Under the hypotheses of Theorem 6.1 every nonempty relatively open subset of the extreme set `M`
affinely spans `ℝ^N`. An affine function vanishing on such a set vanishes near a point `p` of the
dense set of exposed points (`supportBoundary`); along a `C²` local graph at `p` it is then critical
with zero Hessian, so it is zero by the injectivity of `e ↦ e ∘ D²f(0)` (condition (iii) of
Proposition 6.3 at `p`).

This is the first sentence of the proof of Theorem 6.1.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Forward

open Set Filter ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.SupportData
  ProjectiveFaces.Graph ProjectiveFaces.Variation
open scoped _root_.Topology

variable {N : ℕ}

/-- A nonempty set whose affine span is proper lies in the zero set of a nonzero affine
function. -/
theorem exists_vanish {S : Set (U N)} (hS : S.Nonempty) (h : affineSpan ℝ S ≠ ⊤) :
    ∃ g : ℝ × U N, g ≠ 0 ∧ ∀ x ∈ S, affEval g x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hD : (affineSpan ℝ S).direction ≠ ⊤ := by
    intro hD
    exact h ((AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨x₀, mem_affineSpan ℝ hx₀⟩).1 hD)
  obtain ⟨ψ, hψ0, hψ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hD)
  refine ⟨ofCLM (LinearMap.toContinuousLinearMap ψ) x₀, ?_, fun x hx => ?_⟩
  · intro h0
    apply hψ0
    refine LinearMap.ext fun v => ?_
    have := linEval_ofCLM (LinearMap.toContinuousLinearMap ψ) x₀ v
    rw [h0] at this
    simp only [linEval, Prod.snd_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      LinearMap.coe_toContinuousLinearMap'] at this
    simp [this]
  · rw [affEval_ofCLM]
    have hmem : x -ᵥ x₀ ∈ (affineSpan ℝ S).direction :=
      AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hx) (mem_affineSpan ℝ hx₀)
    exact hψ hmem

/-- An affine function vanishing on the extreme set near a point `p` where condition (iii) holds
in some `C²` local graph is zero. -/
theorem eq_zero_of_local {M : Set (U N)} {p : U N} {m b : ℕ} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 M p A Ω f W)
    (hIII : CondIII f) {O : Set (U N)} (hO : IsOpen O) (hpO : p ∈ O) {g : ℝ × U N}
    (hgz : ∀ x ∈ O ∩ M, affEval g x = 0) : g = 0 := by
  have hpM : p ∈ M := by
    have := IsGraphAt.param_mem hg hg.2.1
    rw [graphParam_zero p A hg.2.2.2.1] at this
    exact this.1
  have hgp : affEval g p = 0 := hgz p ⟨hpO, hpM⟩
  have hcont : ContinuousAt (graphParam p A f) 0 :=
    (IsGraphAt.continuousOn_param hg).continuousAt (hg.1.mem_nhds hg.2.1)
  have hev : ∀ᶠ s in 𝓝 (0 : U m), affEval g (graphParam p A f s) = 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : U m), graphParam p A f s ∈ O :=
      hcont.eventually_mem (by rw [graphParam_zero p A hg.2.2.2.1]; exact hO.mem_nhds hpO)
    filter_upwards [h1, hg.1.mem_nhds hg.2.1] with s hs hsΩ
    exact hgz _ ⟨hs, (IsGraphAt.param_mem hg hsΩ).1⟩
  have hT : ∀ u, linEval g (A.symm (u, 0)) = 0 := fun u =>
    crit_of_min (by norm_num) hg hgp (hev.mono fun s hs => hs.ge) u
  set ν := normalDual A g with hν
  have hνf : ∀ᶠ s in 𝓝 (0 : U m), ν (f s) = 0 := by
    filter_upwards [hev] with s hs
    rwa [affEval_graphParam A f hgp, hT, zero_add] at hs
  let L : U b →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ν
  have hC : ContDiffAt ℝ 2 f 0 := IsGraphAt.contDiffAt hg hg.2.1
  have hzero : ∀ u v, ν (secondDeriv f u v) = 0 := by
    intro u v
    have h := secondDeriv_clm_comp hC L u v
    have hfe : (fun y => L (f y)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hνf] with s hs; simpa [L] using hs
    have h2 : fderiv ℝ (fderiv ℝ (fun y => L (f y))) 0 =
        fderiv ℝ (fderiv ℝ (fun _ : U m => (0 : ℝ))) 0 := hfe.fderiv.fderiv_eq
    rw [h2] at h
    simp at h
    simpa [L, secondDeriv] using h.symm
  have hpen : pencilMat f ν = pencilMat f 0 := by
    ext i j; simp [pencilMat, hzero]
  have hν0 : ν = 0 := hIII hpen
  refine affEval_ext fun x => ?_
  rw [affEval_of_crit hgp hT x, ← hν, hν0]
  simp [affEval]

/-- **Open parts span.** Under the hypotheses of Theorem 6.1, every nonempty relatively open
subset of the extreme set affinely spans `ℝ^N`. -/
theorem span_of_open {m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hMc : IsCompact (K.extremePoints ℝ)) (hMconn : IsConnected (K.extremePoints ℝ))
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {O : Set (U N)} (hO : IsOpen O) (hOne : (O ∩ K.extremePoints ℝ).Nonempty) :
    affineSpan ℝ (O ∩ K.extremePoints ℝ) = ⊤ := by
  have hSB := supportBoundary hne hKc hcv hfull hc hMc hMconn hM hm ha hEc hE
  by_contra htop
  obtain ⟨g, hg0, hgz⟩ := exists_vanish hOne htop
  obtain ⟨p, hpO, hpU⟩ := hSB.2.1 O hO hOne
  obtain ⟨b, f, A, Ω, W, hg⟩ := hM p hpU.1
  obtain ⟨d, -, -, -, -, hall⟩ := hSB.2.2 p hpU
  exact hg0 (eq_zero_of_local hg (hall b A Ω f W hg).2.2.1 hO hpO hgz)

end ProjectiveFaces.Forward
