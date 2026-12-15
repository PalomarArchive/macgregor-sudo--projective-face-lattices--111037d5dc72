module

public import ProjectiveFaces.PerturbedVeronese.Poly
public import ProjectiveFaces.PerturbedVeronese.Charts
public import ProjectiveFaces.Pencil

/-!
# Example 8.4: conditions (i)–(iii) with `k = 1` at every point

Let `f` be a `C²` local graph of `M_ε` at `p = Y(w)` and `e` a linear form on the normal space
with `e ∘ D²f(0) = 0`. Then `λ = e ∘ (normal coordinate)` satisfies `λ(x − p) = o(|x − p|²)` along
`M_ε` (`graph_littleO`); along the curves `τ ↦ Ŷ(w + τv)` this makes the quartic
`G(w + τv) = |w + τv|⁴ λ(Ŷ(w + τv) − p)` vanish to second order at `τ = 0` for every `v`, and
`alg_pencil` gives `λ = 0`, hence `e = 0`. This is (iii); with `m = 2`, `b = 3` the pencil is all of
`Sym₂`, which gives (i) with `k = 1` and (ii). Proposition 6.3 (`Pencil.pencilAtPoint`) then
gives the second fundamental form type `ℝ`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology
open Filter Asymptotics

namespace ProjectiveFaces.PerturbedVeronese

open ProjectiveFacesTargets ProjectiveFaces.PointwiseExamples ProjectiveFaces.Graph
    ProjectiveFaces.Jet

/-- Along a local graph, a normal linear form killing `D²f(0)` is `o(τ²)` along every curve in
`M` that leaves `p` at most linearly. -/
theorem graph_littleO {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {M : Set X} {p : X}
    {m b : ℕ} {A : X ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set X}
    (h : IsGraphAt 2 M p A Ω f W) (e : Module.Dual ℝ (U b))
    (he : ∀ s, e (secondDeriv f s s) = 0) {c : ℝ → X} (hcM : ∀ τ, c τ ∈ M)
    (hc : (fun τ => c τ - p) =O[𝓝 0] fun τ => τ) :
    (fun τ => e ((A (c τ - p)).2)) =o[𝓝 0] fun τ => τ ^ 2 := by
  have hT := graphTaylor (le_refl (2 : WithTop ℕ∞)) (⟨A, Ω, W, h⟩ : GraphAt 2 M p m b f)
  let ec : U b →L[ℝ] ℝ := LinearMap.toContinuousLinearMap e
  have hE : (fun s => e (f s)) =o[𝓝 0] fun s => ‖s‖ ^ 2 := by
    have := (ec.isBigO_comp _ (𝓝 (0 : U m))).trans_isLittleO hT
    refine this.congr_left fun s => ?_
    simp [ec, map_sub, map_smul, he s]
  let L : X →L[ℝ] U m := (ContinuousLinearMap.fst ℝ (U m) (U b)).comp (A : X →L[ℝ] U m × U b)
  have hcp : Tendsto (fun τ => c τ - p) (𝓝 0) (𝓝 0) := hc.trans_tendsto tendsto_id
  have hσ : Tendsto (fun τ => L (c τ - p)) (𝓝 0) (𝓝 0) := by
    have h := (L.continuous.tendsto 0).comp hcp
    rw [map_zero] at h
    exact h
  have h1 := hE.comp_tendsto hσ
  have h2 : (fun τ => ‖L (c τ - p)‖ ^ 2) =O[𝓝 0] fun τ : ℝ => τ ^ 2 :=
    ((L.isBigO_comp _ _).trans hc).norm_left.pow 2
  have h3 := h1.trans_isBigO h2
  obtain ⟨-, -, -, -, -, hW, hpW, hMW⟩ := h
  have hcW : ∀ᶠ τ in 𝓝 (0 : ℝ), c τ ∈ W := by
    have : Tendsto c (𝓝 0) (𝓝 p) := by
      have := hcp.add_const p
      simpa using this
    exact this (hW.mem_nhds hpW)
  refine h3.congr' ?_ EventuallyEq.rfl
  filter_upwards [hcW] with τ hτ
  have hmem : c τ ∈ M ∩ W := ⟨hcM τ, hτ⟩
  rw [hMW] at hmem
  obtain ⟨s, -, hs⟩ := hmem
  have hA : A (c τ - p) = (s, f s) := by rw [← hs]; simp
  show e (f (L (c τ - p))) = e ((A (c τ - p)).2)
  simp [L, hA]

theorem dual_expand {N : ℕ} (ℓ : U N →ₗ[ℝ] ℝ) (x : U N) :
    ℓ x = ∑ i, ℓ (Pi.single i 1) * x i := by
  conv_lhs => rw [pi_eq_sum_univ x]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]; congr 2; funext j; simp [Pi.single_apply, eq_comm]

/-- **(iii) at every point.** For `|ε| < 1/2`, every `C²` local graph of `M_ε` satisfies (iii). -/
theorem surf_condIII {ε : ℝ} (hε : |ε| < 1 / 2) {p : U 5} (hp : p ∈ surf ε) {m b : ℕ}
    {f : U m → U b} (hf : GraphAt 2 (surf ε) p m b f) : CondIII f := by
  obtain ⟨w, hw, rfl⟩ := hp
  rw [mem_unitSphere] at hw
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp [rr] at hw
  obtain ⟨A, Ω, W, h⟩ := hf
  show Function.Injective (pencilLin f)
  rw [injective_iff_map_eq_zero]
  intro e he
  have he' : pencilMat f e = 0 := he
  have hN := (pencilMat_eq_zero_iff f e).1 he'
  have hD : ∀ s, e (secondDeriv f s s) = 0 := fun s =>
    hN _ (Submodule.subset_span ⟨(s, s), rfl⟩)
  let ℓ : U 5 →ₗ[ℝ] ℝ :=
    e ∘ₗ (LinearMap.snd ℝ (U m) (U b)) ∘ₗ ((A : U 5 →L[ℝ] U m × U b) : U 5 →ₗ[ℝ] U m × U b)
  have hℓ : ∀ x, ℓ x = e ((A x).2) := fun x => rfl
  set μ : U 5 := fun i => ℓ (Pi.single i 1) with hμ
  set a0 : ℝ := -ℓ (ymap ε w) with ha0
  have haff : ∀ x, affEval (a0, μ) x = ℓ x - ℓ (ymap ε w) := by
    intro x; rw [dual_expand ℓ x]; simp [affEval, ha0, hμ]; ring
  have key : ∀ v : U 3, gpoly ε a0 μ w = 0 ∧ g1 ε a0 μ w v = 0 ∧ g2 ε a0 μ w v = 0 := by
    intro v
    set c : ℝ → U 5 := fun τ => yhat ε (w + τ • v) with hcdef
    have hc0 : c 0 = ymap ε w := by simp [hcdef, yhat_unit ε hw]
    have hd : DifferentiableAt ℝ c 0 := by
      have h1 : DifferentiableAt ℝ (yhat ε) (w + (0 : ℝ) • v) := by
        simpa using (contDiffAt_yhat ε (n := 1) hw0).differentiableAt one_ne_zero
      exact DifferentiableAt.comp (g := yhat ε) (f := fun τ : ℝ => w + τ • v) (0 : ℝ) h1
        (by fun_prop)
    have hcO : (fun τ => c τ - ymap ε w) =O[𝓝 0] fun τ => τ := by
      have := hd.hasFDerivAt.isBigO_sub
      simpa [hc0] using this
    have hO := graph_littleO h e hD (fun τ => yhat_mem ε _) hcO
    have hO' : (fun τ => affEval (a0, μ) (c τ)) =o[𝓝 0] fun τ => τ ^ 2 := by
      refine hO.congr_left fun τ => ?_
      rw [haff, ← hℓ, map_sub]
    have hr : (fun τ : ℝ => rr (w + τ • v) ^ 2) =O[𝓝 0] fun _ => (1 : ℝ) := by
      have : Continuous fun τ : ℝ => rr (w + τ • v) ^ 2 := by
        exact (contDiff_rr (n := 0)).continuous.comp (by fun_prop) |>.pow 2
      exact (this.tendsto 0).isBigO_one ℝ
    have hG := (hr.mul_isLittleO hO').congr_left (fun τ => (gpoly_eq ε a0 μ (w + τ • v)).symm)
    simp only [one_mul] at hG
    have hq := quartic_littleO (hG.congr_left fun τ => gpoly_line ε a0 μ w v τ)
    exact hq
  obtain ⟨-, hμ0⟩ := alg_pencil hw hε (key 0).1 (fun v => (key v).2.1) (fun v => (key v).2.2)
  have hℓ0 : ∀ x, ℓ x = 0 := fun x => by
    rw [dual_expand ℓ x]
    have : ∀ i, ℓ (Pi.single i 1) = 0 := fun i => congrFun hμ0 i
    simp [this]
  refine LinearMap.ext fun k => ?_
  have := hℓ0 (A.symm (0, k))
  rw [hℓ] at this
  simpa using this

end ProjectiveFaces.PerturbedVeronese
