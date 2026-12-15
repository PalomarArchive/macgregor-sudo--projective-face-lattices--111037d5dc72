module

public import ProjectiveFaces.Variation.Move

/-!
# The Hessian criterion (proof of Lemma 6.6, "Consequently, for `b ∈ 𝓕_p` ...")

At an exposed point `p`, under the hypotheses of Theorem 6.1:

* `boundary_not_posDef`: a support in `E` vanishing at `p` does not have a positive definite
  Hessian at `p`. Otherwise every functional vanishing at `c`, `p` and a second zero `q` would be
  tangent to `E` (`variation`), giving `N ≤ dim E + 2`, against `dim E + 3 ≤ N`
  (`dim_add_three_le`).
* `nonneg_of_posDef`, `nonneg_of_psd`: a functional critical at `p` with positive (semi)definite
  Hessian is nonnegative on `K`. Along the segment from the exposing support `h` to it, the first
  functional that fails to stay nonnegative would be a positive multiple of a support with a positive
  definite Hessian, either with the single zero `p` (then nearby functionals remain supports, by
  `singleZeroOpen`) or in `E` (excluded by `boundary_not_posDef`).
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter Asymptotics ProjectiveFacesTargets ProjectiveFaces.SupportBase
  ProjectiveFaces.SupportData ProjectiveFaces.Graph ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

theorem linEval_add_left (e e' : ℝ × U N) (v : U N) :
    linEval (e + e') v = linEval e v + linEval e' v := by
  simp [linEval, add_mul, Finset.sum_add_distrib]

theorem normalDual_add {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (e e' : ℝ × U N) (k : U b) :
    normalDual A (e + e') k = normalDual A e k + normalDual A e' k := by
  simp only [normalDual_apply, linEval_add_left]

theorem normalDual_smul {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (t : ℝ) (e : ℝ × U N) (k : U b) :
    normalDual A (t • e) k = t * normalDual A e k := by
  simp only [normalDual_apply, linEval_smul_left]

/-- The Hessian matrix of a `C²` local graph is symmetric. -/
theorem pencil_herm {M : Set (U N)} {p : U N} {m b : ℕ} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 M p A Ω f W)
    (ν : Module.Dual ℝ (U b)) : (pencilMat f ν).IsHermitian := by
  have hsym : IsSymmSndFDerivAt ℝ f 0 :=
    (hg.2.2.1.contDiffAt (hg.1.mem_nhds hg.2.1)).isSymmSndFDerivAt (by simp)
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [pencilMat, star_trivial, secondDeriv]
  rw [hsym]

theorem posDef_iff_quad {M : Set (U N)} {p : U N} {m b : ℕ} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 M p A Ω f W)
    (ν : Module.Dual ℝ (U b)) :
    (pencilMat f ν).PosDef ↔ ∀ x : U m, x ≠ 0 → 0 < ν (secondDeriv f x x) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp only [dot_pencilMat]
  exact ⟨fun h => h.2, fun h => ⟨pencil_herm hg ν, h⟩⟩

theorem psd_iff_quad {M : Set (U N)} {p : U N} {m b : ℕ} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 M p A Ω f W)
    (ν : Module.Dual ℝ (U b)) :
    (pencilMat f ν).PosSemidef ↔ ∀ x : U m, 0 ≤ ν (secondDeriv f x x) := by
  constructor
  · intro h x; rw [← dot_pencilMat]; exact h.dotProduct_mulVec_nonneg x
  · intro h
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (pencil_herm hg ν) fun x => by
      rw [dot_pencilMat]; exact h x

/-- The bilinear form `(v, u) ↦ A_g(v, u)` as a map into the dual. -/
noncomputable def hessMap {m b : ℕ} (f : U m → U b) (ν : Module.Dual ℝ (U b)) :
    U m →ₗ[ℝ] Module.Dual ℝ (U m) where
  toFun v := ν ∘ₗ ((secondDeriv f v : U m →L[ℝ] U b) : U m →ₗ[ℝ] U b)
  map_add' v w := LinearMap.ext fun u => by
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, map_add,
      add_apply, LinearMap.add_apply]
  map_smul' t v := LinearMap.ext fun u => by
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, map_smul,
      smul_apply, LinearMap.smul_apply, RingHom.id_apply]

theorem hessMap_apply {m b : ℕ} (f : U m → U b) (ν : Module.Dual ℝ (U b)) (v u : U m) :
    hessMap f ν v u = ν (secondDeriv f v u) := rfl

/-- A positive definite Hessian solves `A_g(v, ·) = ψ` for every linear `ψ`. -/
theorem exists_hess_solution {M : Set (U N)} {p : U N} {m b : ℕ} {A : U N ≃L[ℝ] U m × U b}
    {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 M p A Ω f W)
    {ν : Module.Dual ℝ (U b)} (hpd : (pencilMat f ν).PosDef) (ψ : Module.Dual ℝ (U m)) :
    ∃ v : U m, ∀ u, ν (secondDeriv f v u) = ψ u := by
  have hinj : Function.Injective (hessMap f ν) := by
    intro v w hvw
    by_contra hne
    have h0 : hessMap f ν (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have h1 := (posDef_iff_quad hg ν).1 hpd (v - w) (sub_ne_zero.2 hne)
    have h2 := congrArg (fun φ : Module.Dual ℝ (U m) => φ (v - w)) h0
    simp only [hessMap_apply, LinearMap.zero_apply] at h2
    linarith
  have hdim : Module.finrank ℝ (U m) = Module.finrank ℝ (Module.Dual ℝ (U m)) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := U m)).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  obtain ⟨v, hv⟩ := hsurj ψ
  exact ⟨v, fun u => by rw [← hv, hessMap_apply]⟩

/-- **Boundary supports have singular Hessians** (proof of Lemma 6.6: `rank A_e ≤ m − 1` on
`bd D_p`). -/
theorem boundary_not_posDef {N m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) {b : ℕ} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)}
    {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W)
    {g : ℝ × U N} (hgE : g ∈ supportFamily K c) (hgp : affEval g p = 0) :
    ¬ (pencilMat f (normalDual A g)).PosDef := by
  intro hpd
  have hup := dim_add_three_le ha hEc hE hp (IsGraphAt.mono hg (by norm_num)) hm
  obtain ⟨q, hqM, hqp, hgq⟩ := exists_other_zero hgE p
  obtain ⟨-, h, hh, hz, -⟩ := id hp
  have hhp : affEval h p = 0 := by
    have : p ∈ zeros K h := by rw [hz]; rfl
    exact this.2
  have hlow := le_dim_add_two hE hgE hgp hgq hh.2.1 hhp
    (ne_of_gt (exposing_pos hh hz hqM hqp)) fun φ hφc hφp hφq => by
      let ψ : Module.Dual ℝ (U m) :=
        -((linForm φ) ∘ₗ (((A.symm : U m × U b →L[ℝ] U N) : U m × U b →ₗ[ℝ] U N) ∘ₗ
          LinearMap.inl ℝ (U m) (U b)))
      obtain ⟨v, hv⟩ := exists_hess_solution hg hpd ψ
      obtain ⟨ε, hε, hlim⟩ := variation hne hKc hcv hfull hc hM hEc hE hp hg hgE hgp
        hqM hqp hgq hφc hφp hφq (v := v) fun u => by
          rw [hv u]; simp [ψ]
      refine ⟨ε, hε.mono fun t ht => ht.1, ?_⟩
      have := hlim.add (tendsto_const_nhds (x := φ))
      rw [zero_add] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ ht0, one_smul, sub_add_cancel]
  omega

end ProjectiveFaces.Variation
