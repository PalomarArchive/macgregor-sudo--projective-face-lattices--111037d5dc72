module

public import ProjectiveFaces.Clifford.Matrix

/-!
# The first normal space of a pencil of type `J`

A pencil usually arrives as the image of a dual space: a quadratic map `q : ℝ^m → W` into a
finite-dimensional real space (for a local graph, `q(s) = D²f(0)(s, s)` with values in the
normal space) and the forms `v ↦ e(q v)`, `e ∈ W*`, written as symmetric matrices `Φ e`. If the
values of `q` span `W` (so `W` is the first normal space) and the pencil `Φ(W*)` satisfies (i)
and (ii) of Proposition 6.3, then in suitable coordinates `q` is `J`: there are linear
isomorphisms `σ : ℝ^m ≃ D²` and `χ : Herm₂(D) ≃ W` with `q(v) = χ(J(σ v))` (`firstNormalType`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Clifford

open Module ProjectiveFaces.Kernels ProjectiveFaces.SpinBasic CompositionAlgebra Matrix
open ProjectiveFacesTargets (U SingularPSD)
open scoped InnerProductSpace Quaternion

/-- The trace pairing as a bilinear form. -/
def hpairB (C : Type*) [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
    [SMulCommClass ℝ C C] [CompositionAlgebra C] : Herm2 C →ₗ[ℝ] Herm2 C →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ hpair
    (fun a b n => by
      simp only [hpair, ip, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun c a n => by
      simp only [hpair, ip, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      ring)
    (fun a n n' => by
      simp only [hpair, ip, Prod.fst_add, Prod.snd_add, map_add]
      ring)
    (fun c a n => by
      simp only [hpair, ip, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      ring)

/-- The trace pairing is nondegenerate. -/
theorem hpair_nondegenerate {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
    [SMulCommClass ℝ C C] [CompositionAlgebra C] {n : Herm2 C}
    (h : ∀ g : Herm2 C, hpair g n = 0) : n = 0 := by
  obtain ⟨a, b, z⟩ := n
  have hz0 : ∀ w : C, ip (0 : C) w = 0 := fun w => by simp [ip]
  have h1 := h (1, 0, 0)
  have h2 := h (0, 1, 0)
  have h3 := h (0, 0, z)
  simp only [hpair, hz0] at h1 h2 h3
  have ha : a = 0 := by linarith
  have hb : b = 0 := by linarith
  have hz : z = 0 := by rw [← nf_eq_zero_iff, nf_eq_ip]; linarith
  simp [ha, hb, hz]

variable {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- **First normal type (Proposition 6.3).** Let `q : ℝ^m → W` be a map into a
finite-dimensional real space whose values span `W`, and `Φ : W* → Sym_m(ℝ)` linear with
`vᵀ Φ(e) v = e(q v)`. If the pencil `Φ(W*)` satisfies (i) (every nonzero singular positive
semidefinite member has a kernel of dimension `k`) and (ii) (these kernels cover `ℝ^m`), then
`m = 2k`, `k ∈ {1, 2, 4, 8}`, `dim W = dim Φ(W*) = k + 2`, and for `D = ℝ, ℂ, ℍ, 𝕆` of real
dimension `k` there are linear isomorphisms `σ : ℝ^m ≃ D²` and `χ : Herm₂(D) ≃ W` with
`q(v) = χ(J(σ v))` for all `v`. For a local graph, `q(s) = D²f(0)(s, s)`. -/
theorem firstNormalType (q : U m → W) (Φ : Module.Dual ℝ W →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)
    (hsym : ∀ e, (Φ e).IsHermitian) (hΦ : ∀ e v, v ⬝ᵥ (Φ e *ᵥ v) = e (q v))
    (hspan : Submodule.span ℝ (Set.range q) = ⊤) {k : ℕ}
    (hi : ∀ Q ∈ LinearMap.range Φ, SingularPSD Q → finrank ℝ (LinearMap.ker Q.mulVecLin) = k)
    (hii : ∀ v : U m, ∃ Q ∈ LinearMap.range Φ, SingularPSD Q ∧ Q *ᵥ v = 0) :
    m = 2 * k ∧ (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) ∧ finrank ℝ W = k + 2 ∧
      finrank ℝ (LinearMap.range Φ) = k + 2 ∧
      ((∃ (σ : U m ≃ₗ[ℝ] ℝ × ℝ) (χ : Herm2 ℝ ≃ₗ[ℝ] W), ∀ v, q v = χ (J (σ v))) ∨
        (∃ (σ : U m ≃ₗ[ℝ] ℂ × ℂ) (χ : Herm2 ℂ ≃ₗ[ℝ] W), ∀ v, q v = χ (J (σ v))) ∨
        (∃ (σ : U m ≃ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ]) (χ : Herm2 ℍ[ℝ] ≃ₗ[ℝ] W), ∀ v, q v = χ (J (σ v))) ∨
        (∃ (σ : U m ≃ₗ[ℝ] Octonion × Octonion) (χ : Herm2 Octonion ≃ₗ[ℝ] W),
          ∀ v, q v = χ (J (σ v)))) := by
  have hsymL : ∀ A ∈ LinearMap.range Φ, A.IsHermitian := by
    rintro _ ⟨e, rfl⟩; exact hsym e
  obtain ⟨hm, hk, hdim, hcases⟩ := pencilCoreMatrix (LinearMap.range Φ) hsymL hi hii
  -- `Φ` is injective because the values of `q` span `W`
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro e he
    have hq : ∀ v, e (q v) = 0 := by
      intro v; rw [← hΦ, LinearMap.mem_ker.mp he]; simp
    have : Submodule.span ℝ (Set.range q) ≤ LinearMap.ker e := by
      rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩; exact hq v
    rw [hspan] at this
    ext w
    exact this Submodule.mem_top
  set Φ' : Module.Dual ℝ W ≃ₗ[ℝ] LinearMap.range Φ := LinearEquiv.ofInjective Φ hinj
  have hdimW : finrank ℝ W = k + 2 := by
    rw [← Subspace.dual_finrank_eq, Φ'.finrank_eq, hdim]
  refine ⟨hm, hk, hdimW, hdim, ?_⟩
  have finish : ∀ {C : Type} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
      [SMulCommClass ℝ C C] [CompositionAlgebra C],
      (∃ (σ : U m ≃ₗ[ℝ] C × C) (Λ : Herm2 C ≃ₗ[ℝ] LinearMap.range Φ),
        ∀ h v, v ⬝ᵥ ((Λ h : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) = hpair h (J (σ v))) →
      ∃ (σ : U m ≃ₗ[ℝ] C × C) (χ : Herm2 C ≃ₗ[ℝ] W), ∀ v, q v = χ (J (σ v)) := by
    intro C _ _ _ _ _ ⟨σ, Λ, hΛ⟩
    set θ : Module.Dual ℝ W ≃ₗ[ℝ] Herm2 C := Φ'.trans Λ.symm
    set χL : Herm2 C →ₗ[ℝ] W := (Module.evalEquiv ℝ W).symm.toLinearMap ∘ₗ
      θ.toLinearMap.dualMap ∘ₗ (hpairB C).flip
    have hχ : ∀ (e : Module.Dual ℝ W) n, e (χL n) = hpair (θ e) n := by
      intro e n
      simp [χL, hpairB]
    have hχinj : Function.Injective χL := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro n hn
      apply hpair_nondegenerate
      intro g
      have := hχ (θ.symm g) n
      rw [LinearMap.mem_ker.mp hn, map_zero, LinearEquiv.apply_symm_apply] at this
      exact this.symm
    have : FiniteDimensional ℝ C := by
      have hfin : FiniteDimensional ℝ (Herm2 C) := θ.finiteDimensional
      exact Module.Finite.of_injective (LinearMap.inr ℝ ℝ (ℝ × C) ∘ₗ LinearMap.inr ℝ ℝ C)
        (LinearMap.inr_injective.comp LinearMap.inr_injective)
    have hχsurj : Function.Surjective χL := by
      rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
      rw [← θ.finrank_eq, Subspace.dual_finrank_eq]
    have hbij : Function.Bijective χL := ⟨hχinj, hχsurj⟩
    refine ⟨σ, LinearEquiv.ofBijective χL hbij, fun v => ?_⟩
    change q v = χL (J (σ v))
    apply (Module.evalEquiv ℝ W).injective
    ext e
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply]
    rw [hχ, ← hΦ, ← hΛ]
    congr 3
    simp [θ, Φ']
  rcases hcases with h | h | h | h
  · exact Or.inl (finish h)
  · exact Or.inr (Or.inl (finish h))
  · exact Or.inr (Or.inr (Or.inl (finish h)))
  · exact Or.inr (Or.inr (Or.inr (finish h)))

end ProjectiveFaces.Clifford
