module

public import ProjectiveFaces.Graph.Chart
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Chart independence of the second-derivative conditions

Under a change of local graph chart the second derivative transforms by
`D²f'(0)(u, v) = S (D²f(0)(P⁻¹ u, P⁻¹ v))` (`ProjectiveFaces.Graph.graphChange`). Hence every
Hessian `e ∘ D²f'(0)` is congruent, by the matrix `Q` of `P⁻¹`, to the Hessian `(e ∘ S) ∘ D²f(0)`,
and the first normal space of `f'` is the image under `S` of that of `f`. Congruence by an
invertible matrix preserves positive semidefiniteness, nonzero-ness and kernel dimension
(Sylvester's law of inertia, in the weak form needed here), so the conditions (i), (ii), (iii),
the dimension of the first normal space and the type of the second fundamental form are the same
in all local graphs at a point (`chartIndependent`).
-/

@[expose] public section

namespace ProjectiveFaces.Jet

open ProjectiveFacesTargets ProjectiveFaces.Graph Matrix

variable {m b : ℕ}

/-! ### Congruence of real matrices -/

section Congruence

variable {Q R N : Matrix (Fin m) (Fin m) ℝ}

/-- Congruence by an invertible matrix preserves "nonzero, positive semidefinite, singular". -/
theorem singularPSD_congr_of (hQR : Q * R = 1) (_hRQ : R * Q = 1) (h : SingularPSD N) :
    SingularPSD (Qᴴ * N * Q) := by
  obtain ⟨hne, hpsd, v, hv, hNv⟩ := h
  refine ⟨?_, hpsd.conjTranspose_mul_mul_same Q, R *ᵥ v, ?_, ?_⟩
  · intro h0
    apply hne
    have : Rᴴ * (Qᴴ * N * Q) * R = N := by
      calc Rᴴ * (Qᴴ * N * Q) * R = (Q * R)ᴴ * N * (Q * R) := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = N := by simp [hQR]
    rw [← this, h0]; simp
  · intro h0
    apply hv
    have : Q *ᵥ (R *ᵥ v) = v := by rw [mulVec_mulVec, hQR, one_mulVec]
    rw [← this, h0, mulVec_zero]
  · have hv' : Q *ᵥ (R *ᵥ v) = v := by rw [mulVec_mulVec, hQR, one_mulVec]
    calc (Qᴴ * N * Q) *ᵥ (R *ᵥ v) = Qᴴ *ᵥ (N *ᵥ (Q *ᵥ (R *ᵥ v))) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hv', hNv, mulVec_zero]

theorem singularPSD_congr_iff (hQR : Q * R = 1) (hRQ : R * Q = 1) :
    SingularPSD (Qᴴ * N * Q) ↔ SingularPSD N := by
  refine ⟨fun h => ?_, singularPSD_congr_of hQR hRQ⟩
  have := singularPSD_congr_of (N := Qᴴ * N * Q) hRQ hQR h
  have e : Rᴴ * (Qᴴ * N * Q) * R = N := by
    calc Rᴴ * (Qᴴ * N * Q) * R = (Q * R)ᴴ * N * (Q * R) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = N := by simp [hQR]
  rwa [e] at this

theorem mulVec_congr_eq_zero_iff (hQR : Q * R = 1) (_hRQ : R * Q = 1) (v : Fin m → ℝ) :
    (Qᴴ * N * Q) *ᵥ v = 0 ↔ N *ᵥ (Q *ᵥ v) = 0 := by
  have hQH : Rᴴ * Qᴴ = 1 := by rw [← conjTranspose_mul, hQR, conjTranspose_one]
  constructor
  · intro h
    have := congrArg (fun w => Rᴴ *ᵥ w) h
    simp only [mulVec_zero, mulVec_mulVec, ← Matrix.mul_assoc, hQH, Matrix.one_mul] at this
    rwa [← mulVec_mulVec] at this
  · intro h
    rw [← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_zero]

/-- The linear equivalence of `ℝ^m` given by an invertible matrix. -/
def matEquiv (hQR : Q * R = 1) (hRQ : R * Q = 1) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  LinearEquiv.ofLinearMap Q.mulVecLin R.mulVecLin
    (LinearMap.ext fun v => by simp [mulVec_mulVec, hQR])
    (LinearMap.ext fun v => by simp [mulVec_mulVec, hRQ])

theorem finrank_ker_congr (hQR : Q * R = 1) (hRQ : R * Q = 1) :
    Module.finrank ℝ (LinearMap.ker (Qᴴ * N * Q).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker N.mulVecLin) := by
  have hker : LinearMap.ker (Qᴴ * N * Q).mulVecLin =
      (LinearMap.ker N.mulVecLin).comap (matEquiv hQR hRQ : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
    ext v
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_comap]
    rw [mulVec_congr_eq_zero_iff hQR hRQ]
    rfl
  rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

end Congruence

/-! ### Hessians under a change of chart -/

/-- Expansion of a bilinear map on `ℝ^m` in the standard basis. -/
theorem bilin_expand (B : U m →L[ℝ] U m →L[ℝ] U b) (u v : U m) :
    B u v = ∑ k, ∑ l, (u k * v l) • B (Pi.single k 1) (Pi.single l 1) := by
  have hs : ∀ w : U m, w = ∑ k, w k • (Pi.single k 1 : U m) := fun w => by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hs u, hs v]
  simp [map_sum, Finset.smul_sum, smul_smul, mul_comm]
  exact Finset.sum_comm

variable {f f' : U m → U b}

/-- The matrix of `P⁻¹`. -/
def chartMat (P : U m ≃L[ℝ] U m) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix' (P.symm : U m →ₗ[ℝ] U m)

/-- The matrix of `P`. -/
def chartMatInv (P : U m ≃L[ℝ] U m) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix' (P : U m →ₗ[ℝ] U m)

theorem chartMat_mul (P : U m ≃L[ℝ] U m) : chartMat P * chartMatInv P = 1 := by
  rw [chartMat, chartMatInv, ← LinearMap.toMatrix'_comp]
  have : (P.symm : U m →ₗ[ℝ] U m) ∘ₗ (P : U m →ₗ[ℝ] U m) = LinearMap.id := by
    ext1 v; simp
  rw [this, LinearMap.toMatrix'_id]

theorem chartMatInv_mul (P : U m ≃L[ℝ] U m) : chartMatInv P * chartMat P = 1 := by
  rw [chartMat, chartMatInv, ← LinearMap.toMatrix'_comp]
  have : (P : U m →ₗ[ℝ] U m) ∘ₗ (P.symm : U m →ₗ[ℝ] U m) = LinearMap.id := by
    ext1 v; simp
  rw [this, LinearMap.toMatrix'_id]

theorem chartMat_mulVec (P : U m ≃L[ℝ] U m) (v : U m) : chartMat P *ᵥ v = P.symm v := by
  rw [chartMat, LinearMap.toMatrix'_mulVec]; rfl

/-- Under the change of chart every Hessian of `f'` is congruent to a Hessian of `f`. -/
theorem pencilMat_change {P : U m ≃L[ℝ] U m} {S : U b ≃L[ℝ] U b}
    (H : ∀ u v, secondDeriv f' u v = S (secondDeriv f (P.symm u) (P.symm v)))
    (e : Module.Dual ℝ (U b)) :
    pencilMat f' e =
      (chartMat P)ᴴ * pencilMat f (e ∘ₗ (S : U b →ₗ[ℝ] U b)) * chartMat P := by
  ext i j
  simp only [pencilMat, H, Matrix.mul_apply, conjTranspose_apply, star_trivial, chartMat,
    LinearMap.toMatrix'_apply, LinearMap.coe_comp, Function.comp_apply]
  rw [bilin_expand (secondDeriv f)]
  simp only [map_sum, map_smul, smul_eq_mul, LinearEquiv.coe_coe]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact mul_right_comm _ _ _

/-- The first normal space of `f'` is the image under `S` of that of `f`. -/
theorem firstNormal_change {P : U m ≃L[ℝ] U m} {S : U b ≃L[ℝ] U b}
    (H : ∀ u v, secondDeriv f' u v = S (secondDeriv f (P.symm u) (P.symm v))) :
    firstNormal f' = (firstNormal f).map (S : U b →ₗ[ℝ] U b) := by
  rw [firstNormal, firstNormal, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨uv, rfl⟩
    exact ⟨_, ⟨(P.symm uv.1, P.symm uv.2), rfl⟩, by simp [H]⟩
  · rintro ⟨_, ⟨uv, rfl⟩, rfl⟩
    exact ⟨(P uv.1, P uv.2), by simp [H]⟩

/-! ### Transfer of the conditions along one change of chart -/

theorem dual_comp_symm (S : U b ≃L[ℝ] U b) (e : Module.Dual ℝ (U b)) :
    (e ∘ₗ (S.symm : U b →ₗ[ℝ] U b)) ∘ₗ (S : U b →ₗ[ℝ] U b) = e :=
  LinearMap.ext fun y => by simp


section Transfer

variable {P : U m ≃L[ℝ] U m} {S : U b ≃L[ℝ] U b}
  (H : ∀ u v, secondDeriv f' u v = S (secondDeriv f (P.symm u) (P.symm v)))
include H

theorem condI_of_change {k : ℕ} (h : CondI f k) : CondI f' k := by
  rintro _ ⟨e, rfl⟩ hs
  rw [pencilMat_change H] at hs ⊢
  rw [singularPSD_congr_iff (chartMat_mul P) (chartMatInv_mul P)] at hs
  rw [finrank_ker_congr (chartMat_mul P) (chartMatInv_mul P)]
  exact h _ ⟨_, rfl⟩ hs

theorem condII_of_change (h : CondII f) : CondII f' := by
  intro v
  obtain ⟨_, ⟨e₀, rfl⟩, hs, hv⟩ := h (chartMat P *ᵥ v)
  refine ⟨_, ⟨e₀ ∘ₗ (S.symm : U b →ₗ[ℝ] U b), rfl⟩, ?_, ?_⟩
  · rw [pencilMat_change H, dual_comp_symm S,
      singularPSD_congr_iff (chartMat_mul P) (chartMatInv_mul P)]
    exact hs
  · rw [pencilMat_change H, dual_comp_symm S,
      mulVec_congr_eq_zero_iff (chartMat_mul P) (chartMatInv_mul P)]
    exact hv

theorem condIII_of_change (h : CondIII f) : CondIII f' := by
  intro e₁ e₂ he
  rw [pencilMat_change H, pencilMat_change H] at he
  have hN : pencilMat f (e₁ ∘ₗ (S : U b →ₗ[ℝ] U b)) = pencilMat f (e₂ ∘ₗ (S : U b →ₗ[ℝ] U b)) := by
    have := congrArg (fun Z => (chartMatInv P)ᴴ * Z * chartMatInv P) he
    have e : ∀ N : Matrix (Fin m) (Fin m) ℝ,
        (chartMatInv P)ᴴ * ((chartMat P)ᴴ * N * chartMat P) * chartMatInv P = N := by
      intro N
      calc (chartMatInv P)ᴴ * ((chartMat P)ᴴ * N * chartMat P) * chartMatInv P
          = (chartMat P * chartMatInv P)ᴴ * N * (chartMat P * chartMatInv P) := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = N := by simp [chartMat_mul]
    simpa only [e] using this
  have := h hN
  refine LinearMap.ext fun y => ?_
  have := LinearMap.congr_fun this (S.symm y)
  simpa using this

theorem finrank_firstNormal_change :
    Module.finrank ℝ (firstNormal f') = Module.finrank ℝ (firstNormal f) := by
  rw [firstNormal_change H]
  exact LinearEquiv.finrank_map_eq S.toLinearEquiv _

end Transfer

/-! ### The type of the second fundamental form in a given graph -/

/-- The second fundamental form of the graph `f` has type `D` (of real dimension `d`) on the first
normal space: this is the body of `ProjectiveFacesTargets.SecondFormType` for one fixed graph. -/
def FormTypeIn (f : U m → U b) (d : ℕ) : Prop :=
  ∃ (σ : U m →ₗ[ℝ] (Fin 2 → Coef)) (χ : Mat 2 →ₗ[ℝ] U b),
    Function.Injective σ ∧ Set.range σ = Col 2 d ∧ Set.InjOn χ (Herm 2 d) ∧
    χ '' Herm 2 d = firstNormal f ∧ ∀ s, χ (Jmap (σ s)) = secondDeriv f s s

theorem secondFormType_iff {N : ℕ} (M : Set (U N)) (p : U N) (d : ℕ) :
    SecondFormType M p d ↔ ∃ (m b : ℕ) (f : U m → U b), GraphAt 2 M p m b f ∧ FormTypeIn f d :=
  Iff.rfl

theorem formTypeIn_of_change {P : U m ≃L[ℝ] U m} {S : U b ≃L[ℝ] U b}
    (H : ∀ u v, secondDeriv f' u v = S (secondDeriv f (P.symm u) (P.symm v))) {d : ℕ}
    (h : FormTypeIn f d) : FormTypeIn f' d := by
  obtain ⟨σ, χ, hσ, hrange, hχ, himage, hJ⟩ := h
  refine ⟨σ ∘ₗ (P.symm : U m →ₗ[ℝ] U m), (S : U b →ₗ[ℝ] U b) ∘ₗ χ, ?_, ?_, ?_, ?_, ?_⟩
  · exact hσ.comp P.symm.injective
  · rw [LinearMap.coe_comp]
    exact (Function.Surjective.range_comp (fun y => ⟨P y, by simp⟩) _).trans hrange
  · exact S.injective.comp_injOn hχ
  · rw [LinearMap.coe_comp, Set.image_comp, himage, firstNormal_change H, Submodule.map_coe]
  · intro s
    simp [hJ, H]

/-! ### Chart independence -/

/-- **Chart independence of the second-derivative conditions.** For two `C^j` (`j ≥ 2`) local
graphs of the same set at the same point, the numbers of coordinates agree, and the conditions
(i) (for each `k`), (ii), (iii), the dimension of the first normal space and the type of the
second fundamental form hold in one graph exactly when they hold in the other. -/
theorem chartIndependent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : WithTop ℕ∞} (hj : 2 ≤ j) {M : Set X} {p : X} {m b m' b' : ℕ} {f : U m → U b}
    {f' : U m' → U b'} (hf : GraphAt j M p m b f) (hf' : GraphAt j M p m' b' f') :
    m = m' ∧ b = b' ∧ (∀ k, CondI f k ↔ CondI f' k) ∧ (CondII f ↔ CondII f') ∧
      (CondIII f ↔ CondIII f') ∧
      Module.finrank ℝ (firstNormal f) = Module.finrank ℝ (firstNormal f') ∧
      ∀ d, FormTypeIn f d ↔ FormTypeIn f' d := by
  obtain ⟨rfl, rfl⟩ := graphDimEq hf hf'
  obtain ⟨P, S, -, -, -, -, -, H⟩ := graphChange hj hf hf'
  obtain ⟨P', S', -, -, -, -, -, H'⟩ := graphChange hj hf' hf
  exact ⟨rfl, rfl, fun k => ⟨condI_of_change H, condI_of_change H'⟩,
    ⟨condII_of_change H, condII_of_change H'⟩, ⟨condIII_of_change H, condIII_of_change H'⟩,
    (finrank_firstNormal_change H).symm,
    fun d => ⟨formTypeIn_of_change H, formTypeIn_of_change H'⟩⟩

/-- If the second fundamental form at `p` has type `D` in some local graph, it has type `D` in
every `C^j` (`j ≥ 2`) local graph at `p`. -/
theorem formTypeIn_of_secondFormType {N : ℕ} {M : Set (U N)} {p : U N} {d : ℕ}
    (h : SecondFormType M p d) {j : WithTop ℕ∞} (hj : 2 ≤ j) {m b : ℕ} {f : U m → U b}
    (hf : GraphAt j M p m b f) : FormTypeIn f d := by
  obtain ⟨m₀, b₀, f₀, h₀, ht⟩ := h
  exact ((chartIndependent le_rfl h₀ (GraphAt.mono hf hj)).2.2.2.2.2.2 d).mp ht

end ProjectiveFaces.Jet
