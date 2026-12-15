module

public import ProjectiveFaces.SecondCentre.Centre
public import ProjectiveFaces.Minors.Main

/-!
# The three-by-three matrix of the second centre

Last part of the proof of the paper's Lemma 6.5 before the trace normalization. With linear
coordinates `(w, s, H)` on `V = ℝ × S × N`, `γ s = (x, y)` and `h H = [[H₁₁, z̄], [z, H₂₂]]`,
and a linear function `w'` on `V` with `w'(1, 0, 0) = 1`, the map
`Φ(w, s, H) = [[H, s], [s*, w']]` is a linear isomorphism of `V` onto `Herm₃(D)`
(`bigEquiv`). At points where `det H = 0`, `H₂₂ x = z̄ y`, `H₂₂ w' = |y|²` and `H₂₂ ≠ 0`,
`Φ = H₂₂ ξ ξ*` with `ξ = (z̄/H₂₂, 1, ȳ/H₂₂)`, the entry `(1, 3)` being `z̄ y / H₂₂ = x`; only
products of two elements of `D` occur. Hence `Φ` lies in the set `R₃(D)` of real multiples of
trace-one idempotents (`Minors.pivotDyad`). If every nonempty relatively open part of `P` spans
`V`, the points with `H₂₂ = 0` lie in a hyperplane and contain no such part, so by closedness of
`R₃(D)` (`Minors.rankConeClosed`) all of `Φ(P)` lies in `R₃(D)` (`bigMat_mem_rankOne`).

Reference: the paper's Lemma 2.7(ii) for the pivot dyads and the closedness of `R₃(D)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.SecondCentre

open CompositionAlgebra ProjectiveFaces.SpinBasic ProjectiveFaces.Quadric Filter Set
open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Minors
open scoped _root_.Topology

variable {S N : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]

/-- The matrix `[[H, s], [s*, w']]` with entries in `D`. -/
def matD (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C) (w' : (ℝ × S × N) →ₗ[ℝ] ℝ)
    (v : ℝ × S × N) : Matrix (Fin 3) (Fin 3) C :=
  !![(h v.2.2).1 • (1 : C), cstar (h v.2.2).2.2, (γ v.2.1).1;
    (h v.2.2).2.2, (h v.2.2).2.1 • (1 : C), (γ v.2.1).2;
    cstar (γ v.2.1).1, cstar (γ v.2.1).2, w' v • (1 : C)]

variable {d : ℕ}

/-- The linear map `Φ(w, s, H) = [[H, s], [s*, w']]` into matrices with coefficient entries. -/
def bigMat (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C)
    (w' : (ℝ × S × N) →ₗ[ℝ] ℝ) : (ℝ × S × N) →ₗ[ℝ] Mat 3 where
  toFun v := fun i j => e.toLin (matD γ h w' v i j)
  map_add' v v' := by
    funext i j
    change e.toLin (matD γ h w' (v + v') i j) =
      e.toLin (matD γ h w' v i j) + e.toLin (matD γ h w' v' i j)
    rw [← map_add]; congr 1
    fin_cases i <;> fin_cases j <;> simp [matD, cstar_add, add_smul]
  map_smul' r v := by
    funext i j
    change e.toLin (matD γ h w' (r • v) i j) = r • e.toLin (matD γ h w' v i j)
    rw [← map_smul]; congr 1
    fin_cases i <;> fin_cases j <;> simp [matD, cstar_smul, smul_smul]

theorem bigMat_apply (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C)
    (w' : (ℝ × S × N) →ₗ[ℝ] ℝ) (v : ℝ × S × N) (i j : Fin 3) :
    bigMat e γ h w' v i j = e.toLin (matD γ h w' v i j) := rfl

/-- A dyad of embedded entries is the embedding of the dyad in `D`. -/
theorem dyad_emb (e : CoefEmb C d) (ξ : Fin 3 → C) :
    dyad (fun i => e.toLin (ξ i)) = fun i j => e.toLin (ξ i * cstar (ξ j)) := by
  funext i j
  simp [dyad, ← e.map_cstar, ← e.map_mul]

/-- The signed dyad in `D`: if `|z|² = a b`, `z̄ y = b x`, `b W = |y|²` and `b ≠ 0`, then
`[[a, z̄, x], [z, b, y], [x̄, ȳ, W]] = b ξ ξ*` for `ξ = (z̄/b, 1, ȳ/b)`. Only products of two
elements occur. -/
theorem dyadD (a b W : ℝ) (z x y : C) (hdet : nf z = a * b) (hx : cstar z * y = b • x)
    (hw : b * W = nf y) (hb : b ≠ 0) (i j : Fin 3) :
    (!![a • (1 : C), cstar z, x; z, b • (1 : C), y; cstar x, cstar y, W • (1 : C)] : Matrix _ _ C)
      i j = b • (![b⁻¹ • cstar z, 1, b⁻¹ • cstar y] i * cstar (![b⁻¹ • cstar z, 1, b⁻¹ • cstar y] j)) := by
  have hy : cstar y * z = b • cstar x := by
    have := congrArg cstar hx
    rwa [cstar_mul, cstar_cstar, cstar_smul] at this
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.head_cons, Matrix.head_fin_const,
      Matrix.tail_cons, cstar_smul, cstar_cstar, cstar_one, mul_one, one_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, cstar_mul_self, hx, hy, hbb, one_smul]
  · rw [hdet]; congr 1; field_simp
  · field_simp; simp
  · field_simp; simp
  · rw [← hw]; congr 1; field_simp

/-- The signed dyad for `Φ`: where `det H = 0`, `H₂₂ x = z̄ y`, `H₂₂ w' = |y|²` and `H₂₂ ≠ 0`,
`Φ = H₂₂ ξ ξ*` for `ξ = (z̄/H₂₂, 1, ȳ/H₂₂)`. -/
theorem matD_eq_dyad (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C) (w' : (ℝ × S × N) →ₗ[ℝ] ℝ)
    (v : ℝ × S × N) (hdet : det (h v.2.2) = 0)
    (hx : cstar (h v.2.2).2.2 * (γ v.2.1).2 = (h v.2.2).2.1 • (γ v.2.1).1)
    (hw : (h v.2.2).2.1 * w' v = nf (γ v.2.1).2) (hb : (h v.2.2).2.1 ≠ 0) (i j : Fin 3) :
    matD γ h w' v i j = (h v.2.2).2.1 •
      (![((h v.2.2).2.1)⁻¹ • cstar (h v.2.2).2.2, 1, ((h v.2.2).2.1)⁻¹ • cstar (γ v.2.1).2] i *
        cstar (![((h v.2.2).2.1)⁻¹ • cstar (h v.2.2).2.2, 1,
          ((h v.2.2).2.1)⁻¹ • cstar (γ v.2.1).2] j)) := by
  have hdet' : nf (h v.2.2).2.2 = (h v.2.2).1 * (h v.2.2).2.1 := by
    have : (h v.2.2).1 * (h v.2.2).2.1 - nf (h v.2.2).2.2 = 0 := hdet
    linarith
  exact dyadD _ _ _ _ _ _ hdet' hx hw hb i j

/-- The trace of a dyad with one entry equal to `1` is at least one. -/
theorem one_le_htr_dyad (ξ : Fin 3 → Coef) (h1 : ξ 1 = cone) : 1 ≤ htr (dyad ξ) := by
  have hd : ∀ i, (dyad ξ i i).1.re = csq (ξ i) := fun i => re_cmul_cconj _ _
  simp only [htr, Fin.sum_univ_three, hd, h1, csq_cone]
  linarith [csq_nonneg (ξ 0), csq_nonneg (ξ 2)]

/-- **Signed dyad.** At a point where `det H = 0`, `H₂₂ x = z̄ y`, `H₂₂ w' = |y|²` and
`H₂₂ ≠ 0`, `Φ` is a real multiple of a trace-one idempotent. -/
theorem bigMat_mem_rankOne_of_ne (hd : Allowed 3 d) (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C)
    (h : N ≃ₗ[ℝ] Herm2 C) (w' : (ℝ × S × N) →ₗ[ℝ] ℝ) (v : ℝ × S × N)
    (hdet : det (h v.2.2) = 0)
    (hx : cstar (h v.2.2).2.2 * (γ v.2.1).2 = (h v.2.2).2.1 • (γ v.2.1).1)
    (hw : (h v.2.2).2.1 * w' v = nf (γ v.2.1).2) (hb : (h v.2.2).2.1 ≠ 0) :
    bigMat e γ h w' v ∈ rankOne 3 d := by
  set ξD : Fin 3 → C :=
    ![((h v.2.2).2.1)⁻¹ • cstar (h v.2.2).2.2, 1, ((h v.2.2).2.1)⁻¹ • cstar (γ v.2.1).2] with hξD
  set ξ : Fin 3 → Coef := fun i => e.toLin (ξD i) with hξ
  have hM : bigMat e γ h w' v = (h v.2.2).2.1 • dyad ξ := by
    funext i j
    rw [bigMat_apply, matD_eq_dyad γ h w' v hdet hx hw hb, map_smul, hξ, dyad_emb]
    rfl
  have h1 : ξ 1 = cone := by simp [hξ, hξD, e.map_one]
  have htr1 := one_le_htr_dyad ξ h1
  have htr0 : htr (dyad ξ) ≠ 0 := by linarith
  have hP : (htr (dyad ξ))⁻¹ • dyad ξ ∈ Idem 3 d :=
    (pivotDyad hd _).2 ⟨ξ, 1, fun i => e.mem _, h1, rfl⟩
  refine ⟨(h v.2.2).2.1 * htr (dyad ξ), _, hP, ?_⟩
  rw [hM, smul_smul, mul_assoc, mul_inv_cancel₀ htr0, mul_one]

/-- `Φ` takes values in the Hermitian matrices over `D`. -/
theorem bigMat_mem_herm (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C)
    (w' : (ℝ × S × N) →ₗ[ℝ] ℝ) (v : ℝ × S × N) : bigMat e γ h w' v ∈ Herm 3 d := by
  refine ⟨fun i j => e.mem _, fun i j => ?_⟩
  rw [bigMat_apply, bigMat_apply, ← e.map_cstar]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [matD, cstar_smul]

/-- **Extension by density.** If every nonempty relatively open part of `P` spans `V`, and at
each point of `P` the equations `det H = 0`, `H₂₂ x = z̄ y` and `H₂₂ w' = |y|²` hold, then
`Φ(P) ⊆ R₃(D)`: the points with `H₂₂ ≠ 0` are dense in `P`. -/
theorem bigMat_mem_rankOne [FiniteDimensional ℝ S] [FiniteDimensional ℝ N] (hd : Allowed 3 d)
    (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C) (w' : (ℝ × S × N) →ₗ[ℝ] ℝ)
    {P : Set (ℝ × S × N)}
    (hspan : ∀ O : Set (ℝ × S × N), IsOpen O → (O ∩ P).Nonempty →
      Submodule.span ℝ (O ∩ P) = ⊤)
    (heq : ∀ v ∈ P, det (h v.2.2) = 0 ∧ act (sharp (h v.2.2)) (γ v.2.1) = 0)
    (hw : ∀ v ∈ P, (h v.2.2).2.1 * w' v = nf (γ v.2.1).2) :
    ∀ v ∈ P, bigMat e γ h w' v ∈ rankOne 3 d := by
  -- the second diagonal entry as a linear functional on `V`
  let φ : (ℝ × S × N) →ₗ[ℝ] ℝ :=
    ((LinearMap.fst ℝ ℝ C).comp ((LinearMap.snd ℝ ℝ (ℝ × C)).comp h.toLinearMap)).comp
      ((LinearMap.snd ℝ S N).comp (LinearMap.snd ℝ ℝ (S × N)))
  have hφ : ∀ v : ℝ × S × N, φ v = (h v.2.2).2.1 := fun v => rfl
  have hφ1 : φ ((0 : ℝ), (0 : S), h.symm ((0 : ℝ), (1 : ℝ), (0 : C))) = 1 := by simp [hφ]
  set T := {u ∈ P | (h u.2.2).2.1 ≠ 0} with hT
  have hgood : T ⊆ bigMat e γ h w' ⁻¹' rankOne 3 d := by
    rintro u ⟨huP, hu⟩
    obtain ⟨hdet, hact⟩ := heq u huP
    rw [show γ u.2.1 = ((γ u.2.1).1, (γ u.2.1).2) from rfl, act_sharp_apply] at hact
    exact bigMat_mem_rankOne_of_ne hd e γ h w' u hdet
      (sub_eq_zero.1 (Prod.mk_eq_zero.1 hact).1).symm (hw u huP) hu
  have hcont : Continuous (bigMat e γ h w') := LinearMap.continuous_of_finiteDimensional _
  have hclosed : IsClosed (bigMat e γ h w' ⁻¹' rankOne 3 d) :=
    (rankConeClosed hd).1.preimage hcont
  have hdense : P ⊆ closure T := by
    intro v hv
    rw [mem_closure_iff]
    intro O hO hvO
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : O ∩ P ⊆ (LinearMap.ker φ : Set (ℝ × S × N)) := by
      rintro u ⟨huO, huP⟩
      by_contra hu
      have : u ∈ O ∩ T := ⟨huO, huP, by simpa [hφ] using hu⟩
      rw [hne] at this
      exact this
    have htop := hspan O hO ⟨v, hvO, hv⟩
    have hle : Submodule.span ℝ (O ∩ P) ≤ LinearMap.ker φ := Submodule.span_le.2 hsub
    rw [htop, top_le_iff, LinearMap.ker_eq_top] at hle
    have := hφ1
    rw [hle] at this
    simp at this
  intro v hv
  exact closure_minimal hgood hclosed (hdense hv)

/-- `Φ` is injective once `w'(1, 0, 0) = 1`. -/
theorem bigMat_injective (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C)
    (w' : (ℝ × S × N) →ₗ[ℝ] ℝ) (hw1 : w' ((1 : ℝ), (0 : S), (0 : N)) = 1) :
    Function.Injective (bigMat e γ h w') := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hE : ∀ i j, matD γ h w' v i j = 0 := by
    intro i j
    have := congrFun (congrFun hv i) j
    rw [bigMat_apply] at this
    exact e.injective (by rw [this, map_zero]; rfl)
  have hx : (γ v.2.1).1 = 0 := by simpa [matD] using hE 0 2
  have hy : (γ v.2.1).2 = 0 := by simpa [matD] using hE 1 2
  have hz : (h v.2.2).2.2 = 0 := by simpa [matD] using hE 1 0
  have ha : (h v.2.2).1 = 0 := smul_one_eq_zero (C := C) (by simpa [matD] using hE 0 0)
  have hb : (h v.2.2).2.1 = 0 := smul_one_eq_zero (C := C) (by simpa [matD] using hE 1 1)
  have hw : w' v = 0 := smul_one_eq_zero (C := C) (by simpa [matD] using hE 2 2)
  have hH : v.2.2 = 0 := h.injective (by rw [map_zero]; ext <;> simp [ha, hb, hz])
  have hs : v.2.1 = 0 := γ.injective (by rw [map_zero]; ext <;> simp [hx, hy])
  have hv1 : v = v.1 • ((1 : ℝ), (0 : S), (0 : N)) := by
    obtain ⟨w, s, H⟩ := v
    simp only at hH hs
    subst hH hs
    ext <;> simp
  have : v.1 = 0 := by
    have := congrArg w' hv1
    rw [map_smul, hw1, hw, smul_eq_mul, mul_one] at this
    exact this.symm
  rw [hv1, this, zero_smul]

/-- Dimension count: `dim V = 1 + 2d + (d + 2) = 3d + 3 = dim Herm₃(D)`. -/
theorem finrank_eq [FiniteDimensional ℝ S] [FiniteDimensional ℝ N] (hd : Allowed 3 d)
    (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C) :
    Module.finrank ℝ (ℝ × S × N) = Module.finrank ℝ (hermSub 3 d) := by
  have hd' : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
    rcases hd with ⟨-, h1 | h1 | h1⟩ | ⟨-, h1⟩ <;> simp [h1]
  haveI : FiniteDimensional ℝ C := LinearEquiv.finiteDimensional e.equiv.symm
  have hC : Module.finrank ℝ C = d := e.finrank_coefSub ▸ (subalgebra hd').1
  have hS : Module.finrank ℝ S = 2 * d := by
    rw [γ.finrank_eq, Module.finrank_prod, hC]; ring
  have hN : Module.finrank ℝ N = d + 2 := by
    rw [h.finrank_eq, Module.finrank_prod, Module.finrank_prod, hC, Module.finrank_self]; ring
  have hH := hermDim (n := 3) hd'
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hS, hN]
  norm_num at hH
  omega

/-- `Φ` with its codomain restricted to `Herm₃(D)`. -/
def bigCod (hd : Allowed 3 d) (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C)
    (w' : (ℝ × S × N) →ₗ[ℝ] ℝ) : (ℝ × S × N) →ₗ[ℝ] hermSub 3 d :=
  LinearMap.codRestrict (hermSub 3 d) (bigMat e γ h w')
    (fun v => mem_hermSub.2 (bigMat_mem_herm e γ h w' v))

theorem bigCod_injective (hd : Allowed 3 d) (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C)
    (h : N ≃ₗ[ℝ] Herm2 C) (w' : (ℝ × S × N) →ₗ[ℝ] ℝ)
    (hw1 : w' ((1 : ℝ), (0 : S), (0 : N)) = 1) : Function.Injective (bigCod hd e γ h w') :=
  fun _ _ hvv => bigMat_injective e γ h w' hw1 (congrArg Subtype.val hvv)

theorem bigCod_bijective [FiniteDimensional ℝ S] [FiniteDimensional ℝ N] (hd : Allowed 3 d)
    (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C) (w' : (ℝ × S × N) →ₗ[ℝ] ℝ)
    (hw1 : w' ((1 : ℝ), (0 : S), (0 : N)) = 1) : Function.Bijective (bigCod hd e γ h w') := by
  have hinj := bigCod_injective hd e γ h w' hw1
  have hf := finrank_eq hd e γ h
  haveI : FiniteDimensional ℝ (hermSub 3 d) := by
    apply Module.finite_of_finrank_pos
    rw [← hf, Module.finrank_prod, Module.finrank_self]
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).1 hinj⟩

/-- **The linear isomorphism `Φ : V ≃ Herm₃(D)`**, `Φ(w, s, H) = [[H, s], [s*, w']]`, for a
linear `w'` with `w'(1, 0, 0) = 1`. -/
def bigEquiv [FiniteDimensional ℝ S] [FiniteDimensional ℝ N] (hd : Allowed 3 d)
    (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C) (w' : (ℝ × S × N) →ₗ[ℝ] ℝ)
    (hw1 : w' ((1 : ℝ), (0 : S), (0 : N)) = 1) : (ℝ × S × N) ≃ₗ[ℝ] hermSub 3 d :=
  LinearEquiv.ofBijective (bigCod hd e γ h w') (bigCod_bijective hd e γ h w' hw1)

theorem bigEquiv_apply [FiniteDimensional ℝ S] [FiniteDimensional ℝ N] (hd : Allowed 3 d)
    (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C) (w' : (ℝ × S × N) →ₗ[ℝ] ℝ)
    (hw1 : w' ((1 : ℝ), (0 : S), (0 : N)) = 1) (v : ℝ × S × N) :
    (bigEquiv hd e γ h w' hw1 v : Mat 3) = bigMat e γ h w' v := rfl

/-- At the centre, `Φ(1, 0, 0)` is the diagonal idempotent `E₃₃`. -/
theorem bigMat_centre (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C)
    (w' : (ℝ × S × N) →ₗ[ℝ] ℝ) (hw1 : w' ((1 : ℝ), (0 : S), (0 : N)) = 1) :
    bigMat e γ h w' ((1 : ℝ), (0 : S), (0 : N)) = !![0, 0, 0; 0, 0, 0; 0, 0, cone] := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [bigMat_apply, matD, hw1, e.map_one]

end ProjectiveFaces.SecondCentre
