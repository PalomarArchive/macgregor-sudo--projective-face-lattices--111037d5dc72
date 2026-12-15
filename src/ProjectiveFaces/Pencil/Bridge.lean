module

public import ProjectiveFaces.Clifford.FirstNormal
public import ProjectiveFaces.Herm.Corner
public import ProjectiveFaces.Jet.Dual
public import ProjectiveFaces.Jet.Taylor

/-!
# The first normal form of a pencil satisfying (i) and (ii)

For a map `f : ℝ^m → ℝ^b` of class `C²` near `0`, let `B = D²f(0)`, let the first normal space be
the span of the values of `B`, and let the pencil be the family of Hessians `e ∘ B`, `e` in the
dual of `ℝ^b`. If (i) every nonzero singular positive semidefinite Hessian has kernel of
dimension `k` and (ii) these kernels cover `ℝ^m`, then `m = 2k`, `k ∈ {1, 2, 4, 8}`, the first
normal space and the pencil both have dimension `k + 2`, and there are a linear isomorphism `σ`
of `ℝ^m` onto the columns `D²` of the composition algebra `D` of dimension `k` and a linear map
`χ`, injective on `Herm₂(D)` with image the first normal space, such that
`χ ((σ s)(σ s)*) = ½ B(s, s)` (`firstNormalForm`).

The algebraic core (the Clifford relations of the traceless Hessians and Hurwitz's theorem) is
`ProjectiveFaces.Clifford.firstNormalType`; this file transports it from the abstract carrier
`Herm2 D` to the Hermitian `2 × 2` matrices with entries in `coef k`.

References: N. H. Kuiper, *Minimal total absolute curvature for immersions*, Invent. Math. 10
(1970), Lemma 5B; A. Hurwitz, *Über die Composition der quadratischen Formen von beliebig vielen
Variablen*, Nachr. Ges. Wiss. Göttingen (1898).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Pencil

open Module ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm
  ProjectiveFaces.SpinBasic ProjectiveFaces.Clifford CompositionAlgebra Matrix
open scoped Quaternion

section Case

variable {D : Type*} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D] {d : ℕ}

/-- The column map `D² → Coef²` of an embedding, as a linear map. -/
def colLin (e : CoefEmb D d) : D × D →ₗ[ℝ] (Fin 2 → Coef) where
  toFun s := colOf e s
  map_add' s t := by funext i; fin_cases i <;> simp [colOf]
  map_smul' r s := by funext i; fin_cases i <;> simp [colOf]

omit [Nontrivial D] in
theorem colLin_apply (e : CoefEmb D d) (s : D × D) : colLin e s = colOf e s := rfl

omit [Nontrivial D] in
theorem colLin_injective (e : CoefEmb D d) : Function.Injective (colLin e) := by
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [colLin_apply, colOf, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (e.injective h0) (e.injective h1)

theorem range_colLin (e : CoefEmb D d) : Set.range (colLin e) = Col 2 d := by
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    exact colOf_mem e t
  · intro hs
    obtain ⟨x, hx⟩ := e.exists_eq (hs 0)
    obtain ⟨y, hy⟩ := e.exists_eq (hs 1)
    refine ⟨(x, y), ?_⟩
    funext i
    fin_cases i
    · simpa [colLin_apply, colOf] using hx
    · simpa [colLin_apply, colOf] using hy

theorem herm2Equiv_coe (e : CoefEmb D d) (h : Herm2 D) :
    ((herm2Equiv e h : hermSub 2 d) : Mat 2) = toMat2 e h := rfl

/-- **Transport of a `J`-form to the matrix carrier.** If `q = χ₀ ∘ J ∘ σ₀` for linear
isomorphisms `σ₀ : ℝ^m ≃ D²` and `χ₀ : Herm2 D ≃ W`, and `m = 2k`, then `D` has dimension `k`
and the same identity holds with the columns `Col 2 k` and the Hermitian matrices `Herm 2 k`. -/
theorem caseBridge (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) (e : CoefEmb D d) {m b k : ℕ}
    (hm : m = 2 * k) {W : Submodule ℝ (U b)} (q : U m → U b) (σ₀ : U m ≃ₗ[ℝ] D × D)
    (χ₀ : Herm2 D ≃ₗ[ℝ] W) (hq : ∀ v, q v = (χ₀ (J (σ₀ v)) : U b)) :
    d = k ∧ ∃ (σ : U m →ₗ[ℝ] (Fin 2 → Coef)) (χ : Mat 2 →ₗ[ℝ] U b),
      Function.Injective σ ∧ Set.range σ = Col 2 d ∧ Set.InjOn χ (Herm 2 d) ∧
      χ '' Herm 2 d = W ∧ ∀ s, χ (Jmap (σ s)) = q s := by
  -- the dimension of `D`
  have hfinD : finrank ℝ D = d := by
    rw [← e.finrank_coefSub]; exact (subalgebra hd).1
  have : FiniteDimensional ℝ D :=
    LinearEquiv.finiteDimensional (e.equiv.symm : coefSub d ≃ₗ[ℝ] D)
  have hdk : d = k := by
    have h1 := σ₀.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_prod, hfinD] at h1
    omega
  refine ⟨hdk, ?_⟩
  -- the maps
  obtain ⟨C, hC⟩ := (hermSub 2 d).exists_isCompl
  set π := (hermSub 2 d).projectionOnto C hC with hπ
  let χ : Mat 2 →ₗ[ℝ] U b :=
    W.subtype ∘ₗ χ₀.toLinearMap ∘ₗ (herm2Equiv e).symm.toLinearMap ∘ₗ π
  have hχ : ∀ A (hA : A ∈ Herm 2 d),
      χ A = (χ₀ ((herm2Equiv e).symm ⟨A, hA⟩) : U b) := by
    intro A hA
    have : π A = ⟨A, hA⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨A, hA⟩
    simp only [χ, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, this]
  have hχJ : ∀ h : Herm2 D, χ (toMat2 e h) = (χ₀ h : U b) := by
    intro h
    rw [hχ _ (toMat2_mem e h)]
    congr 2
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  refine ⟨colLin e ∘ₗ σ₀.toLinearMap, χ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (colLin_injective e).comp σ₀.injective
  · rw [LinearMap.coe_comp, Set.range_comp, LinearEquiv.coe_coe, σ₀.surjective.range_eq,
      Set.image_univ, range_colLin]
  · intro A hA A' hA' hAA
    rw [hχ A hA, hχ A' hA'] at hAA
    have := (herm2Equiv e).symm.injective (χ₀.injective (Subtype.ext hAA))
    exact congrArg Subtype.val this
  · ext w
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [hχ A hA]
      exact (χ₀ _).2
    · intro hw
      refine ⟨toMat2 e (χ₀.symm ⟨w, hw⟩), toMat2_mem e _, ?_⟩
      rw [hχJ]
      simp
  · intro s
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, colLin_apply, ← toMat2_J, hχJ, hq]

end Case

variable {m b : ℕ}

/-- The quadratic form of a Hessian: `vᵀ (e ∘ B) v = e (B(v, v))`. -/
theorem dot_pencilMat (f : U m → U b) (e : Module.Dual ℝ (U b)) (v : U m) :
    v ⬝ᵥ (pencilMat f e *ᵥ v) = e (secondDeriv f v v) := by
  rw [Jet.bilin_expand (secondDeriv f) v v, map_sum]
  simp only [dotProduct, mulVec, pencilMat, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **First normal form (Proposition 6.3, the algebraic part).** Let `f` be `C²` near `0`, and
suppose the pencil of Hessians `e ∘ D²f(0)` satisfies (i) with kernel dimension `k` and (ii).
Then `m = 2k`, `k ∈ {1, 2, 4, 8}`, the first normal space and the pencil have dimension `k + 2`,
and there are a linear injection `σ` of `ℝ^m` onto the columns `Col 2 k` and a linear map `χ`,
injective on `Herm 2 k` with image the first normal space, such that
`χ (J (σ s)) = ½ D²f(0)(s, s)`. -/
theorem firstNormalForm {f : U m → U b} (hf : ContDiffAt ℝ 2 f 0) {k : ℕ} (hi : CondI f k)
    (hii : CondII f) :
    (m = 2 * k ∧ (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) ∧
      Module.finrank ℝ (firstNormal f) = k + 2 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat f))) = k + 2) ∧
    ∃ (σ : U m →ₗ[ℝ] (Fin 2 → Coef)) (χ : Mat 2 →ₗ[ℝ] U b),
      Function.Injective σ ∧ Set.range σ = Col 2 k ∧ Set.InjOn χ (Herm 2 k) ∧
      χ '' Herm 2 k = firstNormal f ∧
      ∀ s, χ (Jmap (σ s)) = (1 / 2 : ℝ) • secondDeriv f s s := by
  have hsym : ∀ u v, secondDeriv f u v = secondDeriv f v u :=
    (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq
  set W := firstNormal f with hWdef
  have hB : ∀ u v, secondDeriv f u v ∈ W := fun u v =>
    Submodule.subset_span ⟨(u, v), rfl⟩
  have hmem : ∀ v, (1 / 2 : ℝ) • secondDeriv f v v ∈ W := fun v => W.smul_mem _ (hB v v)
  let q : U m → W := fun v => ⟨_, hmem v⟩
  obtain ⟨C, hC⟩ := W.exists_isCompl
  set P := W.projectionOnto C hC with hP
  have hPW : ∀ w (hw : w ∈ W), P w = ⟨w, hw⟩ := fun w hw =>
    Submodule.projectionOnto_apply_left hC ⟨w, hw⟩
  let Φ : Module.Dual ℝ W →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    Jet.pencilLin f ∘ₗ ((1 / 2 : ℝ) • P.dualMap)
  have hΦ : ∀ e, Φ e = pencilMat f ((1 / 2 : ℝ) • P.dualMap e) := fun e => rfl
  -- hypotheses of `firstNormalType`
  have hsymΦ : ∀ e, (Φ e).IsHermitian := by
    intro e
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [hΦ, pencilMat, star_trivial]
    rw [hsym]
  have hquad : ∀ e v, v ⬝ᵥ (Φ e *ᵥ v) = e (q v) := by
    intro e v
    rw [hΦ, dot_pencilMat]
    simp only [LinearMap.smul_apply, LinearMap.dualMap_apply, smul_eq_mul, hPW _ (hB v v), q]
    rw [show (⟨(1 / 2 : ℝ) • secondDeriv f v v, hmem v⟩ : W) =
        (1 / 2 : ℝ) • ⟨secondDeriv f v v, hB v v⟩ from rfl, map_smul, smul_eq_mul]
  have hspan : Submodule.span ℝ (Set.range q) = ⊤ := by
    set S := Submodule.span ℝ (Set.range q)
    have hle : W ≤ S.map W.subtype := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨u, v⟩, rfl⟩
      have hq : ∀ x, (q x : U b) ∈ S.map W.subtype := fun x =>
        ⟨q x, Submodule.subset_span ⟨x, rfl⟩, rfl⟩
      have key : secondDeriv f u v = (q (u + v) : U b) - q u - q v := by
        simp only [q, map_add, add_apply, hsym v u]
        module
      simp only [SetLike.mem_coe]
      rw [key]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (hq _) (hq _)) (hq _)
    rw [eq_top_iff]
    rintro ⟨w, hw⟩ -
    obtain ⟨y, hy, hyw⟩ := hle hw
    have : y = ⟨w, hw⟩ := Subtype.ext hyw
    rwa [← this]
  have hrange : ∀ Q, Q ∈ LinearMap.range Φ ↔ Q ∈ Set.range (pencilMat f) := by
    intro Q
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨_, (hΦ e).symm⟩
    · rintro ⟨e', rfl⟩
      refine ⟨(2 : ℝ) • e'.domRestrict W, ?_⟩
      rw [hΦ, Jet.pencilMat_eq_iff]
      intro w hw
      simp only [LinearMap.smul_apply, LinearMap.dualMap_apply, hPW w hw,
        LinearMap.domRestrict_apply, smul_eq_mul]
      ring
  have hi' : ∀ Q ∈ LinearMap.range Φ, SingularPSD Q →
      finrank ℝ (LinearMap.ker Q.mulVecLin) = k := fun Q hQ hs =>
    hi Q ((hrange Q).1 hQ) hs
  have hii' : ∀ v : U m, ∃ Q ∈ LinearMap.range Φ, SingularPSD Q ∧ Q *ᵥ v = 0 := by
    intro v
    obtain ⟨Q, hQ, hs, hv⟩ := hii v
    exact ⟨Q, (hrange Q).2 hQ, hs, hv⟩
  obtain ⟨hm, hk, hW, -, hcases⟩ := firstNormalType q Φ hsymΦ hquad hspan hi' hii'
  refine ⟨⟨hm, hk, hW, by rw [Jet.finrank_pencil]; exact hW⟩, ?_⟩
  rcases hcases with ⟨σ₀, χ₀, h⟩ | ⟨σ₀, χ₀, h⟩ | ⟨σ₀, χ₀, h⟩ | ⟨σ₀, χ₀, h⟩
  · obtain ⟨rfl, H⟩ := caseBridge (Or.inl rfl) embReal hm (fun v => (1 / 2 : ℝ) • secondDeriv f v v)
      σ₀ χ₀ (fun v => congrArg Subtype.val (h v))
    exact H
  · obtain ⟨rfl, H⟩ := caseBridge (Or.inr (Or.inl rfl)) embComplex hm
      (fun v => (1 / 2 : ℝ) • secondDeriv f v v) σ₀ χ₀ (fun v => congrArg Subtype.val (h v))
    exact H
  · obtain ⟨rfl, H⟩ := caseBridge (Or.inr (Or.inr (Or.inl rfl))) embQuat hm
      (fun v => (1 / 2 : ℝ) • secondDeriv f v v) σ₀ χ₀ (fun v => congrArg Subtype.val (h v))
    exact H
  · obtain ⟨rfl, H⟩ := caseBridge (Or.inr (Or.inr (Or.inr rfl))) embOct hm
      (fun v => (1 / 2 : ℝ) • secondDeriv f v v) σ₀ χ₀ (fun v => congrArg Subtype.val (h v))
    exact H

end ProjectiveFaces.Pencil
