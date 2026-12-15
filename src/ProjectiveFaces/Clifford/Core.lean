module

public import ProjectiveFaces.Clifford.Model
public import ProjectiveFaces.Hurwitz.Composition

/-!
# Proposition 6.3: the linear-algebra core

Let `L` be a linear space of symmetric operators on a finite-dimensional real inner product space
`T`, containing the identity, such that (i) every nonzero singular positive semidefinite member
has a kernel of dimension `k`, and (ii) these kernels cover `T`. Then `dim T = 2k`,
`k ∈ {1, 2, 4, 8}`, `dim L = k + 2`, and for the composition algebra `D` of dimension `k`
(ℝ, ℂ, ℍ or the octonions) there are linear isomorphisms `σ : T ≃ D²` and
`Λ : Herm₂(D) ≃ L` with `⟨Λ(h) t, t⟩ = tr(h J(σ t))`, where `J(x, y) = s s*`
(`pencilCore`).

The route: a symmetric involution `Γ ∈ L` from a singular member (`existsFrame`); the
offdiagonal members are identified with the `-1` eigenspace `E` by evaluation at a unit vector of
the `+1` eigenspace `F` (`evalEquiv`, using the covering condition); this gives a bilinear map
`E × F → E` multiplying lengths, and the Hurwitz theorem (Hurwitz, *Über die Komposition der
quadratischen Formen von beliebig vielen Variablen*, 1898; see `Hurwitz.compositionClassification`)
gives the coordinates. The block form follows Kuiper, *Minimal total absolute curvature for
immersions*, Invent. Math. 10 (1970), Lemma 5B.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Clifford

open Module ProjectiveFaces.Kernels ProjectiveFaces.Halving ProjectiveFaces.SpinBasic
  CompositionAlgebra
open scoped InnerProductSpace Quaternion

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
variable {L : Submodule ℝ (T →ₗ[ℝ] T)} (hsym : ∀ A ∈ L, A.IsSymmetric)
  (hid : LinearMap.id ∈ L) {k : ℕ} (hi : KernelDim L k) (hii : KernelCover L)

include hsym hid hi hii

/-- **A traceless symmetric involution in the pencil** whose two eigenspaces have dimension `k`
(from a singular member `Q₀`: `Γ = (2/q) Q₀ - I`). -/
theorem existsFrame : ∃ Γ ∈ L, (∀ x, Γ (Γ x) = x) ∧ LinearMap.trace ℝ T Γ = 0 ∧
    finrank ℝ (Eneg Γ) = k ∧ finrank ℝ (Fpos Γ) = k := by
  obtain ⟨Q, hQL, hQ, -⟩ := hii 0
  obtain ⟨q, hq, -, -, -, -, h1, h2, hQQ⟩ := complementaryKernels hsym hid hi hii hQL hQ
  have hm := twiceKernel hsym hid hi hii
  set c := 2 / q
  have hcq : c * q = 2 := by simp only [c]; field_simp
  set Γ := c • Q - LinearMap.id
  have hΓL : Γ ∈ L := L.sub_mem (L.smul_mem c hQL) hid
  have hsq : ∀ x, Γ (Γ x) = x := by
    intro x
    simp only [Γ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      map_smul, hQQ, smul_smul]
    rw [hcq]
    module
  have htr : LinearMap.trace ℝ T Γ = 0 := by
    simp only [Γ, map_sub, map_smul, LinearMap.trace_id, trace_singular hq h2 hQQ, hm,
      smul_eq_mul]
    rw [← mul_assoc, hcq]; push_cast; ring
  have hE : LinearMap.ker Q ≤ Eneg Γ := by
    intro x hx
    rw [mem_Eneg]
    simp [Γ, LinearMap.mem_ker.mp hx]
  have hF : LinearMap.ker (q • LinearMap.id - Q) ≤ Fpos Γ := by
    intro x hx
    rw [mem_Fpos]
    have : Q x = q • x := by
      have := LinearMap.mem_ker.mp hx
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at this
      exact (sub_eq_zero.mp this).symm
    simp only [Γ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, this,
      smul_smul, hcq]
    module
  have hsup : Fpos Γ ⊔ Eneg Γ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← projF_add_projE hsq x]
    exact Submodule.add_mem_sup (projF hsq x).2 (projE hsq x).2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Fpos Γ) (Eneg Γ)
  rw [hsup, Fpos_inf_Eneg, finrank_top, finrank_bot, hm] at hsum
  have e1 := Submodule.finrank_mono hE
  have e2 := Submodule.finrank_mono hF
  rw [h1] at e1
  rw [h2] at e2
  exact ⟨Γ, hΓL, hsq, htr, by omega, by omega⟩

section Eval

variable {Γ : T →ₗ[ℝ] T} (hΓL : Γ ∈ L) (hsq : ∀ x, Γ (Γ x) = x)
  (htrΓ : LinearMap.trace ℝ T Γ = 0) (hE : finrank ℝ (Eneg Γ) = k) (hF : finrank ℝ (Fpos Γ) = k)

include hΓL hsq htrΓ hE hF

/-- Evaluation of the offdiagonal members at a vector `u` of `F`, with values in `E`. -/
def evalAt (u : Fpos Γ) : offDiag L Γ →ₗ[ℝ] Eneg Γ where
  toFun X := ⟨(X : T →ₗ[ℝ] T) u, offDiag_maps_Fpos hsym hid hi hii hΓL hsq htrΓ X.2 u.2⟩
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp

/-- **Evaluation at a unit vector is an isomorphism** of the offdiagonal members onto `E`.
Injectivity is the Clifford relation; surjectivity uses the covering condition (ii). -/
theorem evalAt_bijective {u : Fpos Γ} (hu : u ≠ 0) :
    Function.Bijective (evalAt hsym hid hi hii hΓL hsq htrΓ u) := by
  have hsΓ := hsym _ hΓL
  have hu' : (u : T) ≠ 0 := fun h => hu (Subtype.ext h)
  set κ := evalAt hsym hid hi hii hΓL hsq htrΓ u
  have hinj : Function.Injective κ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro X hX
    have h0 : (X : T →ₗ[ℝ] T) u = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hX)
    exact Subtype.ext (offDiag_eq_zero hsym hid hi hii X.2 hu' h0)
  refine ⟨hinj, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hne
  set R : Submodule ℝ T := (LinearMap.range κ).map (Eneg Γ).subtype
  have hRle : R ≤ Eneg Γ := by
    rintro _ ⟨z, -, rfl⟩; exact z.2
  have hRlt : finrank ℝ R < k := by
    have h1 : finrank ℝ R = finrank ℝ (LinearMap.range κ) :=
      (Submodule.equivMapOfInjective _ (Eneg Γ).injective_subtype _).finrank_eq.symm
    rw [h1, ← hE]
    exact Submodule.finrank_lt hne
  have hm := twiceKernel hsym hid hi hii
  have hRo := Submodule.finrank_add_finrank_orthogonal R
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Eneg Γ) Rᗮ
  have hsupl := Submodule.finrank_le (Eneg Γ ⊔ Rᗮ)
  have hinf : Eneg Γ ⊓ Rᗮ ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hsum; omega
  obtain ⟨y, ⟨hyE, hyR⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨Q, hQL, ⟨hQ0, -, -⟩, hQv⟩ := hii ((u : T) + y)
  obtain ⟨a, b, X, hX, rfl⟩ := decomp hsym hid hi hii hΓL hsq htrΓ hQL
  have hΓu : Γ u = u := mem_Fpos.mp u.2
  have hΓy : Γ y = -y := mem_Eneg.mp hyE
  have hXu := offDiag_maps_Fpos hsym hid hi hii hΓL hsq htrΓ hX u.2
  have hXy := offDiag_maps_Eneg hsym hid hi hii hΓL hsq htrΓ hX hyE
  have hXuR : (X : T →ₗ[ℝ] T) u ∈ R := ⟨κ ⟨X, hX⟩, ⟨⟨X, hX⟩, rfl⟩, rfl⟩
  have o1 : ⟪(u : T), y⟫_ℝ = 0 := inner_Fpos_Eneg hsΓ u.2 hyE
  have o2 : ⟪X u, y⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hXuR hyR
  have o3 : ⟪X y, y⟫_ℝ = 0 := inner_Fpos_Eneg hsΓ hXy hyE
  have o4 : ⟪(u : T), X u⟫_ℝ = 0 := inner_Fpos_Eneg hsΓ u.2 hXu
  have o5 : ⟪y, X u⟫_ℝ = 0 := by rw [real_inner_comm]; exact o2
  have o6 : ⟪X y, X u⟫_ℝ = 0 := inner_Fpos_Eneg hsΓ hXy hXu
  have hexp : (a + b) • (u : T) + (a - b) • y + X u + X y = 0 := by
    rw [← hQv]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, hΓu,
      hΓy]
    module
  have e1 := congrArg (fun z => ⟪z, y⟫_ℝ) hexp
  simp only [inner_add_left, real_inner_smul_left, o1, o2, o3, inner_zero_left,
    real_inner_self_eq_norm_sq] at e1
  have hyn : 0 < ‖y‖ ^ 2 := by positivity
  have hab : a = b := by
    have : (a - b) * ‖y‖ ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hyn.ne'
    linarith
  have e2 := congrArg (fun z => ⟪z, X u⟫_ℝ) hexp
  simp only [inner_add_left, real_inner_smul_left, o4, o5, o6, inner_zero_left,
    real_inner_self_eq_norm_sq] at e2
  have hXu0 : X u = 0 := by
    have : ‖X u‖ ^ 2 = 0 := by linarith
    simpa using this
  have hX0 := offDiag_eq_zero hsym hid hi hii hX hu' hXu0
  subst hab hX0
  have : (a + a) • (u : T) = 0 := by simpa using hexp
  have ha : a = 0 := by
    have := (smul_eq_zero.mp this).resolve_right hu'
    linarith
  apply hQ0
  subst ha
  simp

end Eval

/-- **Proposition 6.3 (linear-algebra core, with the identity in the pencil).** Let `L` be a
linear space of symmetric operators on a finite-dimensional real inner product space `T` with
`I ∈ L`, such that (i) every nonzero singular positive semidefinite member of `L` has a kernel
of dimension `k` and (ii) every vector lies in such a kernel. Then `dim T = 2k`,
`k ∈ {1, 2, 4, 8}`, `dim L = k + 2`, and for `D = ℝ, ℂ, ℍ, 𝕆` (of real dimension `k`) there are
linear isomorphisms `σ : T ≃ D²` and `Λ : Herm₂(D) ≃ L` with
`⟨Λ(h) t, t⟩ = tr(h J(σ t))` for all `h` and `t`, where `J(x, y) = s s* = (|x|², |y|², y x̄)` and
`tr(h n) = a a' + b b' + 2 ⟨z, w⟩` is the trace pairing (`hpair`). No constant is lost: the
quadratic form of `Λ(h)` is exactly the trace pairing of `h` with `J`. -/
theorem pencilCore :
    finrank ℝ T = 2 * k ∧ (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) ∧ finrank ℝ L = k + 2 ∧
      ((∃ (σ : T ≃ₗ[ℝ] ℝ × ℝ) (Λ : Herm2 ℝ ≃ₗ[ℝ] L),
          ∀ h t, ⟪((Λ h : L) : T →ₗ[ℝ] T) t, t⟫_ℝ = hpair h (J (σ t))) ∨
        (∃ (σ : T ≃ₗ[ℝ] ℂ × ℂ) (Λ : Herm2 ℂ ≃ₗ[ℝ] L),
          ∀ h t, ⟪((Λ h : L) : T →ₗ[ℝ] T) t, t⟫_ℝ = hpair h (J (σ t))) ∨
        (∃ (σ : T ≃ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ]) (Λ : Herm2 ℍ[ℝ] ≃ₗ[ℝ] L),
          ∀ h t, ⟪((Λ h : L) : T →ₗ[ℝ] T) t, t⟫_ℝ = hpair h (J (σ t))) ∨
        (∃ (σ : T ≃ₗ[ℝ] Octonion × Octonion) (Λ : Herm2 Octonion ≃ₗ[ℝ] L),
          ∀ h t, ⟪((Λ h : L) : T →ₗ[ℝ] T) t, t⟫_ℝ = hpair h (J (σ t)))) := by
  have hm := twiceKernel hsym hid hi hii
  have hk := kernelDim_pos hsym hid hi hii
  obtain ⟨Γ, hΓL, hsq, htrΓ, hE, hF⟩ := existsFrame hsym hid hi hii
  have hmaps := fun X (hX : X ∈ offDiag L Γ) x (hx : x ∈ Fpos Γ) =>
    offDiag_maps_Fpos hsym hid hi hii hΓL hsq htrΓ hX hx
  -- unit vectors
  obtain ⟨u, hu⟩ : ∃ u : Fpos Γ, ‖u‖ = 1 :=
    Hurwitz.exists_norm_eq_one (by rw [hF]; exact hk)
  obtain ⟨a0, ha0⟩ : ∃ a : Eneg Γ, ‖a‖ = 1 :=
    Hurwitz.exists_norm_eq_one (by rw [hE]; exact hk)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  set κ := LinearEquiv.ofBijective _ (evalAt_bijective hsym hid hi hii hΓL hsq htrΓ hE hF hu0)
  have hκ : ∀ X : offDiag L Γ, ((κ X : Eneg Γ) : T) = (X : T →ₗ[ℝ] T) u := fun _ => rfl
  -- the bilinear map `E × F → E`
  set μ : Eneg Γ →ₗ[ℝ] Fpos Γ →ₗ[ℝ] Eneg Γ :=
    LinearMap.mk₂ ℝ (fun a x => offApply hmaps (κ.symm a) x)
      (fun a b x => by ext; simp [offApply])
      (fun c a x => by ext; simp [offApply])
      (fun a x y => by ext; simp [offApply])
      (fun c a x => by ext; simp [offApply])
  have hμ : ∀ (a : Eneg Γ) (x : Fpos Γ), ‖μ a x‖ = ‖a‖ * ‖x‖ := by
    intro a x
    obtain ⟨c, hc, hcn⟩ := offDiag_norm hsym hid hi hii (κ.symm a).2
    have ha : ‖a‖ ^ 2 = c := by
      have := hcn u
      have hu1 : ‖(u : T)‖ = 1 := hu
      rw [hu1, one_pow, mul_one] at this
      rw [← this]
      have : a = κ (κ.symm a) := (κ.apply_symm_apply a).symm
      conv_lhs => rw [this]
      rfl
    have h1 : ‖μ a x‖ ^ 2 = (‖a‖ * ‖x‖) ^ 2 := by
      rw [mul_pow, ha]
      exact hcn x
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h1
  have hμκ : ∀ (X : offDiag L Γ) (x : Fpos Γ), μ (κ X) x = offApply hmaps X x := by
    intro X x
    simp [μ]
  -- dimensions
  have hk' : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 := by
    have := Hurwitz.compositionDim (by rw [hE]) (by rw [hE, hF]) (by rw [hE]; exact hk) μ hμ
    rwa [hE] at this
  refine ⟨hm, hk', ?_⟩
  obtain ⟨S, T', -, -, hcases⟩ := Hurwitz.compositionClassification (by rw [hE])
    (by rw [hE, hF]) μ hμ a0 u ha0 hu
  -- each case
  have finish : ∀ {C : Type} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
      [SMulCommClass ℝ C C] [CompositionAlgebra C] (f : Eneg Γ ≃ₗ[ℝ] C),
      (∀ z, nf (f z) = ‖z‖ ^ 2) → (∀ a x, f (μ a x) = f (S a) * f (T' x)) →
      finrank ℝ L = k + 2 ∧ ∃ (σ : T ≃ₗ[ℝ] C × C) (Λ : Herm2 C ≃ₗ[ℝ] L),
        ∀ h t, ⟪((Λ h : L) : T →ₗ[ℝ] T) t, t⟫_ℝ = hpair h (J (σ t)) := by
    intro C _ _ _ _ _ f hfn hfm
    obtain ⟨σ, Λ, hΛ⟩ := modelOfComposition hsym hid hi hii hΓL hsq htrΓ hE hF
      ((κ.trans S.toLinearEquiv).trans f) (T'.toLinearEquiv.trans f) f
      (fun x => by simp [hfn]) hfn
      (fun X x => by
        rw [← hμκ, hfm]; rfl)
    refine ⟨?_, σ, Λ, hΛ⟩
    have : FiniteDimensional ℝ C := f.finiteDimensional
    rw [← Λ.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      ← f.finrank_eq, hE]
    ring
  rcases hcases with ⟨f, hfn, hfm, -⟩ | ⟨f, hfn, hfm, -⟩ | ⟨f, hfn, hfm, -⟩ | ⟨f, hfn, hfm, -⟩
  · obtain ⟨hd, h⟩ := finish f hfn hfm; exact ⟨hd, Or.inl h⟩
  · obtain ⟨hd, h⟩ := finish f hfn hfm; exact ⟨hd, Or.inr (Or.inl h)⟩
  · obtain ⟨hd, h⟩ := finish f hfn hfm; exact ⟨hd, Or.inr (Or.inr (Or.inl h))⟩
  · obtain ⟨hd, h⟩ := finish f hfn hfm; exact ⟨hd, Or.inr (Or.inr (Or.inr h))⟩

end ProjectiveFaces.Clifford
