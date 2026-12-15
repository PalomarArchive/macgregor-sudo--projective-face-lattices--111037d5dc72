module

public import ProjectiveFaces.Clifford.Frame
public import ProjectiveFaces.SpinBasic.Defs

/-!
# The pencil in coordinates of a composition algebra

Given the frame of `Clifford.Frame` (an involution `Γ ∈ L` with eigenspaces `F`, `E`, and the
space `offDiag L Γ`) and isometric identifications of `offDiag L Γ`, `F` and `E` with a
composition algebra `C` turning the action `(X, x) ↦ X x` into multiplication, the pencil is the
space of quadratic forms `s ↦ ⟨h, J(s)⟩`, `h ∈ Herm₂(C)`, where `J(x, y) = s s*` and `⟨,⟩` is the
trace pairing `⟨h, n⟩ = tr(h n)`. This is the last display of the proof of Proposition 6.3.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Clifford

open Module ProjectiveFaces.Kernels ProjectiveFaces.Halving ProjectiveFaces.SpinBasic
  CompositionAlgebra
open scoped InnerProductSpace

/-- The trace pairing on `Herm₂(C)`: for `h = [[a, z̄], [z, b]]` and `n = [[a', w̄], [w, b']]`,
`⟨h, n⟩ = tr(h n) = a a' + b b' + 2 ⟨z, w⟩`. -/
def hpair {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
    [SMulCommClass ℝ C C] [CompositionAlgebra C] (h n : Herm2 C) : ℝ :=
  h.1 * n.1 + h.2.1 * n.2.1 + 2 * ip h.2.2 n.2.2

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]

/-- An offdiagonal member applied to a vector of `F`, as a vector of `E`. -/
def offApply {L : Submodule ℝ (T →ₗ[ℝ] T)} {Γ : T →ₗ[ℝ] T}
    (hmaps : ∀ X ∈ offDiag L Γ, ∀ x ∈ Fpos Γ, X x ∈ Eneg Γ)
    (X : offDiag L Γ) (x : Fpos Γ) : Eneg Γ :=
  ⟨(X : T →ₗ[ℝ] T) x, hmaps X X.2 x x.2⟩

/-- The quadratic form of `a I + b Γ + X` at `x + y`, `x ∈ F`, `y ∈ E`. -/
theorem quad_frame {Γ X : T →ₗ[ℝ] T} (hΓ : Γ.IsSymmetric) (hX : X.IsSymmetric)
    {x y : T} (hx : x ∈ Fpos Γ) (hy : y ∈ Eneg Γ) (hXx : X x ∈ Eneg Γ) (hXy : X y ∈ Fpos Γ)
    (a b : ℝ) :
    ⟪((a • LinearMap.id + b • Γ + X : T →ₗ[ℝ] T)) (x + y), x + y⟫_ℝ =
      (a + b) * ‖x‖ ^ 2 + (a - b) * ‖y‖ ^ 2 + 2 * ⟪X x, y⟫_ℝ := by
  have hΓx : Γ x = x := mem_Fpos.mp hx
  have hΓy : Γ y = -y := mem_Eneg.mp hy
  have o1 : ⟪x, y⟫_ℝ = 0 := inner_Fpos_Eneg hΓ hx hy
  have o2 : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact o1
  have o3 : ⟪X x, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_Fpos_Eneg hΓ hx hXx
  have o4 : ⟪X y, y⟫_ℝ = 0 := inner_Fpos_Eneg hΓ hXy hy
  have o5 : ⟪X y, x⟫_ℝ = ⟪X x, y⟫_ℝ := by rw [hX, real_inner_comm]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, hΓx, hΓy,
    inner_add_left, inner_add_right, real_inner_smul_left, inner_neg_left, o1, o2, o3, o4, o5,
    real_inner_self_eq_norm_sq]
  ring

variable {L : Submodule ℝ (T →ₗ[ℝ] T)} (hsym : ∀ A ∈ L, A.IsSymmetric)
  (hid : LinearMap.id ∈ L) {k : ℕ} (hi : KernelDim L k) (hii : KernelCover L)
  {Γ : T →ₗ[ℝ] T} (hΓL : Γ ∈ L) (hsq : ∀ x, Γ (Γ x) = x)
  (htrΓ : LinearMap.trace ℝ T Γ = 0) (hE : finrank ℝ (Eneg Γ) = k) (hF : finrank ℝ (Fpos Γ) = k)

include hsym hid hi hii hΓL hsq htrΓ hE hF

/-- **The model in composition-algebra coordinates.** Suppose `g : offDiag L Γ ≃ C`,
`hF : F ≃ C`, `p : E ≃ C`, with `hF`, `p` carrying squared norms to the norm form and
`p (X x) = g X * hF x`. Then there are `σ : T ≃ C²` and `Λ : Herm₂(C) ≃ L` with
`⟨Λ(h) t, t⟩ = tr(h J(σ t))`. -/
theorem modelOfComposition {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
    [SMulCommClass ℝ C C] [CompositionAlgebra C]
    (g : offDiag L Γ ≃ₗ[ℝ] C) (hf : Fpos Γ ≃ₗ[ℝ] C) (p : Eneg Γ ≃ₗ[ℝ] C)
    (hfn : ∀ x, nf (hf x) = ‖x‖ ^ 2) (hpn : ∀ y, nf (p y) = ‖y‖ ^ 2)
    (hmul : ∀ (X : offDiag L Γ) (x : Fpos Γ),
      p (offApply (fun _ hX _ hx => offDiag_maps_Fpos hsym hid hi hii hΓL hsq htrΓ hX hx) X x) =
        g X * hf x) :
    ∃ (σ : T ≃ₗ[ℝ] C × C) (Λ : Herm2 C ≃ₗ[ℝ] L),
      ∀ (h : Herm2 C) (t : T), ⟪((Λ h : L) : T →ₗ[ℝ] T) t, t⟫_ℝ = hpair h (J (σ t)) := by
  have : FiniteDimensional ℝ C := p.finiteDimensional
  have hk := kernelDim_pos hsym hid hi hii
  have hm := twiceKernel hsym hid hi hii
  have hsΓ := hsym _ hΓL
  -- `p` preserves inner products
  have hpip : ∀ y y' : Eneg Γ, ip (p y) (p y') = ⟪(y : T), (y' : T)⟫_ℝ := by
    intro y y'
    have h1 := hpn (y + y')
    rw [map_add, nf_add, hpn, hpn] at h1
    have h2 : ‖y + y'‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, y'⟫_ℝ + ‖y'‖ ^ 2 := norm_add_sq_real y y'
    have h3 : ⟪y, y'⟫_ℝ = ⟪(y : T), (y' : T)⟫_ℝ := rfl
    linarith
  -- the coordinate map `σ`
  set σL : T →ₗ[ℝ] C × C :=
    LinearMap.prod (hf.toLinearMap ∘ₗ projF hsq) (p.toLinearMap ∘ₗ projE hsq)
  have hσinj : Function.Injective σL := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro t ht
    rw [LinearMap.mem_ker] at ht
    have h1 : hf (projF hsq t) = 0 := congrArg Prod.fst ht
    have h2 : p (projE hsq t) = 0 := congrArg Prod.snd ht
    rw [LinearEquiv.map_eq_zero_iff] at h1 h2
    rw [← projF_add_projE hsq t, h1, h2]; simp
  have hdimC : finrank ℝ C = k := by rw [← p.finrank_eq, hE]
  have hσsurj : Function.Surjective σL := by
    rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    rw [Module.finrank_prod, hdimC, hm]; ring
  set σ := LinearEquiv.ofBijective σL ⟨hσinj, hσsurj⟩
  -- the linear map `Λ`
  set c1 : Herm2 C →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • (LinearMap.fst ℝ ℝ (ℝ × C) +
    LinearMap.fst ℝ ℝ C ∘ₗ LinearMap.snd ℝ ℝ (ℝ × C))
  set c2 : Herm2 C →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • (LinearMap.fst ℝ ℝ (ℝ × C) -
    LinearMap.fst ℝ ℝ C ∘ₗ LinearMap.snd ℝ ℝ (ℝ × C))
  set c3 : Herm2 C →ₗ[ℝ] (T →ₗ[ℝ] T) := (offDiag L Γ).subtype ∘ₗ g.symm.toLinearMap ∘ₗ
    LinearMap.snd ℝ ℝ C ∘ₗ LinearMap.snd ℝ ℝ (ℝ × C)
  set ΛT : Herm2 C →ₗ[ℝ] (T →ₗ[ℝ] T) :=
    c1.smulRight LinearMap.id + c2.smulRight Γ + c3
  have hΛT : ∀ h : Herm2 C, ΛT h = ((h.1 + h.2.1) / 2) • LinearMap.id +
      ((h.1 - h.2.1) / 2) • Γ + (g.symm h.2.2 : T →ₗ[ℝ] T) := by
    intro h
    simp only [ΛT, c1, c2, c3, LinearMap.add_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.coe_fst, LinearMap.coe_snd,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, smul_eq_mul]
    congr 2 <;> congr 1 <;> ring
  have hΛmem : ∀ h, ΛT h ∈ L := by
    intro h
    rw [hΛT]
    exact L.add_mem (L.add_mem (L.smul_mem _ hid) (L.smul_mem _ hΓL))
      (offDiag_le L Γ (g.symm h.2.2).2)
  set ΛL : Herm2 C →ₗ[ℝ] L := ΛT.codRestrict L hΛmem
  have hΛinj : Function.Injective ΛL := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro h hh
    have h0 : ΛT h = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.mp hh)
      simpa [ΛL] using this
    rw [hΛT] at h0
    obtain ⟨ha, hb, hX⟩ := decomp_unique hsym hid hi hii hΓL hsq htrΓ hk hE hF
      (g.symm h.2.2).2 h0
    have h3 : h.2.2 = 0 := by
      have : g.symm h.2.2 = 0 := Subtype.ext hX
      simpa using this
    obtain ⟨h1, h2, h3'⟩ := h
    simp only at ha hb h3
    have e1 : h1 = 0 := by linarith
    have e2 : h2 = 0 := by linarith
    simp [e1, e2, h3]
  have hΛsurj : Function.Surjective ΛL := by
    intro Y
    obtain ⟨a, b, X, hX, hY⟩ := decomp hsym hid hi hii hΓL hsq htrΓ Y.2
    refine ⟨(a + b, a - b, g ⟨X, hX⟩), Subtype.ext ?_⟩
    simp only [ΛL, LinearMap.codRestrict_apply]
    rw [hΛT, hY]
    simp only [LinearEquiv.symm_apply_apply]
    congr 2 <;> congr 1 <;> ring
  set Λ := LinearEquiv.ofBijective ΛL ⟨hΛinj, hΛsurj⟩
  refine ⟨σ, Λ, fun h t => ?_⟩
  -- evaluate both sides
  have hΛh : ((Λ h : L) : T →ₗ[ℝ] T) = ΛT h := rfl
  rw [hΛh, hΛT]
  set X : offDiag L Γ := g.symm h.2.2
  set x : Fpos Γ := projF hsq t
  set y : Eneg Γ := projE hsq t
  have ht : t = (x : T) + (y : T) := (projF_add_projE hsq t).symm
  have hσt : σ t = (hf x, p y) := rfl
  have hXx := offDiag_maps_Fpos hsym hid hi hii hΓL hsq htrΓ X.2 x.2
  have hXy := offDiag_maps_Eneg hsym hid hi hii hΓL hsq htrΓ X.2 y.2
  rw [hσt, ht, quad_frame hsΓ (hsym _ (offDiag_le L Γ X.2)) x.2 y.2 hXx hXy]
  simp only [hpair, J, hfn, hpn]
  have hXxy : ⟪(X : T →ₗ[ℝ] T) x, (y : T)⟫_ℝ = ip (h.2.2 * hf x) (p y) := by
    have := hmul X x
    rw [show g X = h.2.2 from by simp [X]] at this
    rw [← this, hpip]
    rfl
  rw [hXxy, ip_mul_adj_right]
  have n1 : ‖x‖ = ‖(x : T)‖ := rfl
  have n2 : ‖y‖ = ‖(y : T)‖ := rfl
  rw [n1, n2]
  ring

end ProjectiveFaces.Clifford
