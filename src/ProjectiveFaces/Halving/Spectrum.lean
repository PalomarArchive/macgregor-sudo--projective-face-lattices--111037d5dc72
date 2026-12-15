module

public import ProjectiveFaces.Kernels
public import Mathlib.LinearAlgebra.Trace

/-!
# Two eigenvalues and the halving of the dimension

Let `L` be a linear space of symmetric operators on a finite-dimensional real inner product
space `T`, containing the identity, such that (i) every nonzero singular positive semidefinite
member has a kernel of dimension `k` and (ii) these kernels cover `T`.

* `eigenvalue_dichotomy`: a nonzero singular positive semidefinite member `Q` has no
  eigenvalues other than `0` and its largest eigenvalue `q`;
* `complementaryKernels`: the kernels of `Q` and of `q I - Q` (again a member of the same kind)
  are complementary, both of dimension `k`, and `Q² = q Q`;
* `twiceKernel`: `dim T = 2 k`;
* `sq_of_traceless`: every traceless member `X` of `L` satisfies `X² = c I` with `c ≥ 0`.

In Proposition 6.3 the identity `dim T = 2k` follows from the kernel line property `Kernels.kernelLine`, which is proved by elementary estimates.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Halving

open Module ProjectiveFaces.Kernels
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
variable {L : Submodule ℝ (T →ₗ[ℝ] T)} (hsym : ∀ A ∈ L, A.IsSymmetric)
  (hid : LinearMap.id ∈ L) {k : ℕ} (hi : KernelDim L k) (hii : KernelCover L)

include hsym hid hi hii

/-- **Two eigenvalues.** Let `Q` be a nonzero singular positive semidefinite member of `L` and
`q` the largest value of its Rayleigh quotient. Every eigenvalue of `Q` is `0` or `q`. -/
theorem eigenvalue_dichotomy {Q : T →ₗ[ℝ] T} (hQL : Q ∈ L) (hQ : IsSingularPSD Q) {q : ℝ}
    (hq : ∀ x, ⟪Q x, x⟫_ℝ ≤ q * ‖x‖ ^ 2) (hqa : ∃ x, x ≠ 0 ∧ ⟪Q x, x⟫_ℝ = q * ‖x‖ ^ 2)
    {w : T} (hw : w ≠ 0) {μ : ℝ} (hμ : Q w = μ • w) : μ = 0 ∨ μ = q := by
  obtain ⟨Q', hQ'L, hQ', hQ'w⟩ := hii w
  set Y := Q - μ • LinearMap.id
  have hYL : Y ∈ L := L.sub_mem hQL (L.smul_mem μ hid)
  have hYw : Y w = 0 := by simp [Y, hμ]
  obtain ⟨c, hc⟩ := kernelLine hsym hid hi hQ'L hQ'.2.1 hQ'.1 hw hQ'w hYL hYw
  have hquad : ∀ x, ⟪Q x, x⟫_ℝ - μ * ‖x‖ ^ 2 = c * ⟪Q' x, x⟫_ℝ := by
    intro x
    have : Y x = c • Q' x := by rw [hc]; rfl
    have h2 : ⟪Y x, x⟫_ℝ = c * ⟪Q' x, x⟫_ℝ := by rw [this, real_inner_smul_left]
    simpa [Y, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] using h2
  obtain ⟨-, pQ, v0, hv0, hQv0⟩ := hQ
  have hwq : ⟪Q w, w⟫_ℝ = μ * ‖w‖ ^ 2 := by
    rw [hμ, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hwn : 0 < ‖w‖ ^ 2 := by positivity
  have hv0n : 0 < ‖v0‖ ^ 2 := by positivity
  have hμ0 : 0 ≤ μ := by
    have := pQ w; rw [hwq] at this; exact nonneg_of_mul_nonneg_left this hwn
  rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
  · right
    obtain ⟨x1, hx1, hx1q⟩ := hqa
    have h1 := hquad x1
    have h2 := hQ'.2.1 x1
    have hx1n : 0 < ‖x1‖ ^ 2 := by positivity
    have h3 : ⟪Q x1, x1⟫_ℝ - μ * ‖x1‖ ^ 2 ≤ 0 := by rw [h1]; nlinarith
    have h4 := hq w
    rw [hwq] at h4
    have : μ ≤ q := le_of_mul_le_mul_right h4 hwn
    nlinarith
  · left
    have h1 := hquad v0
    rw [hc0, zero_mul, hQv0, inner_zero_left] at h1
    nlinarith
  · left
    have h1 := hquad v0
    rw [hQv0, inner_zero_left] at h1
    have h2 := hQ'.2.1 v0
    nlinarith

/-- **Complementary kernels.** For a nonzero singular positive semidefinite member `Q` of `L`
there is `q > 0` such that `q I - Q` is again such a member, the kernels of `Q` and `q I - Q`
are complementary subspaces of dimension `k`, and `Q² = q Q` (so `Q / q` is the orthogonal
projection onto the kernel of `q I - Q`). -/
theorem complementaryKernels {Q : T →ₗ[ℝ] T} (hQL : Q ∈ L) (hQ : IsSingularPSD Q) :
    ∃ q : ℝ, 0 < q ∧ q • LinearMap.id - Q ∈ L ∧ IsSingularPSD (q • LinearMap.id - Q) ∧
      LinearMap.ker Q ⊓ LinearMap.ker (q • LinearMap.id - Q) = ⊥ ∧
      LinearMap.ker Q ⊔ LinearMap.ker (q • LinearMap.id - Q) = ⊤ ∧
      finrank ℝ (LinearMap.ker Q) = k ∧
      finrank ℝ (LinearMap.ker (q • LinearMap.id - Q)) = k ∧
      ∀ x, Q (Q x) = q • Q x := by
  obtain ⟨hQ0, pQ, v0, hv0, hQv0⟩ := hQ
  have : Nontrivial T := ⟨⟨v0, 0, hv0⟩⟩
  have sQ := hsym _ hQL
  obtain ⟨q, hq, x1, hx1, hx1q⟩ := exists_top Q
  have hqpos : 0 < q := by
    obtain ⟨x, hx⟩ := psd_ne_zero_exists sQ pQ hQ0
    have h := hq x
    have hxn : 0 < ‖x‖ ^ 2 := by
      have : x ≠ 0 := by rintro rfl; simp at hx
      positivity
    nlinarith
  set F := LinearMap.ker (q • LinearMap.id - Q)
  have hRL : q • LinearMap.id - Q ∈ L := L.sub_mem (L.smul_mem q hid) hQL
  have hRquad : ∀ x, ⟪((q • LinearMap.id - Q : T →ₗ[ℝ] T) x), x⟫_ℝ = q * ‖x‖ ^ 2 - ⟪Q x, x⟫_ℝ := by
    intro x
    simp [inner_sub_left, real_inner_smul_left]
  have pR : IsPSD (q • LinearMap.id - Q) := by
    intro x; rw [hRquad]; linarith [hq x]
  have hRx1 : (q • LinearMap.id - Q : T →ₗ[ℝ] T) x1 = 0 :=
    psd_apply_eq_zero (isSymmetric_smul_id_sub sQ q) pR (by rw [hRquad]; linarith)
  have hR0 : q • LinearMap.id - Q ≠ 0 := by
    intro h0
    have : (q • LinearMap.id - Q : T →ₗ[ℝ] T) v0 = 0 := by rw [h0]; rfl
    simp [hQv0] at this
    rcases this with h | h
    · exact hqpos.ne' h
    · exact hv0 h
  have hRsing : IsSingularPSD (q • LinearMap.id - Q) := ⟨hR0, pR, x1, hx1, hRx1⟩
  have hmemF : ∀ x, x ∈ F ↔ Q x = q • x := by
    intro x
    simp only [F, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    exact eq_comm
  have hinf : LinearMap.ker Q ⊓ F = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨h1, h2⟩
    have h1' : Q x = 0 := h1
    have h2' := (hmemF x).mp h2
    rw [h1'] at h2'
    have h2 := h2'
    exact ((smul_eq_zero.mp h2.symm).resolve_left hqpos.ne')
  have hsup : LinearMap.ker Q ⊔ F = ⊤ := by
    have htop := Submodule.orthogonal_eq_bot_iff.mp sQ.orthogonalComplement_iSup_eigenspaces_eq_bot
    rw [eq_top_iff, ← htop]
    refine iSup_le fun μ x hx => ?_
    rw [Module.End.mem_eigenspace_iff] at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Submodule.zero_mem _
    rcases eigenvalue_dichotomy hsym hid hi hii hQL ⟨hQ0, pQ, v0, hv0, hQv0⟩ hq ⟨x1, hx1, hx1q⟩
      hx0 hx with rfl | rfl
    · exact Submodule.mem_sup_left (by rw [LinearMap.mem_ker, hx, zero_smul])
    · exact Submodule.mem_sup_right ((hmemF x).mpr hx)
  refine ⟨q, hqpos, hRL, hRsing, hinf, hsup, hi _ hQL ⟨hQ0, pQ, v0, hv0, hQv0⟩,
    hi _ hRL hRsing, fun x => ?_⟩
  have hx : x ∈ LinearMap.ker Q ⊔ F := hsup ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [LinearMap.mem_ker] at ha
  rw [hmemF] at hb
  simp [ha, hb, map_smul]

/-- **Proposition 6.3, `m = 2k`.** Under (i) and (ii), with the identity in `L`, the space has
dimension `2k`. -/
theorem twiceKernel : finrank ℝ T = 2 * k := by
  obtain ⟨Q, hQL, hQ, -⟩ := hii 0
  obtain ⟨q, -, -, -, hinf, hsup, h1, h2, -⟩ := complementaryKernels hsym hid hi hii hQL hQ
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker Q)
    (LinearMap.ker (q • LinearMap.id - Q))
  rw [hinf, hsup, finrank_bot, finrank_top, h1, h2] at this
  omega

/-- The kernel dimension `k` is positive. -/
theorem kernelDim_pos : 0 < k := by
  obtain ⟨Q, hQL, hQ, -⟩ := hii 0
  have h := hi _ hQL hQ
  obtain ⟨-, -, v, hv, hQv⟩ := hQ
  rw [← h]
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨⟨v, hQv⟩, fun h => hv (congrArg Subtype.val h)⟩

omit hsym hid hi hii in
/-- The trace of a nonzero singular positive semidefinite member is `q k`. -/
theorem trace_singular {Q : T →ₗ[ℝ] T} {q : ℝ} (hq : 0 < q)
    (hdim : finrank ℝ (LinearMap.ker (q • LinearMap.id - Q)) = k)
    (hQQ : ∀ x, Q (Q x) = q • Q x) :
    LinearMap.trace ℝ T Q = q * k := by
  set F := LinearMap.ker (q • LinearMap.id - Q)
  have hmemF : ∀ x, x ∈ F ↔ Q x = q • x := by
    intro x
    simp only [F, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    exact eq_comm
  have hproj : LinearMap.IsProj F (q⁻¹ • Q) := by
    constructor
    · intro x
      rw [hmemF]
      simp only [LinearMap.smul_apply, map_smul, hQQ, smul_smul]
      rw [inv_mul_cancel₀ hq.ne', mul_inv_cancel₀ hq.ne']
    · intro x hx
      rw [hmemF] at hx
      simp [hx, smul_smul, inv_mul_cancel₀ hq.ne']
  have ht := hproj.trace
  rw [map_smul, hdim, smul_eq_mul] at ht
  have : LinearMap.trace ℝ T Q = q * (q⁻¹ * LinearMap.trace ℝ T Q) := by
    field_simp
  rw [this, ht]

/-- **Squares of traceless members.** Every traceless member `X` of `L` satisfies `X² = c I`
for some `c ≥ 0`; equivalently `‖X x‖² = c ‖x‖²`. -/
theorem sq_of_traceless {X : T →ₗ[ℝ] T} (hXL : X ∈ L) (htr : LinearMap.trace ℝ T X = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, X (X x) = c • x := by
  have hk := kernelDim_pos hsym hid hi hii
  have hm := twiceKernel hsym hid hi hii
  have hTn : Nontrivial T := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ); omega
  obtain ⟨t, ht, x1, hx1, hx1t⟩ := exists_top X
  set Q := t • LinearMap.id - X
  have hQL : Q ∈ L := L.sub_mem (L.smul_mem t hid) hXL
  have sX := hsym _ hXL
  have hQquad : ∀ x, ⟪Q x, x⟫_ℝ = t * ‖x‖ ^ 2 - ⟪X x, x⟫_ℝ := by
    intro x
    simp [Q, inner_sub_left, real_inner_smul_left]
  have pQ : IsPSD Q := by intro x; rw [hQquad]; linarith [ht x]
  have hQx1 : Q x1 = 0 :=
    psd_apply_eq_zero (isSymmetric_smul_id_sub sX t) pQ (by rw [hQquad]; linarith)
  rcases eq_or_ne Q 0 with hQ0 | hQ0
  · -- `X = t I`, and the trace forces `t = 0`
    have hX : X = t • LinearMap.id := (sub_eq_zero.mp hQ0).symm
    rw [hX, map_smul, LinearMap.trace_id, hm, smul_eq_mul] at htr
    have ht0 : t = 0 := by
      rcases mul_eq_zero.mp htr with h | h
      · exact h
      · exfalso; push_cast at h; have : (0 : ℝ) < k := by exact_mod_cast hk
        linarith
    refine ⟨0, le_refl _, fun x => ?_⟩
    simp [hX, ht0]
  obtain ⟨q, hq, -, -, -, -, -, h2, hQQ⟩ :=
    complementaryKernels hsym hid hi hii hQL ⟨hQ0, pQ, x1, hx1, hQx1⟩
  have htrQ := trace_singular hq h2 hQQ
  have hXQ : X = t • LinearMap.id - Q := by simp [Q]
  rw [hXQ, map_sub, map_smul, LinearMap.trace_id, hm, htrQ, smul_eq_mul] at htr
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hq2 : q = 2 * t := by
    push_cast at htr
    have : (2 * t - q) * k = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  refine ⟨t ^ 2, sq_nonneg _, fun x => ?_⟩
  rw [hXQ]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
    hQQ, hq2]
  module

end ProjectiveFaces.Halving
