module

public import ProjectiveFaces.Kernels.Basic

/-!
# Pencils whose nonzero singular positive semidefinite members have kernels of a common dimension

Let `L` be a linear space of symmetric operators on a finite-dimensional real inner product
space `T` (a pencil of symmetric bilinear forms, written as operators through the inner
product). Consider the two conditions of Proposition 6.3 of the paper:

* (i) `KernelDim L k`: every nonzero singular positive semidefinite member of `L` has a kernel
  of dimension exactly `k`;
* (ii) `KernelCover L`: every vector lies in the kernel of such a member.

This file proves the first consequences:

* `definiteFromCover`: `L` contains a positive definite member (the sum of two singular
  positive semidefinite members with distinct kernels);
* `proportional_of_common_kernel`: two such members whose kernels share a nonzero vector are
  proportional (nonproportional boundary members have trivially intersecting kernels);
* `kernelLine` (when the identity lies in `L`): the members of `L` killing a given nonzero
  vector `v` of the kernel of such a member `Q` are exactly the multiples of `Q`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Kernels

open Module Metric Set
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]

/-- Condition (i): every nonzero singular positive semidefinite member of `L` has a kernel of
dimension `k`. -/
def KernelDim (L : Submodule ℝ (T →ₗ[ℝ] T)) (k : ℕ) : Prop :=
  ∀ Q ∈ L, IsSingularPSD Q → finrank ℝ (LinearMap.ker Q) = k

/-- Condition (ii): the kernels of the nonzero singular positive semidefinite members of `L`
cover `T`. -/
def KernelCover (L : Submodule ℝ (T →ₗ[ℝ] T)) : Prop :=
  ∀ v : T, ∃ Q ∈ L, IsSingularPSD Q ∧ Q v = 0

variable {L : Submodule ℝ (T →ₗ[ℝ] T)} (hsym : ∀ A ∈ L, A.IsSymmetric) {k : ℕ}

include hsym

/-- **Proposition 6.3, first step.** Under (i) and (ii) the pencil contains a positive definite
member. -/
theorem definiteFromCover (hi : KernelDim L k) (hii : KernelCover L) :
    ∃ P ∈ L, ∀ x : T, x ≠ 0 → 0 < ⟪P x, x⟫_ℝ := by
  obtain ⟨Q1, hQ1L, hQ1, -⟩ := hii 0
  obtain ⟨v, hv⟩ : ∃ v, Q1 v ≠ 0 := by
    by_contra h; push Not at h; exact hQ1.1 (LinearMap.ext h)
  obtain ⟨Q2, hQ2L, hQ2, hQ2v⟩ := hii v
  have s1 := hsym _ hQ1L
  have s2 := hsym _ hQ2L
  refine ⟨Q1 + Q2, L.add_mem hQ1L hQ2L, fun x hx => ?_⟩
  have hpsd := isPSD_add hQ1.2.1 hQ2.2.1
  rcases (hpsd x).lt_or_eq with h | h
  · exact h
  exfalso
  have hx0 : (Q1 + Q2) x = 0 := psd_apply_eq_zero (s1.add s2) hpsd h.symm
  have hne : Q1 + Q2 ≠ 0 := by
    intro h0
    have : (Q1 + Q2) v = 0 := by rw [h0]; rfl
    have hk := (ker_add_of_psd s1 s2 hQ1.2.1 hQ2.2.1).le (LinearMap.mem_ker.mpr this)
    exact hv (LinearMap.mem_ker.mp hk.1)
  have hdim := hi _ (L.add_mem hQ1L hQ2L) ⟨hne, hpsd, x, hx, hx0⟩
  have hker := ker_add_of_psd s1 s2 hQ1.2.1 hQ2.2.1
  have e1 : LinearMap.ker (Q1 + Q2) = LinearMap.ker Q1 :=
    Submodule.eq_of_le_of_finrank_eq (hker ▸ inf_le_left) (by rw [hdim, hi _ hQ1L hQ1])
  have e2 : LinearMap.ker (Q1 + Q2) = LinearMap.ker Q2 :=
    Submodule.eq_of_le_of_finrank_eq (hker ▸ inf_le_right) (by rw [hdim, hi _ hQ2L hQ2])
  have : v ∈ LinearMap.ker Q1 := by rw [← e1, e2]; exact hQ2v
  exact hv this

omit hsym in
/-- For symmetric `A` with `A w = 0`, the quadratic form of `A` at `w + y` is its value at `y`. -/
theorem quad_add_ker {A : T →ₗ[ℝ] T} (hA : A.IsSymmetric) {w : T} (hw : A w = 0) (y : T) :
    ⟪A (w + y), w + y⟫_ℝ = ⟪A y, y⟫_ℝ := by
  have h1 : ⟪A y, w⟫_ℝ = 0 := by rw [hA, hw, inner_zero_right]
  simp only [map_add, hw, zero_add, inner_add_right, h1]

omit hsym in
/-- Decomposition along a submodule and its orthogonal complement. -/
theorem exists_decomp (W : Submodule ℝ T) (x : T) : ∃ w ∈ W, ∃ y ∈ Wᗮ, x = w + y :=
  ⟨W.starProjection x, W.starProjection_apply_mem x, x - W.starProjection x,
    W.sub_starProjection_mem_orthogonal x, by abel⟩

/-- **Distinct kernels.** Under (i), two positive semidefinite members of `L`, the first
nonzero, whose kernels share a nonzero vector are proportional. Thus distinct
members on the relative boundary of the trace-one section have kernels meeting only in zero. -/
theorem proportional_of_common_kernel (hi : KernelDim L k) {Q1 Q2 : T →ₗ[ℝ] T}
    (h1L : Q1 ∈ L) (h2L : Q2 ∈ L) (p1 : IsPSD Q1) (p2 : IsPSD Q2) (h1 : Q1 ≠ 0) {v : T}
    (hv : v ≠ 0) (hv1 : Q1 v = 0) (hv2 : Q2 v = 0) : ∃ c : ℝ, Q2 = c • Q1 := by
  have s1 := hsym _ h1L
  have s2 := hsym _ h2L
  have hker := ker_add_of_psd s1 s2 p1 p2
  have hS : Q1 + Q2 ≠ 0 := by
    intro h0
    apply h1
    apply LinearMap.ext
    intro x
    have : x ∈ LinearMap.ker (Q1 + Q2) := by rw [h0]; exact LinearMap.mem_ker.mpr rfl
    rw [hker] at this
    exact LinearMap.mem_ker.mp this.1
  have hSv : (Q1 + Q2) v = 0 := by simp [hv1, hv2]
  have hdimS := hi _ (L.add_mem h1L h2L) ⟨hS, isPSD_add p1 p2, v, hv, hSv⟩
  have hdim1 := hi _ h1L ⟨h1, p1, v, hv, hv1⟩
  have e1 : LinearMap.ker (Q1 + Q2) = LinearMap.ker Q1 :=
    Submodule.eq_of_le_of_finrank_eq (hker ▸ inf_le_left) (by rw [hdimS, hdim1])
  have hle : LinearMap.ker Q1 ≤ LinearMap.ker Q2 := by
    rw [← e1, hker]; exact inf_le_right
  set W := LinearMap.ker Q1
  -- a nonzero vector orthogonal to the kernel
  obtain ⟨u, hu⟩ : ∃ u, Q1 u ≠ 0 := by
    by_contra h; push Not at h; exact h1 (LinearMap.ext h)
  obtain ⟨wu, hwu, yu, hyu, rfl⟩ := exists_decomp W u
  have hyu0 : yu ≠ 0 := by
    rintro rfl; apply hu; simp [LinearMap.mem_ker.mp hwu]
  -- positivity of `Q1` on the orthogonal complement
  have hpos : ∀ y ∈ Wᗮ, y ≠ 0 → 0 < ⟪Q1 y, y⟫_ℝ := by
    intro y hy hy0
    rcases (p1 y).lt_or_eq with h | h
    · exact h
    · exfalso
      have hk : y ∈ W := psd_apply_eq_zero s1 p1 h.symm
      exact hy0 (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hk hy))
  set S := sphere (0 : T) 1 ∩ (Wᗮ : Set T)
  have hSc : IsCompact S := (isCompact_sphere 0 1).inter_right (Submodule.isClosed_orthogonal _)
  have hSne : S.Nonempty :=
    ⟨‖yu‖⁻¹ • yu, by simp [norm_smul, hyu0], Wᗮ.smul_mem _ hyu⟩
  have hS0 : ∀ y ∈ S, y ≠ 0 := by
    rintro y ⟨hy, -⟩ rfl; simp at hy
  have hcont : ContinuousOn (fun y => ⟪Q2 y, y⟫_ℝ / ⟪Q1 y, y⟫_ℝ) S :=
    (continuous_quad Q2).continuousOn.div (continuous_quad Q1).continuousOn
      (fun y hy => (hpos y hy.2 (hS0 y hy)).ne')
  obtain ⟨x0, hx0S, hmax⟩ := hSc.exists_isMaxOn hSne hcont
  set c := ⟪Q2 x0, x0⟫_ℝ / ⟪Q1 x0, x0⟫_ℝ
  have hx0pos := hpos x0 hx0S.2 (hS0 x0 hx0S)
  -- `c Q1 - Q2` is positive semidefinite
  have hR : ∀ y ∈ Wᗮ, ⟪Q2 y, y⟫_ℝ ≤ c * ⟪Q1 y, y⟫_ℝ := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hmem : ‖y‖⁻¹ • y ∈ S := ⟨by simp [norm_smul, hyn.ne'], Wᗮ.smul_mem _ hy⟩
    have h := hmax hmem
    simp only [Set.mem_ofPred_eq, quad_smul] at h
    have hq := hpos y hy hy0
    have hn : (0 : ℝ) < ‖y‖⁻¹ ^ 2 := by positivity
    rw [mul_div_mul_left _ _ hn.ne', div_le_iff₀ hq] at h
    exact h
  set R := c • Q1 - Q2
  have hRL : R ∈ L := L.sub_mem (L.smul_mem c h1L) h2L
  have pR : IsPSD R := by
    intro x
    obtain ⟨w, hw, y, hy, rfl⟩ := exists_decomp W x
    have hw1 : Q1 w = 0 := LinearMap.mem_ker.mp hw
    have hw2 : Q2 w = 0 := LinearMap.mem_ker.mp (hle hw)
    have hRw : R w = 0 := by simp [R, hw1, hw2]
    rw [quad_add_ker (hsym _ hRL) hRw]
    simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_left,
      real_inner_smul_left]
    linarith [hR y hy]
  have hRx0 : R x0 = 0 := by
    apply psd_apply_eq_zero (hsym _ hRL) pR
    simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_left,
      real_inner_smul_left, c]
    field_simp
    ring
  by_contra hne
  have hR0 : R ≠ 0 := by
    intro h0; apply hne; exact ⟨c, by rw [eq_comm, ← sub_eq_zero]; exact h0⟩
  have hdimR := hi _ hRL ⟨hR0, pR, x0, hS0 x0 hx0S, hRx0⟩
  -- the kernel of `R` contains `W` and `x0`, of dimension `k + 1`
  have hle' : W ⊔ (ℝ ∙ x0) ≤ LinearMap.ker R := by
    refine sup_le (fun w hw => ?_) ?_
    · have hw1 : Q1 w = 0 := LinearMap.mem_ker.mp hw
      have hw2 : Q2 w = 0 := LinearMap.mem_ker.mp (hle hw)
      simp [R, hw1, hw2]
    · rw [Submodule.span_singleton_le_iff_mem]; exact hRx0
  have hdisj : W ⊓ (ℝ ∙ x0) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z ⟨hzW, hz0⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz0
    have : ⟪a • x0, a • x0⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hzW (Wᗮ.smul_mem a hx0S.2)
    exact inner_self_eq_zero.mp this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ x0)
  rw [hdisj, finrank_bot, finrank_span_singleton (hS0 x0 hx0S), hdim1] at hsum
  have := Submodule.finrank_mono hle'
  omega

/-- **Kernel line.** Suppose the identity lies in `L` and (i) holds. If `Q` is a nonzero
positive semidefinite member with `Q v = 0` for a nonzero `v`, then every member of `L`
vanishing at `v` is a multiple of `Q`. -/
theorem kernelLine (hid : LinearMap.id ∈ L) (hi : KernelDim L k) {Q : T →ₗ[ℝ] T} (hQL : Q ∈ L)
    (pQ : IsPSD Q) (hQ0 : Q ≠ 0) {v : T} (hv : v ≠ 0) (hQv : Q v = 0) {Y : T →ₗ[ℝ] T}
    (hYL : Y ∈ L) (hYv : Y v = 0) : ∃ c : ℝ, Y = c • Q := by
  have : Nontrivial T := ⟨⟨v, 0, hv⟩⟩
  have sQ := hsym _ hQL
  have sY := hsym _ hYL
  set E := LinearMap.ker Q
  obtain ⟨δ, hδ, hδQ⟩ := exists_pos_on_orthogonal_ker sQ pQ
  obtain ⟨β, hβ, hβY⟩ := exists_bound Y
  set t := δ / (β + 1)
  have ht : 0 < t := by positivity
  have htβ : t * β < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  set G := Q - t • Y
  have hGL : G ∈ L := L.sub_mem hQL (L.smul_mem t hYL)
  have hGv : G v = 0 := by simp [G, hQv, hYv]
  obtain ⟨ν, hν, x0, hx0, hx0eq⟩ := exists_top (-G)
  have hν0 : 0 ≤ ν := by
    have h := hν v
    have hvn : 0 < ‖v‖ ^ 2 := by positivity
    simp only [LinearMap.neg_apply, hGv, neg_zero, inner_zero_left] at h
    nlinarith
  set N := G + ν • LinearMap.id
  have hNL : N ∈ L := L.add_mem hGL (L.smul_mem ν hid)
  have sN := hsym _ hNL
  have hNquad : ∀ x, ⟪N x, x⟫_ℝ = ⟪G x, x⟫_ℝ + ν * ‖x‖ ^ 2 := by
    intro x
    simp [N, inner_add_left, real_inner_smul_left]
  have pN : IsPSD N := by
    intro x
    have h := hν x
    simp only [LinearMap.neg_apply, inner_neg_left] at h
    rw [hNquad]; linarith
  have hNx0 : N x0 = 0 := by
    apply psd_apply_eq_zero sN pN
    simp only [LinearMap.neg_apply, inner_neg_left] at hx0eq
    rw [hNquad]; linarith
  rcases hν0.lt_or_eq with hνpos | hνzero
  · -- the case `ν > 0` is impossible
    exfalso
    have hNv : N v = ν • v := by simp [N, hGv]
    have hN0 : N ≠ 0 := by
      intro h0
      have : N v = 0 := by rw [h0]; rfl
      rw [hNv] at this
      exact hv ((smul_eq_zero.mp this).resolve_left hνpos.ne')
    have hdimN := hi _ hNL ⟨hN0, pN, x0, hx0, hNx0⟩
    have hdimE : finrank ℝ E = k := hi _ hQL ⟨hQ0, pQ, v, hv, hQv⟩
    have hkerN : LinearMap.ker N ≤ (ℝ ∙ v)ᗮ := by
      intro x hx
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have h := sN x v
      rw [LinearMap.mem_ker.mp hx, hNv, inner_zero_left, real_inner_smul_right] at h
      have := (mul_eq_zero.mp h.symm).resolve_left hνpos.ne'
      rw [real_inner_comm]; exact this
    have hEo : Eᗮ ≤ (ℝ ∙ v)ᗮ :=
      Submodule.orthogonal_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hQv)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker N) Eᗮ
    have hsup := Submodule.finrank_mono (sup_le hkerN hEo)
    have hEo' := Submodule.finrank_add_finrank_orthogonal E
    have hvo := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton hv] at hvo
    have hinf : LinearMap.ker N ⊓ Eᗮ ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at hsum
      omega
    obtain ⟨x, hx, hx0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
    have hxN : N x = 0 := LinearMap.mem_ker.mp hx.1
    have h1 := hNquad x
    rw [hxN, inner_zero_left] at h1
    have h2 := hδQ x hx.2
    have h3 := hβY x
    have hGx : ⟪G x, x⟫_ℝ = ⟪Q x, x⟫_ℝ - t * ⟪Y x, x⟫_ℝ := by
      simp [G, inner_sub_left, real_inner_smul_left]
    have hxn : 0 < ‖x‖ ^ 2 := by positivity
    have h4 : t * ⟪Y x, x⟫_ℝ ≤ t * β * ‖x‖ ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_of_abs_le h3) ht.le
    nlinarith
  · -- the case `ν = 0`: `G` is itself positive semidefinite with `G v = 0`
    subst hνzero
    have pG : IsPSD G := by
      intro x; have := pN x; simpa [N] using this
    rcases eq_or_ne G 0 with hG0 | hG0
    · refine ⟨t⁻¹, ?_⟩
      have : Q = t • Y := sub_eq_zero.mp hG0
      rw [this, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    · obtain ⟨c, hc⟩ := proportional_of_common_kernel hsym hi hQL hGL pQ pG hQ0 hv hQv hGv
      refine ⟨t⁻¹ * (1 - c), ?_⟩
      have : t • Y = (1 - c) • Q := by
        have := hc; simp only [G] at this
        rw [sub_smul, one_smul, ← this]; abel
      rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

end ProjectiveFaces.Kernels
