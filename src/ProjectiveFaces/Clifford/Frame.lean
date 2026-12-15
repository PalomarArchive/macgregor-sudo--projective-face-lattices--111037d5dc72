module

public import ProjectiveFaces.Halving.Spectrum

/-!
# Anticommuting symmetric involutions in the pencil

Keep the setting of `Halving.Spectrum`: `L` is a linear space of symmetric operators on `T`,
containing the identity, satisfying (i) and (ii) of Proposition 6.3. Traceless members square
to multiples of the identity, so by polarization two traceless members anticommute up to a
multiple of the identity (the Clifford relations).

Fix a traceless symmetric involution `Γ ∈ L` (`Γ² = I`), with eigenspaces `F` (for `+1`) and
`E` (for `-1`). The members of `L` that are traceless and anticommute with `Γ` form the space
`offDiag L Γ`; they exchange `F` and `E` and multiply lengths by a constant. Every member of `L`
is uniquely `a I + b Γ + X` with `X ∈ offDiag L Γ`, and for a unit `u ∈ F` the map `X ↦ X u`
is a linear isomorphism of `offDiag L Γ` onto `E`; surjectivity is where the covering
condition (ii) is used.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Clifford

open Module ProjectiveFaces.Kernels ProjectiveFaces.Halving
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]

/-- The members of `L` that are traceless and anticommute with `Γ`. -/
def offDiag (L : Submodule ℝ (T →ₗ[ℝ] T)) (Γ : T →ₗ[ℝ] T) : Submodule ℝ (T →ₗ[ℝ] T) where
  carrier := {X | X ∈ L ∧ LinearMap.trace ℝ T X = 0 ∧ X ∘ₗ Γ + Γ ∘ₗ X = 0}
  add_mem' := by
    rintro X Y ⟨hX, tX, aX⟩ ⟨hY, tY, aY⟩
    refine ⟨L.add_mem hX hY, by simp [tX, tY], ?_⟩
    rw [LinearMap.add_comp, LinearMap.comp_add]
    calc X ∘ₗ Γ + Y ∘ₗ Γ + (Γ ∘ₗ X + Γ ∘ₗ Y) = (X ∘ₗ Γ + Γ ∘ₗ X) + (Y ∘ₗ Γ + Γ ∘ₗ Y) := by
          abel
      _ = 0 := by rw [aX, aY, add_zero]
  zero_mem' := ⟨L.zero_mem, by simp, by simp⟩
  smul_mem' := by
    rintro c X ⟨hX, tX, aX⟩
    refine ⟨L.smul_mem c hX, by simp [tX], ?_⟩
    rw [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add, aX, smul_zero]

theorem mem_offDiag {L : Submodule ℝ (T →ₗ[ℝ] T)} {Γ X : T →ₗ[ℝ] T} :
    X ∈ offDiag L Γ ↔ X ∈ L ∧ LinearMap.trace ℝ T X = 0 ∧ X ∘ₗ Γ + Γ ∘ₗ X = 0 := Iff.rfl

theorem offDiag_le (L : Submodule ℝ (T →ₗ[ℝ] T)) (Γ : T →ₗ[ℝ] T) : offDiag L Γ ≤ L :=
  fun _ h => h.1

theorem anticomm_apply {Γ X : T →ₗ[ℝ] T} (h : X ∘ₗ Γ + Γ ∘ₗ X = 0) (x : T) :
    X (Γ x) = -Γ (X x) := by
  have := LinearMap.congr_fun h x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at this
  exact eq_neg_of_add_eq_zero_left this

/-! ### Eigenspaces of an involution -/

section Involution

variable {Γ : T →ₗ[ℝ] T}

/-- The `-1` eigenspace. -/
abbrev Eneg (Γ : T →ₗ[ℝ] T) : Submodule ℝ T := LinearMap.ker (Γ + LinearMap.id)
/-- The `+1` eigenspace. -/
abbrev Fpos (Γ : T →ₗ[ℝ] T) : Submodule ℝ T := LinearMap.ker (Γ - LinearMap.id)

theorem mem_Eneg {x : T} : x ∈ Eneg Γ ↔ Γ x = -x := by
  simp [Eneg, add_eq_zero_iff_eq_neg]

theorem mem_Fpos {x : T} : x ∈ Fpos Γ ↔ Γ x = x := by
  simp [Fpos, sub_eq_zero]

theorem inner_Fpos_Eneg (hΓ : Γ.IsSymmetric) {x y : T} (hx : x ∈ Fpos Γ) (hy : y ∈ Eneg Γ) :
    ⟪x, y⟫_ℝ = 0 := by
  have h := hΓ x y
  rw [mem_Fpos.mp hx, mem_Eneg.mp hy, inner_neg_right] at h
  linarith

theorem Fpos_inf_Eneg : Fpos Γ ⊓ Eneg Γ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hy⟩
  have h1 : Γ x = x := mem_Fpos.mp hx
  have h2 : Γ x = -x := mem_Eneg.mp hy
  rw [h1] at h2
  have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; simp
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-- The projection onto the `+1` eigenspace, `x ↦ (x + Γ x)/2`. -/
def projF (hsq : ∀ x, Γ (Γ x) = x) : T →ₗ[ℝ] Fpos Γ :=
  ((1 / 2 : ℝ) • (LinearMap.id + Γ)).codRestrict (Fpos Γ) (fun x => by
    rw [mem_Fpos]; simp [hsq, add_comm])

/-- The projection onto the `-1` eigenspace, `x ↦ (x - Γ x)/2`. -/
def projE (hsq : ∀ x, Γ (Γ x) = x) : T →ₗ[ℝ] Eneg Γ :=
  ((1 / 2 : ℝ) • (LinearMap.id - Γ)).codRestrict (Eneg Γ) (fun x => by
    rw [mem_Eneg]; simp [hsq, smul_sub])

theorem projF_add_projE (hsq : ∀ x, Γ (Γ x) = x) (x : T) :
    ((projF hsq x : Fpos Γ) : T) + (projE hsq x : T) = x := by
  simp only [projF, projE, LinearMap.codRestrict_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply]
  module

theorem projF_of_mem (hsq : ∀ x, Γ (Γ x) = x) {x : T} (hx : x ∈ Fpos Γ) :
    (projF hsq x : T) = x := by
  simp only [projF, LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, mem_Fpos.mp hx]
  module

theorem projE_of_mem (hsq : ∀ x, Γ (Γ x) = x) {x : T} (hx : x ∈ Eneg Γ) :
    (projE hsq x : T) = x := by
  simp only [projE, LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, mem_Eneg.mp hx]
  module

theorem projF_of_mem_Eneg (hsq : ∀ x, Γ (Γ x) = x) {x : T} (hx : x ∈ Eneg Γ) :
    (projF hsq x : T) = 0 := by
  simp only [projF, LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, mem_Eneg.mp hx]
  simp

theorem projE_of_mem_Fpos (hsq : ∀ x, Γ (Γ x) = x) {x : T} (hx : x ∈ Fpos Γ) :
    (projE hsq x : T) = 0 := by
  simp only [projE, LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, mem_Fpos.mp hx]
  simp

end Involution

/-! ### Clifford relations -/

variable {L : Submodule ℝ (T →ₗ[ℝ] T)} (hsym : ∀ A ∈ L, A.IsSymmetric)
  (hid : LinearMap.id ∈ L) {k : ℕ} (hi : KernelDim L k) (hii : KernelCover L)

include hsym hid hi hii

/-- **Clifford relations (polarized).** Two traceless members `X, Y` of `L` satisfy
`X Y + Y X = s I` for some real `s`. -/
theorem anticomm_of_traceless {X Y : T →ₗ[ℝ] T} (hX : X ∈ L) (hY : Y ∈ L)
    (tX : LinearMap.trace ℝ T X = 0) (tY : LinearMap.trace ℝ T Y = 0) :
    ∃ s : ℝ, X * Y + Y * X = s • (1 : T →ₗ[ℝ] T) := by
  obtain ⟨c1, -, h1⟩ := sq_of_traceless hsym hid hi hii hX tX
  obtain ⟨c2, -, h2⟩ := sq_of_traceless hsym hid hi hii hY tY
  obtain ⟨c3, -, h3⟩ := sq_of_traceless hsym hid hi hii (L.add_mem hX hY) (by simp [tX, tY])
  refine ⟨c3 - c1 - c2, LinearMap.ext fun x => ?_⟩
  have := h3 x
  simp only [LinearMap.add_apply, map_add, h1, h2] at this
  show X (Y x) + Y (X x) = (c3 - c1 - c2) • x
  rw [sub_smul, sub_smul, ← this]
  abel

/-- Members of `offDiag L Γ` multiply lengths by a constant: `‖X x‖² = c ‖x‖²`. -/
theorem offDiag_norm {Γ X : T →ₗ[ℝ] T} (hX : X ∈ offDiag L Γ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖X x‖ ^ 2 = c * ‖x‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := sq_of_traceless hsym hid hi hii hX.1 hX.2.1
  refine ⟨c, hc, fun x => ?_⟩
  rw [← real_inner_self_eq_norm_sq, hsym _ hX.1, h, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

/-- A member of `offDiag L Γ` vanishing at one nonzero vector is zero. -/
theorem offDiag_eq_zero {Γ X : T →ₗ[ℝ] T} (hX : X ∈ offDiag L Γ) {u : T} (hu : u ≠ 0)
    (hXu : X u = 0) : X = 0 := by
  obtain ⟨c, -, h⟩ := offDiag_norm hsym hid hi hii hX
  have hc : c = 0 := by
    have := h u
    rw [hXu, norm_zero] at this
    have hun : 0 < ‖u‖ ^ 2 := by positivity
    nlinarith
  ext x
  have := h x
  rw [hc, zero_mul] at this
  simpa using this

section Frame

variable {Γ : T →ₗ[ℝ] T} (hΓL : Γ ∈ L) (hsq : ∀ x, Γ (Γ x) = x)
  (htrΓ : LinearMap.trace ℝ T Γ = 0)

include hΓL hsq htrΓ

theorem offDiag_maps_Fpos {X : T →ₗ[ℝ] T} (hX : X ∈ offDiag L Γ) {x : T} (hx : x ∈ Fpos Γ) :
    X x ∈ Eneg Γ := by
  rw [mem_Eneg]
  have := anticomm_apply hX.2.2 x
  rw [mem_Fpos.mp hx] at this
  exact (neg_eq_iff_eq_neg.mpr this).symm

theorem offDiag_maps_Eneg {X : T →ₗ[ℝ] T} (hX : X ∈ offDiag L Γ) {x : T} (hx : x ∈ Eneg Γ) :
    X x ∈ Fpos Γ := by
  rw [mem_Fpos]
  have := anticomm_apply hX.2.2 x
  rw [mem_Eneg.mp hx, map_neg] at this
  exact (neg_inj.mp this).symm

/-- **Decomposition of the pencil.** Every member of `L` is `a I + b Γ + X` with
`X ∈ offDiag L Γ`. -/
theorem decomp {Y : T →ₗ[ℝ] T} (hY : Y ∈ L) :
    ∃ a b : ℝ, ∃ X ∈ offDiag L Γ, Y = a • LinearMap.id + b • Γ + X := by
  have hm := twiceKernel hsym hid hi hii
  have hk := kernelDim_pos hsym hid hi hii
  have hmR : (finrank ℝ T : ℝ) ≠ 0 := by rw [hm]; positivity
  set a := LinearMap.trace ℝ T Y / finrank ℝ T
  set Y' := Y - a • LinearMap.id
  have hY'L : Y' ∈ L := L.sub_mem hY (L.smul_mem a hid)
  have tY' : LinearMap.trace ℝ T Y' = 0 := by
    simp only [Y', map_sub, map_smul, LinearMap.trace_id, smul_eq_mul, a]
    field_simp; ring
  have hΓΓ : Γ * Γ = 1 := LinearMap.ext hsq
  have trΓΓ : LinearMap.trace ℝ T (Γ * Γ) = finrank ℝ T := by rw [hΓΓ, LinearMap.trace_one]
  set b := LinearMap.trace ℝ T (Y' * Γ) / finrank ℝ T
  set X := Y' - b • Γ
  have hXL : X ∈ L := L.sub_mem hY'L (L.smul_mem b hΓL)
  have tX : LinearMap.trace ℝ T X = 0 := by
    simp [X, tY', htrΓ]
  have tXΓ : LinearMap.trace ℝ T (X * Γ) = 0 := by
    simp only [X, sub_mul, smul_mul_assoc, map_sub, map_smul, trΓΓ, smul_eq_mul, b]
    field_simp; ring
  obtain ⟨s, hs⟩ := anticomm_of_traceless hsym hid hi hii hXL hΓL tX htrΓ
  have hs0 : s = 0 := by
    have := congrArg (LinearMap.trace ℝ T) hs
    rw [map_add, LinearMap.trace_mul_comm ℝ Γ X, tXΓ, map_smul, LinearMap.trace_one,
      smul_eq_mul] at this
    rcases mul_eq_zero.mp (by linarith : s * (finrank ℝ T : ℝ) = 0) with h | h
    · exact h
    · exact absurd h hmR
  refine ⟨a, b, X, ⟨hXL, tX, ?_⟩, ?_⟩
  · rw [hs0, zero_smul] at hs
    exact hs
  · simp only [X, Y']; abel

/-- **Uniqueness of the decomposition.** -/
theorem decomp_unique (hk : 0 < k) (hE : finrank ℝ (Eneg Γ) = k) (hF : finrank ℝ (Fpos Γ) = k)
    {a b : ℝ} {X : T →ₗ[ℝ] T} (hX : X ∈ offDiag L Γ)
    (h : a • LinearMap.id + b • Γ + X = 0) : a = 0 ∧ b = 0 ∧ X = 0 := by
  have hsΓ := hsym _ hΓL
  obtain ⟨x, hxF, hx0⟩ : ∃ x ∈ Fpos Γ, x ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro h0; rw [h0, finrank_bot] at hF; omega
  obtain ⟨y, hyE, hy0⟩ : ∃ y ∈ Eneg Γ, y ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro h0; rw [h0, finrank_bot] at hE; omega
  have hx := LinearMap.congr_fun h x
  have hy := LinearMap.congr_fun h y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.zero_apply, mem_Fpos.mp hxF, mem_Eneg.mp hyE] at hx hy
  -- pair with `x` and `y`
  have hXx := offDiag_maps_Fpos hsym hid hi hii hΓL hsq htrΓ hX hxF
  have hXy := offDiag_maps_Eneg hsym hid hi hii hΓL hsq htrΓ hX hyE
  have i1 : ⟪X x, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_Fpos_Eneg hsΓ hxF hXx
  have i2 : ⟪X y, y⟫_ℝ = 0 := inner_Fpos_Eneg hsΓ hXy hyE
  have ex : (a + b) * ‖x‖ ^ 2 = 0 := by
    have := congrArg (fun z => ⟪z, x⟫_ℝ) hx
    simp only [inner_add_left, real_inner_smul_left, i1, inner_zero_left,
      real_inner_self_eq_norm_sq, smul_neg, inner_neg_left] at this
    try simp only [inner_neg_left] at this
    linarith
  have ey : (a - b) * ‖y‖ ^ 2 = 0 := by
    have := congrArg (fun z => ⟪z, y⟫_ℝ) hy
    simp only [inner_add_left, real_inner_smul_left, i2, inner_zero_left,
      real_inner_self_eq_norm_sq, smul_neg, inner_neg_left] at this
    try simp only [inner_neg_left] at this
    linarith
  have hxn : ‖x‖ ^ 2 ≠ 0 := by positivity
  have hyn : ‖y‖ ^ 2 ≠ 0 := by positivity
  have h1 := (mul_eq_zero.mp ex).resolve_right hxn
  have h2 := (mul_eq_zero.mp ey).resolve_right hyn
  have ha : a = 0 := by linarith
  have hb : b = 0 := by linarith
  refine ⟨ha, hb, ?_⟩
  apply offDiag_eq_zero hsym hid hi hii hX hx0
  rw [ha, hb] at hx
  simpa using hx

end Frame

end ProjectiveFaces.Clifford
