module

public import ProjectiveFaces.SpinBasic.Cone

/-!
# The plane of a null matrix and the fibres of `J`

For a nonzero future null matrix `n` (`det n = 0`, `tr n > 0`; these are exactly the `J(s)` with
`s ≠ 0`), the operator `n / tr n` is the orthogonal projection of `C²` onto the plane
`Σ_n = im n = ker n♯`, of real dimension `dim C`. A vector `t` lies in `Σ_n` exactly when
`J(t)` is a nonnegative multiple of `n`, and on `Σ_n` the polarization is
`J(t, u) = ⟨t, u⟩ n / tr n`. In particular the fibre `J⁻¹(n)` is the sphere of radius
`√(tr n)` in `Σ_n`. For `s ≠ 0`, `n'♯ s = 0` only for `n' ∈ ℝ J(s)`, so `ℝ J(s)` is the
`β`-orthogonal complement of `J(s, C²)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.SpinBasic

open CompositionAlgebra

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

theorem nsq_add (t u : C × C) : nsq (t + u) = nsq t + 2 * ip2 t u + nsq u := by
  simp only [nsq, ip2_add_left, ip2_add_right, ip2_symm u t]; ring

theorem nsq_smul (r : ℝ) (t : C × C) : nsq (r • t) = r ^ 2 * nsq t := by
  simp only [nsq, ip2_smul_left, ip2_smul_right]; ring

/-- `J(s)` with `s ≠ 0` is a nonzero future null matrix. -/
theorem det_J_tr_J [Nontrivial C] {s : C × C} (hs : s ≠ 0) : det (J s) = 0 ∧ 0 < tr (J s) :=
  ⟨det_J s, by rw [tr_J]; exact nsq_pos hs⟩

/-- For a null matrix, `n² = (tr n) n`: so `n / tr n` is idempotent (and symmetric by
`act_symm`), the orthogonal projection onto its image. -/
theorem act_act_of_det_eq_zero {n : Herm2 C} (hd : det n = 0) (t : C × C) :
    act n (act n t) = tr n • act n t := by
  rw [act_act, hd, zero_smul, sub_zero]

/-- The plane `Σ_n = ker n♯`. -/
def plane (n : Herm2 C) : Submodule ℝ (C × C) := LinearMap.ker (actL (sharp n))

theorem mem_plane {n : Herm2 C} {t : C × C} : t ∈ plane n ↔ act (sharp n) t = 0 := Iff.rfl

/-- For a nonzero future null `n`, `im n = ker n♯`. -/
theorem range_eq_plane {n : Herm2 C} (hd : det n = 0) (ht : 0 < tr n) :
    LinearMap.range (actL n) = plane n := by
  ext t
  constructor
  · rintro ⟨w, rfl⟩
    rw [mem_plane, actL_apply, act_sharp_act, hd, zero_smul]
  · intro h
    rw [mem_plane, sharp_eq, act_sub_left, act_smul_left, act_one, sub_eq_zero] at h
    refine ⟨(tr n)⁻¹ • t, ?_⟩
    rw [actL_apply, act_smul_right, ← h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- `n♯` is positive semidefinite when `n` is a nonzero future null matrix: the vanishing of
`⟨n♯ t, t⟩` forces `n♯ t = 0`. -/
theorem act_sharp_eq_zero_of_ip2 {n : Herm2 C} (hd : det n = 0) (ht : 0 < tr n) {t : C × C}
    (h : ip2 (act (sharp n) t) t = 0) : act (sharp n) t = 0 := by
  have hsq : nsq (act (sharp n) t) = tr n * ip2 (act (sharp n) t) t := by
    rw [nsq, act_symm, act_act_of_det_eq_zero (by rwa [det_sharp]), tr_sharp, ip2_symm,
      ip2_smul_left, ip2_symm]
  rw [h, mul_zero] at hsq
  exact nsq_eq_zero_iff.mp hsq

/-- **The plane of a null matrix.** For a nonzero future null `n`, `t ∈ Σ_n` iff `J(t)` is a
nonnegative multiple of `n`. -/
theorem mem_plane_iff [Nontrivial C] {n : Herm2 C} (hd : det n = 0) (ht : 0 < tr n)
    (t : C × C) : t ∈ plane n ↔ ∃ c : ℝ, 0 ≤ c ∧ J t = c • n := by
  constructor
  · intro h
    rw [mem_plane] at h
    obtain ⟨a, b, z⟩ := n
    obtain ⟨x, y⟩ := t
    simp only [det, tr] at hd ht
    simp only [act, sharp, cstar_neg, neg_mul] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hz := nf_nonneg z
    rcases lt_or_ge 0 a with ha | ha
    · have hy : y = (1 / a) • (z * x) := by
        have : a • y = z * x := by linear_combination (norm := module) h2
        rw [← this, smul_smul, one_div, inv_mul_cancel₀ ha.ne', one_smul]
      refine ⟨nf x / a, div_nonneg (nf_nonneg x) ha.le, ?_⟩
      subst hy
      ext
      · simp only [J, Prod.smul_mk, smul_eq_mul]; field_simp
      · simp only [J, Prod.smul_mk, smul_eq_mul, nf_smul, comp]
        have : a * b = nf z := by linarith
        field_simp; rw [← this]; ring
      · simp only [J, Prod.smul_mk, smul_mul_assoc, mul_mul_cstar_right, smul_smul]
        field_simp
    · have hb : 0 < b := by nlinarith
      have ha0 : a = 0 := by nlinarith
      subst ha0
      have hz0 : z = 0 := nf_eq_zero_iff.mp (by linarith)
      subst hz0
      have hx : x = 0 := by
        have : b • x = 0 := by simpa using h1
        exact (smul_eq_zero.mp this).resolve_left hb.ne'
      subst hx
      refine ⟨nf y / b, div_nonneg (nf_nonneg y) hb.le, ?_⟩
      ext
      · simp [J, nf_eq_ip]
      · simp only [J, Prod.smul_mk, smul_eq_mul]; field_simp
      · simp [J]
  · rintro ⟨c, -, hc⟩
    apply act_sharp_eq_zero_of_ip2 hd ht
    rw [← two_beta_Jpair, Jpair_self, hc, beta_smul_right, beta_self, hd]; ring

/-- On `Σ_n`, `J(t) = (|t|² / tr n) n`. -/
theorem J_of_mem_plane [Nontrivial C] {n : Herm2 C} (hd : det n = 0) (ht : 0 < tr n)
    {t : C × C} (h : t ∈ plane n) : J t = (nsq t / tr n) • n := by
  obtain ⟨c, -, hc⟩ := (mem_plane_iff hd ht t).mp h
  have htr : nsq t = c * tr n := by rw [← tr_J, hc, tr_smul]
  rw [hc, htr, mul_div_cancel_right₀ _ ht.ne']

/-- **Polarization on the plane.** For `t, u ∈ Σ_n`, `J(t, u) = ⟨t, u⟩ n / tr n`. -/
theorem Jpair_of_mem_plane [Nontrivial C] {n : Herm2 C} (hd : det n = 0) (ht : 0 < tr n)
    {t u : C × C} (htm : t ∈ plane n) (hum : u ∈ plane n) :
    Jpair t u = (ip2 t u / tr n) • n := by
  have h := J_add t u
  rw [J_of_mem_plane hd ht htm, J_of_mem_plane hd ht hum,
    J_of_mem_plane hd ht (Submodule.add_mem _ htm hum), nsq_add] at h
  linear_combination (norm := module) (-(1 / 2 : ℝ)) • h

/-- The plane `Σ_n` of a nonzero future null matrix has real dimension `dim C`. -/
theorem finrank_plane [Nontrivial C] {n : Herm2 C} (hd : det n = 0) (ht : 0 < tr n) :
    Module.finrank ℝ (plane n) = Module.finrank ℝ C := by
  obtain ⟨a, b, z⟩ := n
  simp only [det, tr] at hd ht
  have hz := nf_nonneg z
  rcases lt_or_ge 0 a with ha | ha
  · let f : C →ₗ[ℝ] C × C :=
      { toFun := fun x => (x, (1 / a) • (z * x))
        map_add' := fun x x' => by ext <;> simp [mul_add]
        map_smul' := fun r x => by ext <;> simp [mul_smul_comm, smul_comm r] }
    have hinj : Function.Injective f := fun x x' h => congrArg Prod.fst h
    have hr : LinearMap.range f = plane (a, b, z) := by
      ext ⟨x, y⟩
      rw [mem_plane]
      simp only [LinearMap.mem_range, f, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq, act,
        sharp, cstar_neg, neg_mul, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨x', rfl, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [mul_smul_comm, cstar_mul_mul_left, smul_smul, ← sub_eq_add_neg, ← sub_smul]
          have : b - 1 / a * nf z = 0 := by field_simp; linarith
          rw [this, zero_smul]
        · rw [smul_smul, mul_one_div_cancel ha.ne', one_smul]; abel
      · rintro ⟨-, h2⟩
        refine ⟨x, rfl, ?_⟩
        have : a • y = z * x := by
          linear_combination (norm := module) h2
        rw [← this, smul_smul, one_div, inv_mul_cancel₀ ha.ne', one_smul]
    rw [← hr, LinearMap.finrank_range_of_inj hinj]
  · have hb : 0 < b := by nlinarith
    have ha0 : a = 0 := by nlinarith
    subst ha0
    have hz0 : z = 0 := nf_eq_zero_iff.mp (by linarith)
    subst hz0
    have hr : LinearMap.range (LinearMap.inr ℝ C C) = plane ((0 : ℝ), b, (0 : C)) := by
      ext ⟨x, y⟩
      rw [mem_plane]
      simp only [LinearMap.mem_range, LinearMap.inr_apply, Prod.mk.injEq, act, sharp, neg_zero,
        cstar_zero, zero_mul, add_zero, zero_smul, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
        mul_zero, zero_add, and_true]
      constructor
      · rintro ⟨y', rfl, rfl⟩; simp
      · intro h
        exact ⟨y, ((smul_eq_zero.mp h).resolve_left hb.ne').symm, rfl⟩
    rw [← hr, LinearMap.finrank_range_of_inj LinearMap.inr_injective]

/-- **The fibre of `J`.** Over a nonzero future null `n`, `J(t) = n` exactly when `t ∈ Σ_n` and
`|t|² = tr n`: a round sphere of radius `√(tr n)` in the `dim C`-dimensional plane `Σ_n`. -/
theorem fibre [Nontrivial C] {n : Herm2 C} (hd : det n = 0) (ht : 0 < tr n) (t : C × C) :
    J t = n ↔ t ∈ plane n ∧ nsq t = tr n := by
  constructor
  · intro h
    refine ⟨(mem_plane_iff hd ht t).mpr ⟨1, zero_le_one, by rw [h, one_smul]⟩, ?_⟩
    rw [← tr_J, h]
  · rintro ⟨hm, hn⟩
    rw [J_of_mem_plane hd ht hm, hn, div_self ht.ne', one_smul]

/-- `J(s, n w) = ⟨s, w⟩ n` for `n = J(s)`. -/
theorem Jpair_act [Nontrivial C] (s w : C × C) : Jpair s (act (J s) w) = ip2 s w • J s := by
  rcases eq_or_ne s 0 with rfl | hs
  · ext <;> simp [Jpair, ip2]
  obtain ⟨hd, ht⟩ := det_J_tr_J hs
  have hsm : s ∈ plane (J s) := (mem_plane_iff hd ht s).mpr ⟨1, zero_le_one, by rw [one_smul]⟩
  have hwm : act (J s) w ∈ plane (J s) := by
    rw [← range_eq_plane hd ht]; exact ⟨w, rfl⟩
  rw [Jpair_of_mem_plane hd ht hsm hwm, ← act_symm, act_J_self, ip2_smul_left, ← tr_J,
    mul_div_cancel_left₀ _ ht.ne']

/-- **Annihilator of `s`.** For `s ≠ 0`, `n'♯ s = 0` exactly for `n' ∈ ℝ J(s)`. -/
theorem act_sharp_eq_zero_iff [Nontrivial C] {s : C × C} (hs : s ≠ 0) (n' : Herm2 C) :
    act (sharp n') s = 0 ↔ ∃ c : ℝ, n' = c • J s := by
  constructor
  · intro h
    have hdet : det n' = 0 := by
      have := act_act_sharp n' s
      rw [h, act_zero_right] at this
      exact ((smul_eq_zero.mp this.symm).resolve_right hs)
    -- reduce to `n' = ± J t`
    have key : ∀ t : C × C, act (sharp (J t)) s = 0 → ∃ c : ℝ, J t = c • J s := by
      intro t ht0
      rcases eq_or_ne t 0 with rfl | htz
      · exact ⟨0, by simp⟩
      obtain ⟨hd, htr⟩ := det_J_tr_J htz
      obtain ⟨c, -, hc⟩ := (mem_plane_iff hd htr s).mp ht0
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact hs (J_eq_zero_iff.mp hc)
      exact ⟨c⁻¹, by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
    obtain ⟨t, rfl | rfl⟩ := (nullParam n').mp hdet
    · exact key t h
    · rw [sharp_neg, act_neg_left, neg_eq_zero] at h
      obtain ⟨c, hc⟩ := key t h
      exact ⟨-c, by rw [hc, neg_smul]⟩
  · rintro ⟨c, rfl⟩
    rw [sharp_smul, act_smul_left, act_sharp_J_self, smul_zero]

/-- **The `β`-orthogonal complement.** For `s ≠ 0`, `n'` is `β`-orthogonal to every
`J(s, t)` exactly when `n' ∈ ℝ J(s)`. -/
theorem beta_Jpair_eq_zero_iff [Nontrivial C] {s : C × C} (hs : s ≠ 0) (n' : Herm2 C) :
    (∀ t : C × C, beta n' (Jpair s t) = 0) ↔ ∃ c : ℝ, n' = c • J s := by
  rw [← act_sharp_eq_zero_iff hs]
  constructor
  · intro h
    apply eq_of_ip2_eq
    intro w
    rw [ip2_zero_left, ← two_beta_Jpair, h w, mul_zero]
  · intro h t
    have := two_beta_Jpair n' s t
    rw [h, ip2_zero_left] at this
    linarith

end ProjectiveFaces.SpinBasic

end
