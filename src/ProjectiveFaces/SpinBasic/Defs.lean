module

public import CompositionAlgebras.Composition.Defs

/-!
# Two-by-two Hermitian matrices over a composition algebra

Let `C` be a real composition algebra (in the sense of `CompositionAlgebra`: unital, not
necessarily associative, with a positive definite multiplicative norm form). This file sets up
the real vector space `Herm₂(C) = ℝ × ℝ × C` of Hermitian matrices
`n = [[a, z̄], [z, b]]`, recorded as the triple `(a, b, z)`, together with

* the determinant `det n = a b - |z|²`, the trace `tr n = a + b` and its polarization `beta`;
* the adjugate `n♯ = (tr n) I - n = (b, a, -z)`;
* the action of `n` on the column space `C²` by left multiplication,
  `n (x, y) = (a x + z̄ y, z x + b y)`, and the real inner product on `C²`;
* the quadratic map `J (x, y) = s s* = [[|x|², x ȳ], [y x̄, |y|²]]`, recorded as
  `(|x|², |y|², y x̄)`, and its polarization `Jpair`.

The identities proved here are the algebraic part of the two-by-two lemma: symmetry of the
action, `n n♯ = n♯ n = (det n) I`, `2 β(n, J(s,t)) = ⟨n♯ s, t⟩` and `J(s) s = |s|² s`.
They use only the composition law, through the adjoint identities
`⟨z x, y⟩ = ⟨x, z̄ y⟩ = ⟨z, y x̄⟩` and alternativity (Baez, *The octonions*, Bull. AMS 2002,
§1.1 and §2.2), so they hold uniformly for ℝ, ℂ, ℍ and the octonions.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.SpinBasic

open CompositionAlgebra

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

/-! ### Auxiliary composition-algebra identities -/

/-- `z̄ (z x) = |z|² x`. -/
theorem cstar_mul_mul_left (z x : C) : cstar z * (z * x) = nf z • x := by
  have h : cstar z * (z * x) = (2 * ip z 1) • (z * x) - z * (z * x) := by
    simp [cstar_apply, sub_mul, smul_mul_assoc]
  rw [h, left_alternative, sq_eq]
  simp only [sub_mul, smul_mul_assoc, one_mul]
  module

/-- `z (z̄ y) = |z|² y`. -/
theorem mul_cstar_mul_left (z y : C) : z * (cstar z * y) = nf z • y := by
  have h : z * (cstar z * y) = (2 * ip z 1) • (z * y) - z * (z * y) := by
    simp [cstar_apply, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
  rw [h, left_alternative, sq_eq]
  simp only [sub_mul, smul_mul_assoc, one_mul]
  module

/-- `(y x̄) x = |x|² y`. -/
theorem mul_cstar_mul_right (y x : C) : (y * cstar x) * x = nf x • y := by
  have h : (y * cstar x) * x = (2 * ip x 1) • (y * x) - (y * x) * x := by
    simp [cstar_apply, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
  rw [h, right_alternative, sq_eq]
  simp only [mul_sub, mul_smul_comm, mul_one]
  module

/-- `(y x) x̄ = |x|² y`. -/
theorem mul_mul_cstar_right (y x : C) : (y * x) * cstar x = nf x • y := by
  have h : (y * x) * cstar x = (2 * ip x 1) • (y * x) - (y * x) * x := by
    simp [cstar_apply, mul_sub, mul_smul_comm]
  rw [h, right_alternative, sq_eq]
  simp only [mul_sub, mul_smul_comm, mul_one]
  module

/-- `⟨z̄ y, x⟩ = ⟨z, y x̄⟩`. -/
theorem ip_cstar_mul (z y x : C) : ip (cstar z * y) x = ip z (y * cstar x) := by
  rw [ip_symm, ← ip_mul_adj_left, ip_mul_adj_right]

/-- Cauchy–Schwarz for the norm form: `⟨z, w⟩² ≤ |z|² |w|²`. -/
theorem ip_sq_le (z w : C) : ip z w ^ 2 ≤ nf z * nf w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [nf]
  have hpos := nf_pos hw
  have h := nf_nonneg (nf w • z - ip z w • w)
  rw [nf_sub, nf_smul, nf_smul] at h
  simp only [ip_smul_left, ip_smul_right] at h
  have : 0 ≤ nf w * (nf z * nf w - ip z w ^ 2) := by nlinarith
  nlinarith [(mul_nonneg_iff_of_pos_left hpos).mp this]

/-! ### The space `Herm₂(C)` -/

variable (C) in
/-- Real two-by-two Hermitian matrices `[[a, z̄], [z, b]]` over `C`, recorded as `(a, b, z)`. -/
abbrev Herm2 : Type _ := ℝ × ℝ × C

/-- The determinant `det n = a b - |z|²`, a Lorentzian quadratic form. -/
def det (n : Herm2 C) : ℝ := n.1 * n.2.1 - nf n.2.2

/-- The trace `tr n = a + b`. -/
def tr (n : Herm2 C) : ℝ := n.1 + n.2.1

/-- The polarization of the determinant, `β(n, m) = (a b' + a' b)/2 - ⟨z, z'⟩`, so that
`β(n, n) = det n`. -/
def beta (n m : Herm2 C) : ℝ := (n.1 * m.2.1 + m.1 * n.2.1) / 2 - ip n.2.2 m.2.2

/-- The adjugate `n♯ = (tr n) I - n`, that is `(b, a, -z)`. -/
def sharp (n : Herm2 C) : Herm2 C := (n.2.1, n.1, -n.2.2)

/-- The identity matrix. -/
def one : Herm2 C := (1, 1, 0)

/-- The real inner product on `C²`: `⟨(x, y), (x', y')⟩ = ⟨x, x'⟩ + ⟨y, y'⟩`. -/
def ip2 (s t : C × C) : ℝ := ip s.1 t.1 + ip s.2 t.2

/-- The squared length `|s|² = ⟨s, s⟩` on `C²`. -/
def nsq (s : C × C) : ℝ := ip2 s s

/-- The action of `n = [[a, z̄], [z, b]]` on a column `(x, y)` by left multiplication:
`(a x + z̄ y, z x + b y)`. -/
def act (n : Herm2 C) (s : C × C) : C × C :=
  (n.1 • s.1 + cstar n.2.2 * s.2, n.2.2 * s.1 + n.2.1 • s.2)

/-- The quadratic map `J (x, y) = s s* = [[|x|², x ȳ], [y x̄, |y|²]]`. -/
def J (s : C × C) : Herm2 C := (nf s.1, nf s.2, s.2 * cstar s.1)

/-- The polarization `J(s, t) = (J(s + t) - J(s) - J(t)) / 2`, written out. -/
def Jpair (s t : C × C) : Herm2 C :=
  (ip s.1 t.1, ip s.2 t.2, (1 / 2 : ℝ) • (s.2 * cstar t.1 + t.2 * cstar s.1))

/-! ### Linearity -/

theorem cstar_mul_left (r : ℝ) (z y : C) : cstar (r • z) * y = r • (cstar z * y) := by
  rw [cstar_smul, smul_mul_assoc]

/-- The action as a real linear map of `C²`. -/
def actL (n : Herm2 C) : (C × C) →ₗ[ℝ] (C × C) where
  toFun := act n
  map_add' s t := by
    simp only [act, Prod.fst_add, Prod.snd_add, smul_add, mul_add]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  map_smul' r s := by
    simp only [act, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk, smul_add,
      mul_smul_comm, smul_comm r]

@[simp] theorem actL_apply (n : Herm2 C) (s : C × C) : actL n s = act n s := rfl

theorem act_add_left (n m : Herm2 C) (s : C × C) : act (n + m) s = act n s + act m s := by
  ext <;> simp only [act, Prod.fst_add, Prod.snd_add, cstar_add, add_smul, add_mul] <;> abel

theorem act_smul_left (r : ℝ) (n : Herm2 C) (s : C × C) : act (r • n) s = r • act n s := by
  ext <;> simp only [act, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cstar_mul_left,
    smul_add, smul_mul_assoc, mul_smul]

theorem act_neg_left (n : Herm2 C) (s : C × C) : act (-n) s = -act n s := by
  have := act_smul_left (-1) n s
  simpa using this

theorem act_sub_left (n m : Herm2 C) (s : C × C) : act (n - m) s = act n s - act m s := by
  rw [sub_eq_add_neg, act_add_left, act_neg_left, sub_eq_add_neg]

theorem act_add_right (n : Herm2 C) (s t : C × C) : act n (s + t) = act n s + act n t :=
  (actL n).map_add s t

theorem act_smul_right (n : Herm2 C) (r : ℝ) (s : C × C) : act n (r • s) = r • act n s :=
  (actL n).map_smul r s

theorem act_sub_right (n : Herm2 C) (s t : C × C) : act n (s - t) = act n s - act n t :=
  (actL n).map_sub s t

@[simp] theorem act_zero_right (n : Herm2 C) : act n (0 : C × C) = 0 := (actL n).map_zero

@[simp] theorem act_zero_left (s : C × C) : act (0 : Herm2 C) s = 0 := by
  ext <;> simp [act]

@[simp] theorem act_one (s : C × C) : act (one : Herm2 C) s = s := by
  ext <;> simp [act, one]

theorem sharp_add (n m : Herm2 C) : sharp (n + m) = sharp n + sharp m := by
  ext <;> simp [sharp, add_comm]

theorem sharp_smul (r : ℝ) (n : Herm2 C) : sharp (r • n) = r • sharp n := by
  ext <;> simp [sharp]

theorem sharp_neg (n : Herm2 C) : sharp (-n) = -sharp n := by
  ext <;> simp [sharp]

@[simp] theorem sharp_sharp (n : Herm2 C) : sharp (sharp n) = n := by
  ext <;> simp [sharp]

@[simp] theorem sharp_one : sharp (one : Herm2 C) = one := by
  ext <;> simp [sharp, one]

/-- The adjugate as a real linear map. -/
def sharpL : Herm2 C →ₗ[ℝ] Herm2 C where
  toFun := sharp
  map_add' := sharp_add
  map_smul' := sharp_smul

theorem sharp_eq (n : Herm2 C) : sharp n = tr n • one - n := by
  ext <;> simp [sharp, tr, one]

/-- The trace as a real linear functional. -/
def trL : Herm2 C →ₗ[ℝ] ℝ where
  toFun := tr
  map_add' n m := by simp only [tr, Prod.fst_add, Prod.snd_add]; ring
  map_smul' r n := by simp only [tr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; simp; ring

theorem tr_add (n m : Herm2 C) : tr (n + m) = tr n + tr m := trL.map_add n m
theorem tr_smul (r : ℝ) (n : Herm2 C) : tr (r • n) = r * tr n := trL.map_smul r n
theorem tr_neg (n : Herm2 C) : tr (-n) = -tr n := trL.map_neg n
@[simp] theorem tr_sharp (n : Herm2 C) : tr (sharp n) = tr n := by
  simp [tr, sharp, add_comm]
@[simp] theorem tr_one : tr (one : Herm2 C) = 2 := by norm_num [tr, one]

@[simp] theorem det_sharp (n : Herm2 C) : det (sharp n) = det n := by
  simp [det, sharp, mul_comm]

@[simp] theorem det_one : det (one : Herm2 C) = 1 := by simp [det, one, nf]

theorem beta_symm (n m : Herm2 C) : beta n m = beta m n := by
  simp only [beta, ip_symm n.2.2]; ring

theorem beta_self (n : Herm2 C) : beta n n = det n := by
  simp only [beta, det, nf_eq_ip]; ring

theorem det_add (n m : Herm2 C) : det (n + m) = det n + 2 * beta n m + det m := by
  simp only [det, beta, Prod.fst_add, Prod.snd_add, nf_add]; ring

theorem det_smul (r : ℝ) (n : Herm2 C) : det (r • n) = r ^ 2 * det n := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, nf_smul]; ring

theorem det_neg (n : Herm2 C) : det (-n) = det n := by
  simp [det]

theorem beta_add_right (n m m' : Herm2 C) : beta n (m + m') = beta n m + beta n m' := by
  simp only [beta, Prod.fst_add, Prod.snd_add, ip_add_right]; ring

theorem beta_smul_right (n m : Herm2 C) (r : ℝ) : beta n (r • m) = r * beta n m := by
  simp only [beta, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ip_smul_right]; ring

/-- `det (n + ε I) = det n + ε tr n + ε²`. -/
theorem det_add_smul_one (n : Herm2 C) (ε : ℝ) :
    det (n + ε • one) = det n + ε * tr n + ε ^ 2 := by
  simp only [det, tr, one, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one,
    smul_zero, add_zero]; ring

/-! ### Inner product on `C²` -/

theorem ip2_symm (s t : C × C) : ip2 s t = ip2 t s := by
  simp only [ip2, ip_symm s.1, ip_symm s.2]

theorem ip2_add_left (s s' t : C × C) : ip2 (s + s') t = ip2 s t + ip2 s' t := by
  simp only [ip2, Prod.fst_add, Prod.snd_add, ip_add_left]; ring

theorem ip2_add_right (s t t' : C × C) : ip2 s (t + t') = ip2 s t + ip2 s t' := by
  simp only [ip2, Prod.fst_add, Prod.snd_add, ip_add_right]; ring

theorem ip2_smul_left (r : ℝ) (s t : C × C) : ip2 (r • s) t = r * ip2 s t := by
  simp only [ip2, Prod.smul_fst, Prod.smul_snd, ip_smul_left]; ring

theorem ip2_smul_right (r : ℝ) (s t : C × C) : ip2 s (r • t) = r * ip2 s t := by
  simp only [ip2, Prod.smul_fst, Prod.smul_snd, ip_smul_right]; ring

theorem ip2_sub_left (s s' t : C × C) : ip2 (s - s') t = ip2 s t - ip2 s' t := by
  simp only [ip2, Prod.fst_sub, Prod.snd_sub, ip_sub_left]; ring

@[simp] theorem ip2_zero_left (t : C × C) : ip2 0 t = 0 := by simp [ip2]
@[simp] theorem ip2_zero_right (t : C × C) : ip2 t 0 = 0 := by simp [ip2]

theorem nsq_eq (s : C × C) : nsq s = nf s.1 + nf s.2 := rfl

theorem nsq_nonneg (s : C × C) : 0 ≤ nsq s := by
  rw [nsq_eq]; exact add_nonneg (nf_nonneg _) (nf_nonneg _)

theorem nsq_eq_zero_iff {s : C × C} : nsq s = 0 ↔ s = 0 := by
  constructor
  · intro h
    rw [nsq_eq] at h
    have h1 := nf_nonneg s.1
    have h2 := nf_nonneg s.2
    have e1 : nf s.1 = 0 := by linarith
    have e2 : nf s.2 = 0 := by linarith
    exact Prod.ext (nf_eq_zero_iff.mp e1) (nf_eq_zero_iff.mp e2)
  · rintro rfl; simp [nsq_eq, nf]

theorem nsq_pos {s : C × C} (hs : s ≠ 0) : 0 < nsq s :=
  lt_of_le_of_ne (nsq_nonneg s) (fun h => hs (nsq_eq_zero_iff.mp h.symm))

/-- The inner product on `C²` separates points. -/
theorem eq_of_ip2_eq {s t : C × C} (h : ∀ w, ip2 s w = ip2 t w) : s = t := by
  have h0 : nsq (s - t) = 0 := by
    rw [nsq, ip2_sub_left, h, sub_self]
  exact sub_eq_zero.mp (nsq_eq_zero_iff.mp h0)

/-! ### The identities of the two-by-two lemma -/

/-- Every `n` acts on `C²` as a symmetric operator. -/
theorem act_symm (n : Herm2 C) (s t : C × C) : ip2 (act n s) t = ip2 s (act n t) := by
  obtain ⟨a, b, z⟩ := n
  obtain ⟨x, y⟩ := s
  obtain ⟨x', y'⟩ := t
  simp only [ip2, act, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right]
  have h1 : ip (cstar z * y) x' = ip y (z * x') := by
    rw [ip_symm, ← ip_mul_adj_left, ip_symm]
  have h2 : ip (z * x) y' = ip x (cstar z * y') := ip_mul_adj_left z x y'
  rw [h1, h2]; ring

/-- `n n♯ = (det n) I`. -/
theorem act_act_sharp (n : Herm2 C) (s : C × C) : act n (act (sharp n) s) = det n • s := by
  obtain ⟨a, b, z⟩ := n
  obtain ⟨x, y⟩ := s
  simp only [act, sharp, det, cstar_neg, neg_mul]
  ext <;> simp only [Prod.smul_mk, Prod.smul_fst, Prod.smul_snd]
  · simp only [smul_add, smul_neg, mul_add, mul_neg, mul_smul_comm, cstar_mul_mul_left, smul_smul,
      sub_smul]
    module
  · simp only [smul_add, smul_neg, mul_add, mul_neg, mul_smul_comm, mul_cstar_mul_left, smul_smul,
      sub_smul]
    module

/-- `n♯ n = (det n) I`. -/
theorem act_sharp_act (n : Herm2 C) (s : C × C) : act (sharp n) (act n s) = det n • s := by
  have := act_act_sharp (sharp n) s
  rwa [sharp_sharp, det_sharp] at this

/-- `n² = (tr n) n - (det n) I`. -/
theorem act_act (n : Herm2 C) (s : C × C) : act n (act n s) = tr n • act n s - det n • s := by
  have h : act n (act (sharp n) s) = det n • s := act_act_sharp n s
  rw [sharp_eq, act_sub_left, act_smul_left, act_one, act_sub_right, act_smul_right] at h
  rw [← h]
  abel

/-- `2 β(n, J(s, t)) = ⟨n♯ s, t⟩`. -/
theorem two_beta_Jpair (n : Herm2 C) (s t : C × C) :
    2 * beta n (Jpair s t) = ip2 (act (sharp n) s) t := by
  obtain ⟨a, b, z⟩ := n
  obtain ⟨x, y⟩ := s
  obtain ⟨x', y'⟩ := t
  simp only [beta, Jpair, ip2, act, sharp, ip_add_left, ip_add_right, ip_smul_left,
    ip_smul_right, cstar_neg, neg_mul, ip_neg_left, ip_neg_right]
  rw [ip_cstar_mul, ip_mul_adj_right z x y']
  ring

/-- `J(s) s = |s|² s`. -/
theorem act_J_self [Nontrivial C] (s : C × C) : act (J s) s = nsq s • s := by
  obtain ⟨x, y⟩ := s
  simp only [act, J, nsq_eq, cstar_mul, cstar_cstar]
  ext <;> simp only [Prod.smul_mk, Prod.smul_fst, Prod.smul_snd]
  · simp only [mul_cstar_mul_right]; module
  · simp only [mul_cstar_mul_right]; module

/-! ### Basic properties of `J` -/

theorem Jpair_symm (s t : C × C) : Jpair s t = Jpair t s := by
  simp only [Jpair, ip_symm s.1, ip_symm s.2, add_comm (s.2 * cstar t.1)]

theorem Jpair_self (s : C × C) : Jpair s s = J s := by
  ext <;> simp only [Jpair, J, nf_eq_ip]
  rw [← two_smul ℝ (s.2 * cstar s.1), smul_smul]; norm_num

theorem J_add (s t : C × C) : J (s + t) = J s + (2 : ℝ) • Jpair s t + J t := by
  obtain ⟨x, y⟩ := s
  obtain ⟨x', y'⟩ := t
  ext
  · simp [J, Jpair, nf_add]
  · simp [J, Jpair, nf_add]
  · simp only [J, Jpair, Prod.fst_add, Prod.snd_add, cstar_add, mul_add, add_mul,
      Prod.smul_mk, smul_smul, Prod.snd_add, Prod.mk_add_mk]
    norm_num; abel

theorem J_smul (r : ℝ) (s : C × C) : J (r • s) = r ^ 2 • J s := by
  ext <;> simp [J, nf_smul, cstar_smul, smul_mul_assoc, mul_smul_comm, smul_smul, sq]

@[simp] theorem J_neg (s : C × C) : J (-s) = J s := by
  have := J_smul (-1) s
  simpa using this

@[simp] theorem J_zero : J (0 : C × C) = 0 := by
  have := J_smul 0 (0 : C × C)
  simpa using this

theorem Jpair_add_right (s t t' : C × C) : Jpair s (t + t') = Jpair s t + Jpair s t' := by
  ext
  · simp [Jpair]
  · simp [Jpair]
  · simp only [Jpair, Prod.fst_add, Prod.snd_add, cstar_add, mul_add, add_mul, smul_add]
    abel

theorem Jpair_smul_right (s t : C × C) (r : ℝ) : Jpair s (r • t) = r • Jpair s t := by
  ext
  · simp [Jpair]
  · simp [Jpair]
  · simp only [Jpair, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, cstar_smul, mul_smul_comm,
      smul_mul_assoc, smul_add, smul_comm r]

/-- The polarization `J(·, ·)` as a symmetric real bilinear map. -/
def JpairBil : (C × C) →ₗ[ℝ] (C × C) →ₗ[ℝ] Herm2 C :=
  LinearMap.mk₂ ℝ Jpair
    (fun s s' t => by rw [Jpair_symm, Jpair_add_right, Jpair_symm t, Jpair_symm t])
    (fun r s t => by rw [Jpair_symm, Jpair_smul_right, Jpair_symm])
    Jpair_add_right (fun r s t => Jpair_smul_right s t r)

@[simp] theorem JpairBil_apply (s t : C × C) : JpairBil s t = Jpair s t := rfl

theorem tr_J (s : C × C) : tr (J s) = nsq s := rfl

theorem tr_Jpair (s t : C × C) : tr (Jpair s t) = ip2 s t := rfl

theorem det_J [Nontrivial C] (s : C × C) : det (J s) = 0 := by
  simp only [det, J, comp, nf_cstar]; ring

theorem J_eq_zero_iff {s : C × C} : J s = 0 ↔ s = 0 := by
  constructor
  · intro h
    have : nsq s = 0 := by rw [← tr_J, h]; simp [tr]
    exact nsq_eq_zero_iff.mp this
  · rintro rfl; exact J_zero

/-- `J(s)♯ s = 0`. -/
theorem act_sharp_J_self [Nontrivial C] (s : C × C) : act (sharp (J s)) s = 0 := by
  rw [sharp_eq, act_sub_left, act_smul_left, act_one, act_J_self, tr_J, sub_self]

end ProjectiveFaces.SpinBasic

end
