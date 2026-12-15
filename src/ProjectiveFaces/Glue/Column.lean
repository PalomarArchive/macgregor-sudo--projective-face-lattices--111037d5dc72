module

public import ProjectiveFaces.Glue.Free

/-!
# The minor identities on three frame indices

Proof of Theorem 5.2, induction step. For frame indices `i < j < k` and an extreme point `x` of
`K` outside `F_{[n] ∖ {i, j, k}}`, deleting the other frame entries
(`ProjectiveFaces.Compression.projectExtreme`) moves `(1, x)` to a positive multiple of the lift of
an extreme point of the plane face `F_{ijk}`, whose array of order three is rank one
(`tripleGlued`). Hence the array of order three of `x` itself satisfies the minor identities of
Lemma 2.7 (`tripleMinors`), and in particular `x_i x_k = |S(x_{ik})|²`,
`x_j x_k = |T(x_{jk})|²` and `x_k F(x_{ij}) = S(x_{ik}) T(x_{jk})` (`tripleRel`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Glue

open Set Module Order
open ProjectiveFacesTargets (U Flat Face Coef Mat cmul cconj coef Idem PosCone Allowed)
open ProjectiveFaces.Homogeneous ProjectiveFaces.Incidence ProjectiveFaces.Frame
  ProjectiveFaces.Compression ProjectiveFaces.Minors ProjectiveFaces.Herm ProjectiveFaces.Scalar
open ProjectiveFaces.Projection (spanLift)
open ProjectiveFaces.PlaneMap (upperMat)

set_option linter.unusedSectionVars false

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}
  {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {e : Fin n → U N} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}

/-- A linear map injective onto `coef d`, as a linear equivalence onto `coefSub d`. -/
def ontoEquiv {M : Type*} [AddCommGroup M] [Module ℝ M] {d : ℕ} (L : M →ₗ[ℝ] Coef)
    (hL : Function.Injective L ∧ Set.range L = coef d) : M ≃ₗ[ℝ] coefSub d :=
  (LinearEquiv.ofInjective L hL.1).trans (LinearEquiv.ofEq _ _ (by
    ext z; rw [LinearMap.mem_range, ← Set.mem_range, hL.2]; rfl))

@[simp] theorem ontoEquiv_apply {M : Type*} [AddCommGroup M] [Module ℝ M] {d : ℕ}
    (L : M →ₗ[ℝ] Coef) (hL : Function.Injective L ∧ Set.range L = coef d) (x : M) :
    (ontoEquiv L hL x : Coef) = L x := rfl

theorem finrank_of_onto {M : Type*} [AddCommGroup M] [Module ℝ M] {d : ℕ}
    (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) (L : M →ₗ[ℝ] Coef)
    (hL : Function.Injective L ∧ Set.range L = coef d) : finrank ℝ M = d :=
  (ontoEquiv L hL).finrank_eq.trans (subalgebra hd).1

/-- The minor identities of an array of order three give its three relations through the last
index. -/
theorem upperMat_rel {c : Fin 3 → ℝ} {w u v : Coef} (h : MinorEqs (upperMat c w u v)) :
    c 0 * c 2 = csq u ∧ c 1 * c 2 = csq v ∧ c 2 • w = cmul u (cconj v) := by
  have h1 := h.1 (0 : Fin 3) 2
  have h2 := h.1 (1 : Fin 3) 2
  have h3 := h.2 (0 : Fin 3) 1 2
  have e0 : upperMat c w u v 0 0 = c 0 • cone := rfl
  have e1 : upperMat c w u v 1 1 = c 1 • cone := rfl
  have e2 : upperMat c w u v 2 2 = c 2 • cone := rfl
  have e01 : upperMat c w u v 0 1 = w := rfl
  have e02 : upperMat c w u v 0 2 = u := rfl
  have e12 : upperMat c w u v 1 2 = v := rfl
  have e21 : upperMat c w u v 2 1 = cconj v := rfl
  rw [e0, e2, e02, re_smul_cone, re_smul_cone] at h1
  rw [e1, e2, e12, re_smul_cone, re_smul_cone] at h2
  rw [e2, e01, e02, e21, re_smul_cone] at h3
  exact ⟨h1, h2, h3⟩

theorem tmat_restrict {i j k : Fin n} (hij : i < j) (hik : i < k) (hjk : j < k)
    (F : sideSp hf p a i j →ₗ[ℝ] Coef) (S : sideSp hf p a i k →ₗ[ℝ] Coef)
    (T : sideSp hf p a j k →ₗ[ℝ] Coef) (v : FrameDom hf p a) :
    tmat hij hik hjk F S T (restrictCoords hf p a {i, j, k} v) = tmat hij hik hjk F S T v := by
  simp [tmat, restrictCoords_fst, restrictCoords_snd]

theorem tmat_smul {i j k : Fin n} (hij : i < j) (hik : i < k) (hjk : j < k)
    (F : sideSp hf p a i j →ₗ[ℝ] Coef) (S : sideSp hf p a i k →ₗ[ℝ] Coef)
    (T : sideSp hf p a j k →ₗ[ℝ] Coef) (c : ℝ) (v : FrameDom hf p a) :
    tmat hij hik hjk F S T (c • v) = c • tmat hij hik hjk F S T v := by
  rw [tmat, tmat, ← ProjectiveFaces.PlaneMap.upperMat_smul]
  congr 1
  · funext l; fin_cases l <;> rfl
  · simp
  · simp
  · simp [cconj_smul]

namespace Ctx

variable (C : Ctx hf r p e a)
include C

/-- Deleting the frame entries outside `I` sends `(1, x)` for an extreme point `x` outside
`F_{[n] ∖ I}` to a positive multiple of the lift of an extreme point of `F_I`
(`ProjectiveFaces.Compression.projectExtreme`), in frame coordinates. -/
theorem crd_project (I : Finset (Fin n)) (hI : 2 ≤ I.card) {b : P} {x : U N}
    (hx : (hf (pt ℒ b)).1 = {x}) (hbT : ¬ pt ℒ b ≤ cflatP ℒ p Iᶜ) :
    ∃ (b' : P) (q : U N) (hq : (hf (pt ℒ b')).1 = {q}), pt ℒ b' ≤ cflatP ℒ p I ∧
      ∃ c : ℝ, 0 < c ∧ restrictCoords hf p a I (C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩) =
        c • C.crd ⟨liftPt q, liftPt_mem (vertex_extreme hf hq).1⟩ := by
  have := isModularLattice C.hP
  obtain ⟨q, hq, c, hc, hkeep⟩ := projectExtreme C.hP C.hKc C.hcv C.hd C.hr C.hn C.hF C.ha
    I hI hx hbT
  set X := (cflatP ℒ p Iᶜ ⊔ pt ℒ b) ⊓ cflatP ℒ p I
  have hqe : q ∈ (hf X).1.extremePoints ℝ := by rw [hq]; simp
  obtain ⟨b', hb'⟩ := C.exists_pt_of_extreme_face hqe
  have hX : pt ℒ b' = X := hf.injective (Subtype.ext (hb'.trans hq.symm))
  refine ⟨b', q, hb', hX ▸ inf_le_right, c, hc, ?_⟩
  have hk : keepSlots C.hP C.hKc C.hcv C.hd C.hr C.hn C.hF C.ha I
      ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩ =
      c • (⟨liftPt q, liftPt_mem (vertex_extreme hf hb').1⟩ : spanLift K) :=
    Subtype.ext hkeep
  have hcr := congrArg C.crd hk
  rw [map_smul] at hcr
  rw [← hcr]
  simp [keepSlots, Ctx.crd, Ctx.E]

/-- An extreme point outside the face of `oppFlat k` has positive vertex coordinate `a_k`, and
conversely the positivity keeps it outside every `F_{[n] ∖ I}` with `k ∈ I`. -/
theorem not_le_compl {k : Fin n} {I : Finset (Fin n)} (hk : k ∈ I) {b : P} {x : U N}
    (hx : (hf (pt ℒ b)).1 = {x}) (hpos : 0 < a k (liftPt x)) : ¬ pt ℒ b ≤ cflatP ℒ p Iᶜ := by
  intro hb
  have hle : cflatP ℒ p Iᶜ ≤ oppFlat ℒ p k := (cflatP_le_iff C.hF).2 fun m hm => by
    simp only [Finset.mem_compl] at hm
    exact Finset.mem_erase.2 ⟨fun h => hm (h ▸ hk), Finset.mem_univ _⟩
  have hxF : x ∈ (hf (oppFlat ℒ p k)).1 := (mem_face_iff_le hf hx _).2 (hb.trans hle)
  have := (C.ha k).1.zero_span (Submodule.subset_span (mem_image_of_mem _ hxF))
  linarith

/-- **The minor identities on three frame indices** (proof of Theorem 5.2). -/
theorem tripleMinors {i j k : Fin n} (hij : i < j) (hjk : j < k) {d' : ℕ} (hA : Allowed 3 d')
    {F : sideSp hf p a i j →ₗ[ℝ] Coef} {S : sideSp hf p a i (k) →ₗ[ℝ] Coef}
    {T : sideSp hf p a j k →ₗ[ℝ] Coef}
    (hR : ∀ (b : P) (x : U N) (hx : (hf (pt ℒ b)).1 = {x}), pt ℒ b ≤ cflatP ℒ p {i, j, k} →
      tmat hij (hij.trans hjk) hjk F S T
        (C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩) ∈ rankOne 3 d')
    {b : P} {x : U N} (hx : (hf (pt ℒ b)).1 = {x}) (hpos : 0 < a k (liftPt x)) :
    MinorEqs (tmat hij (hij.trans hjk) hjk F S T
      (C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩)) := by
  have hI : 2 ≤ ({i, j, k} : Finset (Fin n)).card := by
    rw [Finset.card_insert_of_notMem (by simp [hij.ne, (hij.trans hjk).ne]),
      Finset.card_pair hjk.ne]; omega
  obtain ⟨b', q, hq, hb', c, -, hcq⟩ := C.crd_project {i, j, k} hI hx
    (C.not_le_compl (by simp) hx hpos)
  rw [← tmat_restrict, hcq, tmat_smul]
  exact minors_smul (((rankOne_eq hA).le (hR b' q hq hb')).2) c

/-- **The three relations through the last index** (proof of Theorem 5.2): for an extreme point
`x` with `a_k(x) > 0`, `x_i x_k = |S(x_{ik})|²`, `x_j x_k = |T(x_{jk})|²` and
`x_k F(x_{ij}) = S(x_{ik}) T(x_{jk})`. -/
theorem tripleRel {i j k : Fin n} (hij : i < j) (hjk : j < k) {d' : ℕ} (hA : Allowed 3 d')
    {F : sideSp hf p a i j →ₗ[ℝ] Coef} {S : sideSp hf p a i k →ₗ[ℝ] Coef}
    {T : sideSp hf p a j k →ₗ[ℝ] Coef}
    (hR : ∀ (b : P) (x : U N) (hx : (hf (pt ℒ b)).1 = {x}), pt ℒ b ≤ cflatP ℒ p {i, j, k} →
      tmat hij (hij.trans hjk) hjk F S T
        (C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩) ∈ rankOne 3 d')
    {b : P} {x : U N} (hx : (hf (pt ℒ b)).1 = {x}) (hpos : 0 < a k (liftPt x)) :
    let v := C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩
    v.1 i * v.1 k = csq (S (v.2 ⟨(i, k), hij.trans hjk⟩)) ∧
      v.1 j * v.1 k = csq (T (v.2 ⟨(j, k), hjk⟩)) ∧
      v.1 k • F (v.2 ⟨(i, j), hij⟩) = cmul (S (v.2 ⟨(i, k), hij.trans hjk⟩))
        (T (v.2 ⟨(j, k), hjk⟩)) := by
  intro v
  have h := upperMat_rel (C.tripleMinors hij hjk hA hR hx hpos)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, csq_cconj, cconj_cconj] at h
  exact h

end Ctx

end ProjectiveFaces.Glue
