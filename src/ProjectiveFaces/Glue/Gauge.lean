module

public import ProjectiveFaces.Glue.Step

/-!
# The gauge of the new column

Proof of Theorem 5.2, induction step. Let the gauge `y` glue the first `m ≥ 3` frame indices and
let `ω = m` be the next one. For `s < t < m`, the plane face of `s, t, ω` gives maps `F, S, T`
(`tripleGlued`), and every extreme point `x` with `x_ω > 0` satisfies the relations of
`tripleRel`. With `u_s = x_{sω} / x_ω` these say that the top-left block of order `m` of `x`
is `x_ω` times the array with diagonal `Q_s(u_s)` and upper entries `B_{st}(u_s, u_t)` for fixed
quadratic forms `Q_s` and bilinear maps `B_{st}`. Since the last column `u` ranges freely
(`lastColumnFree`) and that block satisfies the minor identities (`bmat_minors`), `overlap` gives
`d ≠ 8` and maps `Y_s : X_{sω} → D` with `Q_s = |Y_s|²` and `B_{st}(u, u') = Y_s(u) conj Y_t(u')`
(`newColumn`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Glue

open Set Module
open ProjectiveFacesTargets (U Flat Face Coef Mat cmul cconj coef Idem Allowed)
open ProjectiveFaces.Homogeneous ProjectiveFaces.Incidence ProjectiveFaces.Frame
  ProjectiveFaces.Compression ProjectiveFaces.Minors ProjectiveFaces.Herm ProjectiveFaces.Scalar
open ProjectiveFaces.Projection (spanLift)

set_option linter.unusedSectionVars false

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}
  {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {e : Fin n → U N} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}

/-- The coordinate inner product of the coefficients as a bilinear map. -/
def cipBil : Coef →ₗ[ℝ] Coef →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ cip cip_add_left cip_smul_left cip_add_right cip_smul_right

/-- `|L x|²` as a quadratic form. -/
def csqForm {M : Type*} [AddCommGroup M] [Module ℝ M] (L : M →ₗ[ℝ] Coef) : QuadraticForm ℝ M :=
  LinearMap.BilinMap.toQuadraticMap (cipBil.compl₁₂ L L)

theorem csqForm_apply {M : Type*} [AddCommGroup M] [Module ℝ M] (L : M →ₗ[ℝ] Coef) (x : M) :
    csqForm L x = csq (L x) := rfl

theorem csqForm_posDef {M : Type*} [AddCommGroup M] [Module ℝ M] {L : M →ₗ[ℝ] Coef}
    (hL : Function.Injective L) : (csqForm L).PosDef := by
  intro x hx
  rw [csqForm_apply]
  refine lt_of_le_of_ne (csq_nonneg _) (Ne.symm fun h => hx ?_)
  exact hL ((csq_eq_zero_iff.1 h).trans (map_zero L).symm)

theorem bmat_restrict {m : ℕ} (hm : m ≤ n) (y : Gauge hf p a hm) (v : FrameDom hf p a) :
    bmat hm y (restrictCoords hf p a (Gs n m) v) = bmat hm y v := by
  unfold bmat
  congr 1
  · funext s; simp [restrictCoords_fst, mem_Gs]
  · funext s t; split_ifs <;> simp [restrictCoords_snd, mem_Gs]

theorem two_le_card_Gs {m : ℕ} (hm : m ≤ n) (h2 : 2 ≤ m) : 2 ≤ (Gs n m).card := by
  refine Finset.one_lt_card.2 ⟨⟨0, by omega⟩, mem_Gs.2 (by simp; omega), ⟨1, by omega⟩,
    mem_Gs.2 (by simp; omega), by simp [Fin.ext_iff]⟩

namespace Ctx

variable (C : Ctx hf r p e a)
include C

/-- The block array of order `m` of every extreme point satisfies the minor identities: delete the
frame entries beyond `m` (`crd_project`) and use the rank-one property on `F_{[m]}`. -/
theorem bmat_minors {m d : ℕ} (hm : m ≤ n) (h2 : 2 ≤ m) (hAm : Allowed m d)
    {y : Gauge hf p a hm} (hG : Glued C hm d y) {b : P} {x : U N}
    (hx : (hf (pt ℒ b)).1 = {x}) :
    MinorEqs (bmat hm y (C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩)) := by
  rw [← bmat_restrict]
  by_cases hbT : pt ℒ b ≤ cflatP ℒ p (Gs n m)ᶜ
  · have hz : liftPt x ∈ spanLift (hf (cflatP ℒ p (Gs n m)ᶜ)).1 :=
      Submodule.subset_span (mem_image_of_mem _ ((mem_face_iff_le hf hx _).2 hbT))
    have hs := symm_mem_supp C.hP C.hKc C.hcv C.hd C.hr C.hn C.hF C.ha hz
      (liftPt_mem (vertex_extreme hf hx).1)
    have h0 := restrictCoords_of_mem_compl (I := Gs n m) hs
    rw [show C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩ =
      (frameEquiv C.hP C.hKc C.hcv C.hd C.hr C.hn C.hF C.ha).symm
        ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩ from rfl, h0]
    have : bmat hm y 0 = 0 := map_zero (bmatL hm y)
    rw [this]; exact minors_zero
  · obtain ⟨b', q, hq, hb', c, -, hcq⟩ := C.crd_project (Gs n m) (two_le_card_Gs hm h2) hx hbT
    rw [hcq, bmat_smul]
    exact minors_smul ((rankOne_eq hAm).le (hG.2.1 b' q hq hb')).2 c

/-- **The gauge of the new column** (proof of Theorem 5.2). If `y` glues the first `m ≥ 3` frame
indices, then `d ≠ 8`, and there are maps `Y_s : X_{sω} → D` onto `D = coef d` (`ω = m`) such that
every extreme point `x` with `α = x_ω > 0` has, with `u_s = x_{sω} / α`, diagonal entries
`x_s = α |Y_s(u_s)|²` and side entries `y_{st}(x_{st}) = α Y_s(u_s) conj Y_t(u_t)`. -/
theorem newColumn {m d : ℕ} (hm3 : 3 ≤ m) (hm : m + 1 ≤ n) (hA : Allowed m d)
    {y : Gauge hf p a (Nat.le_of_succ_le hm)} (hG : Glued C (Nat.le_of_succ_le hm) d y) :
    d ≠ 8 ∧ ∃ Y : ∀ s : Fin m,
        sideSp hf p a (Fin.castLE (Nat.le_of_succ_le hm) s) ⟨m, hm⟩ →ₗ[ℝ] Coef,
      (∀ s, Function.Injective (Y s) ∧ Set.range (Y s) = coef d) ∧
      ∀ (b : P) (x : U N) (hx : (hf (pt ℒ b)).1 = {x}), 0 < a ⟨m, hm⟩ (liftPt x) →
        let v := C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩
        let α := v.1 ⟨m, hm⟩
        let u : ∀ s : Fin m, sideSp hf p a (Fin.castLE (Nat.le_of_succ_le hm) s) ⟨m, hm⟩ :=
          fun s => α⁻¹ • v.2 ⟨(Fin.castLE (Nat.le_of_succ_le hm) s, ⟨m, hm⟩),
            by simp [Fin.lt_def]⟩
        (∀ s, v.1 (Fin.castLE (Nat.le_of_succ_le hm) s) = α * csq (Y s (u s))) ∧
        ∀ s t (h : s < t), y s t (v.2 ⟨(Fin.castLE (Nat.le_of_succ_le hm) s,
          Fin.castLE (Nat.le_of_succ_le hm) t), h⟩) = α • cmul (Y s (u s)) (cconj (Y t (u t))) := by
  classical
  have hm' := Nat.le_of_succ_le hm
  set ω : Fin n := ⟨m, hm⟩
  have hιω : ∀ s : Fin m, Fin.castLE hm' s < ω := fun s => by simp [ω, Fin.lt_def]
  have hd := dsub_of_allowed hA
  -- the plane faces through `ω`
  have hpair : ∀ s t : Fin m, ∀ hst : s < t, ∃ (F : sideSp hf p a (Fin.castLE hm' s) (Fin.castLE hm' t)
      →ₗ[ℝ] Coef) (S : sideSp hf p a (Fin.castLE hm' s) ω →ₗ[ℝ] Coef)
      (T : sideSp hf p a (Fin.castLE hm' t) ω →ₗ[ℝ] Coef),
      (Function.Injective F ∧ Set.range F = coef d) ∧
      (Function.Injective S ∧ Set.range S = coef d) ∧
      (Function.Injective T ∧ Set.range T = coef d) ∧
      ∀ (b : P) (x : U N) (hx : (hf (pt ℒ b)).1 = {x}), 0 < a ω (liftPt x) →
        let v := C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩
        v.1 (Fin.castLE hm' s) * v.1 ω = csq (S (v.2 ⟨(Fin.castLE hm' s, ω), hιω s⟩)) ∧
        v.1 (Fin.castLE hm' t) * v.1 ω = csq (T (v.2 ⟨(Fin.castLE hm' t, ω), hιω t⟩)) ∧
        v.1 ω • F (v.2 ⟨(Fin.castLE hm' s, Fin.castLE hm' t), hst⟩) =
          cmul (S (v.2 ⟨(Fin.castLE hm' s, ω), hιω s⟩))
            (T (v.2 ⟨(Fin.castLE hm' t, ω), hιω t⟩)) := by
    intro s t hst
    have hij : Fin.castLE hm' s < Fin.castLE hm' t := hst
    obtain ⟨d', hA', F, S, T, hF, hS, hT, hR, -⟩ := C.tripleGlued hij (hιω t)
    have hdd : d' = d :=
      (finrank_of_onto (dsub_of_allowed hA') F hF).symm.trans
        (finrank_of_onto hd (y s t) (hG.1 s t hst))
    subst hdd
    exact ⟨F, S, T, hF, hS, hT, fun b x hx hpos => C.tripleRel hij (hιω t) hA' hR hx hpos⟩
  choose F S T hF hS hT hrel using hpair
  -- the diagonal forms
  have hdiag : ∀ s : Fin m, ∃ L : sideSp hf p a (Fin.castLE hm' s) ω →ₗ[ℝ] Coef,
      (Function.Injective L ∧ Set.range L = coef d) ∧
      ∀ (b : P) (x : U N) (hx : (hf (pt ℒ b)).1 = {x}), 0 < a ω (liftPt x) →
        let v := C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩
        v.1 (Fin.castLE hm' s) * v.1 ω = csq (L (v.2 ⟨(Fin.castLE hm' s, ω), hιω s⟩)) := by
    intro s
    by_cases h0 : s.val = 0
    · have hst : s < ⟨1, by omega⟩ := by simp [Fin.lt_def, h0]
      exact ⟨S s _ hst, hS s _ hst, fun b x hx hpos => (hrel s _ hst b x hx hpos).1⟩
    · have hts : (⟨0, by omega⟩ : Fin m) < s := by simp [Fin.lt_def]; omega
      exact ⟨T _ s hts, hT _ s hts, fun b x hx hpos => (hrel _ s hts b x hx hpos).2.1⟩
  choose L hL hLrel using hdiag
  -- the bilinear maps
  obtain ⟨cq, hcq⟩ := Submodule.exists_isCompl (coefSub d)
  let proj := Submodule.projectionOnto (coefSub d) cq hcq
  have hproj : ∀ z (hz : z ∈ coef d), proj z = ⟨z, hz⟩ := fun z hz =>
    Submodule.projectionOnto_apply_left hcq ⟨z, hz⟩
  let g : ∀ s t (h : s < t), Coef →ₗ[ℝ] Coef := fun s t h =>
    y s t ∘ₗ (ontoEquiv (F s t h) (hF s t h)).symm.toLinearMap ∘ₗ proj
  have hg : ∀ s t (h : s < t) w, g s t h (F s t h w) = y s t w := by
    intro s t h w
    have hw : F s t h w ∈ coef d := (hF s t h).2 ▸ ⟨w, rfl⟩
    simp only [g, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hproj _ hw]
    congr 1
    apply (ontoEquiv (F s t h) (hF s t h)).injective
    rw [LinearEquiv.apply_symm_apply]; exact Subtype.ext rfl
  let B : ∀ s t : Fin m, sideSp hf p a (Fin.castLE hm' s) ω →ₗ[ℝ]
      sideSp hf p a (Fin.castLE hm' t) ω →ₗ[ℝ] Coef := fun s t =>
    if h : s < t then (cmulL.compl₁₂ (S s t h) (T s t h)).compr₂ (g s t h) else 0
  have hBlt : ∀ s t (h : s < t) x x', B s t x x' = g s t h (cmul (S s t h x) (T s t h x')) := by
    intro s t h x x'; simp [B, h]
  have hBge : ∀ s t, ¬ s < t → ∀ x x', B s t x x' = 0 := by
    intro s t h x x'; simp [B, h]
  have hB : ∀ s t x x', B s t x x' ∈ coef d := by
    intro s t x x'
    by_cases h : s < t
    · rw [hBlt s t h]; exact (hG.1 s t h).2 ▸ ⟨_, rfl⟩
    · rw [hBge s t h]; exact (coefSub d).zero_mem
  -- the relations along the new column
  have hrels : ∀ (b : P) (x : U N) (hx : (hf (pt ℒ b)).1 = {x}), 0 < a ω (liftPt x) →
      let v := C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩
      let α := v.1 ω
      let u : ∀ s : Fin m, sideSp hf p a (Fin.castLE hm' s) ω :=
        fun s => α⁻¹ • v.2 ⟨(Fin.castLE hm' s, ω), hιω s⟩
      (∀ s, v.1 (Fin.castLE hm' s) = α * csqForm (L s) (u s)) ∧
      ∀ s t (h : s < t), y s t (v.2 ⟨(Fin.castLE hm' s, Fin.castLE hm' t), h⟩) =
        α • B s t (u s) (u t) := by
    intro b x hx hpos v α u
    have hα : 0 < α := by simp only [α, v, C.crd_fst]; exact hpos
    refine ⟨fun s => ?_, fun s t h => ?_⟩
    · have h1 := hLrel s b x hx hpos
      simp only [csqForm_apply, u, map_smul, csq_smul]
      rw [← h1]; field_simp; rfl
    · obtain ⟨-, -, h3⟩ := hrel s t h b x hx hpos
      rw [hBlt s t h]
      simp only [u, map_smul, cmul_smul_left, cmul_smul_right, smul_smul]
      rw [← h3, map_smul, hg, smul_smul]
      have hc : α * (α⁻¹ * α⁻¹) * α = 1 := by field_simp
      convert (one_smul ℝ _).symm using 2
  -- the minor identities for every last column
  have hM : ∀ u : ∀ s, sideSp hf p a (Fin.castLE hm' s) ω,
      MinorEqs (mkMat (fun s => csqForm (L s) (u s)) (fun s t => B s t (u s) (u t))) := by
    intro u
    let u' : ∀ s : Fin n, sideSp hf p a s ω := fun s =>
      if h : s.val < m then u ⟨s.val, h⟩ else 0
    obtain ⟨b, x, hx, -, hβ, hcol⟩ := C.lastColumnFree (ω := ω) (Gs n m)
      (fun s hs => by simpa [Fin.lt_def, ω] using mem_Gs.1 hs) u'
    obtain ⟨hdg, hoff⟩ := hrels b x hx hβ
    set v := C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩
    have hβ' : 0 < v.1 ω := by simp only [v, C.crd_fst]; exact hβ
    have hu : ∀ s : Fin m, (v.1 ω)⁻¹ • v.2 ⟨(Fin.castLE hm' s, ω), hιω s⟩ = u s := by
      intro s
      apply Subtype.ext
      have := hcol (Fin.castLE hm' s) (mem_Gs.2 (by simp))
      rw [Submodule.coe_smul, this, show a ω (liftPt x) = v.1 ω from (C.crd_fst ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩ ω).symm,
        smul_smul, inv_mul_cancel₀ hβ'.ne', one_smul]
      simp [u']
    simp only [hu] at hdg hoff
    have heq : mkMat (fun s => csqForm (L s) (u s)) (fun s t => B s t (u s) (u t)) =
        (v.1 ω)⁻¹ • bmat hm' y v := by
      funext s t
      show _ = (v.1 ω)⁻¹ • bmat hm' y v s t
      rcases lt_trichotomy s t with h | rfl | h
      · rw [mkMat_lt _ _ h, bmat_lt _ _ _ h, hoff s t h, smul_smul,
          inv_mul_cancel₀ hβ'.ne', one_smul]
      · rw [mkMat_diag, bmat_diag, hdg s, smul_smul, ← mul_assoc, inv_mul_cancel₀ hβ'.ne',
          one_mul]
      · rw [mkMat_gt _ _ h, bmat_gt _ _ _ h, hoff t s h, cconj_smul, smul_smul,
          inv_mul_cancel₀ hβ'.ne', one_smul]
    rw [heq]
    exact minors_smul (C.bmat_minors hm' (by omega) hA hG hx) _
  obtain ⟨h8, Y, hY, hYQ, hYB⟩ := overlap hm3 hd
    (fun s => finrank_of_onto hd (L s) (hL s)) (fun s => csqForm (L s))
    (fun s => csqForm_posDef (hL s).1) B hB hM
  refine ⟨h8, Y, hY, fun b x hx hpos => ?_⟩
  obtain ⟨hdg, hoff⟩ := hrels b x hx hpos
  exact ⟨fun s => by rw [hdg s, ← hYQ], fun s t h => by rw [hoff s t h, hYB s t h]⟩

end Ctx

end ProjectiveFaces.Glue
