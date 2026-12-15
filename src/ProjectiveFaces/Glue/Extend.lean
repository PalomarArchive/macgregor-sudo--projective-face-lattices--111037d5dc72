module

public import ProjectiveFaces.Glue.Gauge

/-!
# The induction of the proof of Theorem 5.2

`glued_three` starts the induction on the plane face of the first three frame points (Theorem 4.5
there), and `extendFrame` adds one frame point: after the last diagonal entry is normalized
to one, the off-diagonal part of the last column ranges freely (`lastColumnFree`). The top-left
block satisfies the earlier minor identities, including for the zero block. Then `overlap` glues the new column, and for `m + 1 ≥ 4` excludes the octonions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Glue

open Set Module
open ProjectiveFacesTargets (U Flat Face Coef Mat coef Herm Idem Allowed cconj cmul)
open ProjectiveFaces.Homogeneous ProjectiveFaces.Incidence ProjectiveFaces.Frame
  ProjectiveFaces.Compression ProjectiveFaces.Minors ProjectiveFaces.Herm
open ProjectiveFaces.Projection (spanLift)
open ProjectiveFaces.Scalar (cone cconjL cconj_cconj cconj_smul cconj_one cmul_one_right
  cconj_zero subalgebra coefSub)
open ProjectiveFaces.PlaneMap (upperMat)

set_option linter.unusedSectionVars false

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}
  {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {e : Fin n → U N} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}

/-- **Start of the induction** (Theorem 4.5 on the plane face of the first three frame points). -/
theorem glued_three (C : Ctx hf r p e a) (h3 : 3 ≤ n) :
    ∃ (d : ℕ) (y : Gauge hf p a h3), Allowed 3 d ∧ Glued C h3 d y := by
  set i : Fin n := Fin.castLE h3 0
  set j : Fin n := Fin.castLE h3 1
  set k : Fin n := Fin.castLE h3 2
  have hij : i < j := by simp [i, j, Fin.lt_def]
  have hjk : j < k := by simp [j, k, Fin.lt_def]
  obtain ⟨d, hA, F, S, T, hF, hS, hT, hR, hSu⟩ := C.tripleGlued hij hjk
  let y : Gauge hf p a h3 := fun s t =>
    match s, t with
    | ⟨0, _⟩, ⟨1, _⟩ => F
    | ⟨0, _⟩, ⟨2, _⟩ => S
    | ⟨1, _⟩, ⟨2, _⟩ => cconjL ∘ₗ T
    | _, _ => 0
  have hbm : ∀ v, bmat h3 y v = tmat hij (hij.trans hjk) hjk F S T v := by
    intro v
    funext s t
    fin_cases s <;> fin_cases t <;>
      simp [bmat, mkMat, tmat, upperMat, y, i, j, k, Fin.lt_def, cconj_cconj] <;>
      first | rfl | exact cconj_cconj _
  have hGs : Gs n 3 = {i, j, k} := by
    ext l
    simp only [mem_Gs, Finset.mem_insert, Finset.mem_singleton, i, j, k, Fin.ext_iff,
      Fin.val_castLE]
    omega
  have hTc : Function.Injective (cconjL ∘ₗ T) ∧ Set.range (cconjL ∘ₗ T) = coef d := by
    refine ⟨fun x x' h => hT.1 ?_, ?_⟩
    · have := congrArg cconj h
      simpa [cconjL, cconj_cconj] using this
    · ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ProjectiveFaces.Herm.cconj_mem_coef (hT.2 ▸ ⟨x, rfl⟩)
      · intro hz
        obtain ⟨x, hx⟩ : cconj z ∈ Set.range T := hT.2 ▸ ProjectiveFaces.Herm.cconj_mem_coef hz
        exact ⟨x, by simp [cconjL, hx, cconj_cconj]⟩
  refine ⟨d, y, hA, fun s t hst => ?_, fun b x hx hb => ?_, fun A hA' => ?_⟩
  · fin_cases s <;> fin_cases t <;> simp [Fin.lt_def] at hst
    · exact hF
    · exact hS
    · exact hTc
  · rw [hbm]; exact hR b x hx (hGs ▸ hb)
  · obtain ⟨z, hz, hzc, hzA⟩ := hSu A hA'
    exact ⟨z, hz, hGs ▸ hzc, by rw [hbm]; exact hzA⟩

/-- **Adding a frame point** (proof of Theorem 5.2). If the gauge `y` glues the first `m ≥ 3`
frame indices, some gauge glues the first `m + 1`, over the same `D`, and `D` is not the octonions
once `m + 1 ≥ 4`. -/
theorem extendFrame (C : Ctx hf r p e a) {m : ℕ} (hm3 : 3 ≤ m) (hm : m + 1 ≤ n) {d : ℕ}
    (hA : Allowed m d) {y : Gauge hf p a (Nat.le_of_succ_le hm)}
    (hG : Glued C (Nat.le_of_succ_le hm) d y) :
    Allowed (m + 1) d ∧ ∃ y' : Gauge hf p a hm, Glued C hm d y' := by
  classical
  have hm' := Nat.le_of_succ_le hm
  set ω : Fin n := ⟨m, hm⟩
  have hιω : ∀ s : Fin m, Fin.castLE hm' s < ω := fun s => by simp [ω, Fin.lt_def]
  obtain ⟨h8, Y, hY, hrel⟩ := C.newColumn hm3 hm hA hG
  have hA1 : Allowed (m + 1) d := by
    rcases hA with ⟨-, h⟩ | ⟨-, rfl⟩
    · exact Or.inl ⟨by omega, h⟩
    · exact absurd rfl h8
  have hd := dsub_of_allowed hA1
  refine ⟨hA1, ?_⟩
  let y' : Gauge hf p a hm := fun s t =>
    Fin.lastCases (motive := fun t => sideSp hf p a (Fin.castLE hm s) (Fin.castLE hm t) →ₗ[ℝ] Coef)
      (Fin.lastCases (motive := fun s =>
          sideSp hf p a (Fin.castLE hm s) (Fin.castLE hm (Fin.last m)) →ₗ[ℝ] Coef)
        0 (fun s' => Y s') s)
      (fun t' => Fin.lastCases (motive := fun s =>
          sideSp hf p a (Fin.castLE hm s) (Fin.castLE hm t'.castSucc) →ₗ[ℝ] Coef)
        0 (fun s' => y s' t') s) t
  have hcc : ∀ (v : FrameDom hf p a) (s t : Fin m),
      bmat hm y' v s.castSucc t.castSucc = bmat hm' y v s t := by
    intro v s t
    rcases lt_trichotomy s t with h | rfl | h
    · rw [bmat_lt _ _ _ h, bmat_lt _ _ _ (Fin.castSucc_lt_castSucc_iff.2 h)]
      simp [y']
    · rw [bmat_diag, bmat_diag]; rfl
    · rw [bmat_gt _ _ _ h, bmat_gt _ _ _ (Fin.castSucc_lt_castSucc_iff.2 h)]
      simp [y']
  have hcl : ∀ (v : FrameDom hf p a) (s : Fin m),
      bmat hm y' v s.castSucc (Fin.last m) = Y s (v.2 ⟨(Fin.castLE hm' s, ω), hιω s⟩) := by
    intro v s
    rw [bmat_lt _ _ _ (Fin.castSucc_lt_last s)]
    simp [y']; rfl
  have hll : ∀ v : FrameDom hf p a, bmat hm y' v (Fin.last m) (Fin.last m) = v.1 ω • cone := by
    intro v; rw [bmat_diag]; rfl
  have hy'1 : ∀ s t : Fin (m + 1), s < t →
      Function.Injective (y' s t) ∧ Set.range (y' s t) = coef d := by
    intro s t hst
    rcases Fin.eq_castSucc_or_eq_last t with ⟨t, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last s with ⟨s, rfl⟩ | rfl
      · simpa [y'] using hG.1 s t (Fin.castSucc_lt_castSucc_iff.1 hst)
      · exact absurd hst (not_lt.2 (Fin.castSucc_lt_last t).le)
    · rcases Fin.eq_castSucc_or_eq_last s with ⟨s, rfl⟩ | rfl
      · simpa [y'] using hY s
      · exact absurd hst (lt_irrefl _)
  have hherm : ∀ v, bmat hm y' v ∈ Herm (m + 1) d :=
    bmat_mem_herm (one_le_of_allowed hA1) hm y' fun s t h x => (hy'1 s t h).2 ▸ ⟨x, rfl⟩
  -- extreme points with positive last vertex coordinate
  have hposForm : ∀ (b : P) (x : U N) (hx : (hf (pt ℒ b)).1 = {x}), 0 < a ω (liftPt x) →
      let v := C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩
      (∀ i, (Fin.lastCases cone (fun s => Y s ((v.1 ω)⁻¹ • v.2 ⟨(Fin.castLE hm' s, ω), hιω s⟩))
          i : Coef) ∈ coef d) ∧
      bmat hm y' v = v.1 ω • dyad (Fin.lastCases cone
        (fun s => Y s ((v.1 ω)⁻¹ • v.2 ⟨(Fin.castLE hm' s, ω), hιω s⟩))) := by
    intro b x hx hpos v
    obtain ⟨hdg, hoff⟩ := hrel b x hx hpos
    have hα : 0 < v.1 ω := by simp only [v, C.crd_fst]; exact hpos
    set ζ : Fin (m + 1) → Coef := Fin.lastCases cone
      (fun s => Y s ((v.1 ω)⁻¹ • v.2 ⟨(Fin.castLE hm' s, ω), hιω s⟩))
    have hζ : ∀ i, ζ i ∈ coef d := by
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨s, rfl⟩ | rfl
      · simp only [ζ, Fin.lastCases_castSucc]; exact (hY s).2 ▸ ⟨_, rfl⟩
      · simpa [ζ] using (subalgebra hd).2.1
    refine ⟨hζ, eq_of_upper (hherm v).2 ?_ fun i j hij => ?_⟩
    · intro i j
      have := (dyad_herm hd hζ).2 i j
      simp only [Matrix.smul_apply, this, cconj_smul]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨t, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨s, rfl⟩ | rfl
      · rw [hcc, Matrix.smul_apply]
        rcases (Fin.castSucc_le_castSucc_iff.1 hij).lt_or_eq with h | rfl
        · rw [bmat_lt _ _ _ h, hoff s t h]
          simp [dyad, ζ]; rfl
        · rw [bmat_diag, dyad_diag, hdg s, smul_smul]
          simp [ζ]; rfl
      · exact absurd hij (not_le.2 (Fin.castSucc_lt_last t))
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨s, rfl⟩ | rfl
      · rw [hcl, Matrix.smul_apply]
        simp only [dyad, ζ, Fin.lastCases_castSucc, Fin.lastCases_last, cconj_one,
          cmul_one_right, map_smul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
      · rw [hll, Matrix.smul_apply, dyad_diag]
        simp [ζ, csq_cone]
  -- points of the face of the first `m` indices
  have hzeroForm : ∀ v : FrameDom hf p a, v ∈ supp hf p a (Gs n m) →
      bmat hm y' v = pad (bmat hm' y v) := by
    intro v hv
    have hω : v.1 ω = 0 := hv.1 ω (by simp [mem_Gs, ω])
    have hsω : ∀ s : Fin m, v.2 ⟨(Fin.castLE hm' s, ω), hιω s⟩ = 0 := fun s =>
      hv.2 _ (by simp [mem_Gs, ω])
    funext i j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨t, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨s, rfl⟩ | rfl
      · rw [hcc, pad_cs]
      · rw [(hherm v).2, hcl, hsω, map_zero, cconj_zero, pad_last_left]
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨s, rfl⟩ | rfl
      · rw [hcl, hsω, map_zero, pad_last_right]
      · rw [hll, hω, zero_smul, pad_last_left]
  have hGs1 : insert ω (Gs n m) = Gs n (m + 1) := by
    ext i; simp only [Finset.mem_insert, mem_Gs, ω, Fin.ext_iff]; omega
  have hGsω : Gs n (m + 1) ∩ Finset.univ.erase ω = Gs n m := by
    ext i; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, mem_Gs, ω,
      Fin.ext_iff, ne_eq, and_true]; omega
  have hsupp : ∀ (z : ℝ × U N) (hz : z ∈ spanLift K),
      z ∈ spanLift (hf (cflatP ℒ p (Gs n m))).1 → C.crd ⟨z, hz⟩ ∈ supp hf p a (Gs n m) :=
    fun z hz hzF => symm_mem_supp C.hP C.hKc C.hcv C.hd C.hr C.hn C.hF C.ha hzF hz
  refine ⟨y', hy'1, fun b x hx hb => ?_, fun A hI => ?_⟩
  · -- rank one on the extreme points of the face of the first `m + 1` indices
    refine (rankOne_eq hA1).ge ⟨hherm _, ?_⟩
    by_cases hpos : 0 < a ω (liftPt x)
    · obtain ⟨hζ, hform⟩ := hposForm b x hx hpos
      rw [hform]
      exact minors_smul (minors_dyad hA1 hζ (k := Fin.last m) (by simp)) _
    · have hxK := (vertex_extreme hf hx).1
      have hxF : x ∈ (hf (oppFlat ℒ p ω)).1 := by
        by_contra hxF
        exact hpos ((C.ha ω).1.pos (face_convex hf _) hxK hxF)
      have hbo : pt ℒ b ≤ oppFlat ℒ p ω := (mem_face_iff_le hf hx _).1 hxF
      have hbm : pt ℒ b ≤ cflatP ℒ p (Gs n m) := by
        have := le_inf hb hbo
        rwa [oppFlat, cflatP_inf C.hP C.hd C.hF, hGsω] at this
      have hz : liftPt x ∈ spanLift (hf (cflatP ℒ p (Gs n m))).1 :=
        Submodule.subset_span (mem_image_of_mem _ ((mem_face_iff_le hf hx _).2 hbm))
      rw [hzeroForm _ (hsupp _ _ hz)]
      exact minors_pad (C.bmat_minors hm' (by omega) hA hG hx)
  · -- every trace-one idempotent is reached
    by_cases h0 : (A (Fin.last m) (Fin.last m)).1.re = 0
    · obtain ⟨hI', hpadA⟩ := idem_corner_zero hA1 hA hI h0
      obtain ⟨z, hz, hzc, hzA⟩ := hG.2.2 _ hI'
      have hzF : z ∈ spanLift (hf (cflatP ℒ p (Gs n m))).1 := by
        show z ∈ Submodule.span ℝ _
        rw [← span_liftCone]; exact Submodule.subset_span hzc
      have hle : (hf (cflatP ℒ p (Gs n m))).1 ⊆ (hf (cflatP ℒ p (Gs n (m + 1)))).1 :=
        hf.monotone ((cflatP_le_iff C.hF).2 fun i hi => mem_Gs.2 (by have := mem_Gs.1 hi; omega))
      refine ⟨z, hz, liftCone_mono hle hzc, ?_⟩
      rw [hzeroForm _ (hsupp _ _ hzF), hzA, ← hpadA]
    · obtain ⟨hα, hζmem, hζlast, hAeq⟩ := idem_corner_pos hA1 hI h0
      set α := (A (Fin.last m) (Fin.last m)).1.re
      set ζ : Fin (m + 1) → Coef := fun i => α⁻¹ • A i (Fin.last m)
      let u : ∀ s : Fin m, sideSp hf p a (Fin.castLE hm' s) ω := fun s =>
        (ontoEquiv (Y s) (hY s)).symm ⟨ζ s.castSucc, hζmem _⟩
      have hYu : ∀ s, Y s (u s) = ζ s.castSucc := fun s => by
        rw [← ontoEquiv_apply (Y s) (hY s), LinearEquiv.apply_symm_apply]
      let u' : ∀ s : Fin n, sideSp hf p a s ω := fun s =>
        if h : s.val < m then u ⟨s.val, h⟩ else 0
      obtain ⟨b, x, hx, hb, hβ, hcol⟩ := C.lastColumnFree (ω := ω) (Gs n m)
        (fun s hs => by simpa [Fin.lt_def, ω] using mem_Gs.1 hs) u'
      obtain ⟨-, hform⟩ := hposForm b x hx hβ
      set v := C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩
      have hβ' : 0 < v.1 ω := by simp only [v, C.crd_fst]; exact hβ
      have hζ' : (Fin.lastCases cone (fun s => Y s ((v.1 ω)⁻¹ • v.2 ⟨(Fin.castLE hm' s, ω),
          hιω s⟩)) : Fin (m + 1) → Coef) = ζ := by
        funext i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨s, rfl⟩ | rfl
        · rw [Fin.lastCases_castSucc, ← hYu]
          congr 1
          apply Subtype.ext
          have := hcol (Fin.castLE hm' s) (mem_Gs.2 (by simp))
          rw [Submodule.coe_smul, this, show a ω (liftPt x) = v.1 ω from
            (C.crd_fst ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩ ω).symm, smul_smul,
            inv_mul_cancel₀ hβ'.ne', one_smul]
          simp [u']
        · rw [Fin.lastCases_last]; exact hζlast.symm
      rw [hζ'] at hform
      have hxF : x ∈ (hf (cflatP ℒ p (Gs n (m + 1)))).1 :=
        (mem_face_iff_le hf hx _).2 (hGs1 ▸ hb)
      have hc : 0 ≤ α / v.1 ω := div_nonneg hα.le hβ'.le
      refine ⟨(α / v.1 ω) • liftPt x, (spanLift K).smul_mem _
        (liftPt_mem (vertex_extreme hf hx).1), (liftCone _).smul_mem hc
          (liftPt_mem_liftCone hxF), ?_⟩
      have hcrd : C.crd ⟨(α / v.1 ω) • liftPt x, (spanLift K).smul_mem _
          (liftPt_mem (vertex_extreme hf hx).1)⟩ = (α / v.1 ω) • v := by
        rw [← map_smul]; rfl
      rw [hcrd, bmat_smul, hform, smul_smul, div_mul_cancel₀ _ hβ'.ne', hAeq]

/-- The induction of the proof of Theorem 5.2 carried to the whole frame. -/
theorem glued_all (C : Ctx hf r p e a) :
    ∃ (d : ℕ) (y : Gauge hf p a (le_refl n)), Allowed n d ∧ Glued C (le_refl n) d y := by
  have hn3 : 3 ≤ n := by have := C.hn; have := C.hr; omega
  have key : ∀ m, ∀ (hk : m ≤ n), 3 ≤ m → ∃ (d : ℕ) (y : Gauge hf p a hk), Allowed m d ∧
      Glued C hk d y := by
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro hk h3
      by_cases hm : m = 2
      · subst hm; exact glued_three C hk
      · obtain ⟨d, y, hA, hG⟩ := ih (Nat.le_of_succ_le hk) (by omega)
        obtain ⟨hA', y', hG'⟩ := extendFrame C (m := m) (by omega) hk hA hG
        exact ⟨d, y', hA', hG'⟩
  exact key n (le_refl n) hn3

end ProjectiveFaces.Glue
