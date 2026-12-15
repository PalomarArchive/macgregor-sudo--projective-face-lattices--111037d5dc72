module

public import ProjectiveFaces.Pencil.Bridge

/-!
# Checks for Proposition 6.3

* Non-vacuity of `firstNormalForm`: the real model `f(s) = (s₀², s₁², 2 s₀ s₁)` on `ℝ²`, whose
  Hessians are all symmetric `2 × 2` matrices, satisfies (i) with `k = 1` and (ii).
* Junk values: (i) and (ii) cannot hold with `k = 0`, and (ii) fails in tangent dimension `0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Pencil

open Module Matrix ProjectiveFacesTargets

/-- The symmetric bilinear map `B(s, t) = (s₀ t₀, s₁ t₁, s₀ t₁ + s₁ t₀)` on `ℝ²`. -/
def modelB : U 2 →L[ℝ] U 2 →L[ℝ] U 3 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun s t : U 2 => ![s 0 * t 0, s 1 * t 1, s 0 * t 1 + s 1 * t 0])
        (fun s s' t => by funext i; fin_cases i <;> simp <;> ring)
        (fun c s t => by funext i; fin_cases i <;> simp <;> ring)
        (fun s t t' => by funext i; fin_cases i <;> simp <;> ring)
        (fun c s t => by funext i; fin_cases i <;> simp <;> ring))

theorem modelB_apply (s t : U 2) :
    modelB s t = ![s 0 * t 0, s 1 * t 1, s 0 * t 1 + s 1 * t 0] := rfl

/-- The model quadratic map `s ↦ B(s, s)`. -/
def modelF (s : U 2) : U 3 := modelB s s

theorem modelF_contDiff : ContDiff ℝ 2 modelF :=
  modelB.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)

theorem secondDeriv_modelF : secondDeriv modelF = modelB + modelB.flip := by
  have h1 : ∀ x, HasFDerivAt modelF (modelB x + modelB.flip x) x := by
    intro x
    have := modelB.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
    refine this.congr_fderiv ?_
    ext v i
    simp
  have h2 : fderiv ℝ modelF = fun x => (modelB + modelB.flip) x := by
    funext x; rw [(h1 x).fderiv]; rfl
  rw [secondDeriv, h2]
  exact (modelB + modelB.flip).fderiv

theorem pencilMat_modelF (e : Module.Dual ℝ (U 3)) :
    pencilMat modelF e = !![2 * e (Pi.single 0 1), 2 * e (Pi.single 2 1);
      2 * e (Pi.single 2 1), 2 * e (Pi.single 1 1)] := by
  have hv : ∀ a b c : ℝ, (![a, b, c] : U 3) =
      a • Pi.single 0 1 + b • Pi.single 1 1 + c • Pi.single 2 1 := by
    intro a b c; funext i; fin_cases i <;> simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pencilMat, secondDeriv_modelF, modelB_apply, hv,
      map_add, map_smul] <;> ring

/-- Every nonzero singular `2 × 2` matrix has a kernel of dimension one. -/
theorem kernel_one {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : SingularPSD Q) :
    finrank ℝ (LinearMap.ker Q.mulVecLin) = 1 := by
  obtain ⟨hQ0, -, v, hv, hQv⟩ := hQ
  have hle : finrank ℝ (LinearMap.ker Q.mulVecLin) ≤ 2 := by
    simpa using Submodule.finrank_le (LinearMap.ker Q.mulVecLin)
  have hpos : 0 < finrank ℝ (LinearMap.ker Q.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hQv⟩, fun h => hv (congrArg Subtype.val h)⟩
  have hne : LinearMap.ker Q.mulVecLin ≠ ⊤ := by
    intro htop
    apply hQ0
    have : Q.mulVecLin = 0 := LinearMap.ker_eq_top.mp htop
    exact Matrix.toLin'.injective (by rw [map_zero]; exact this)
  have hlt := Submodule.finrank_lt hne
  simp at hlt
  omega

theorem modelF_condI : CondI modelF 1 := fun _ _ hQ => kernel_one hQ

theorem modelF_condII : CondII modelF := by
  intro v
  obtain ⟨w, hw0, hwv⟩ : ∃ w : U 2, w ≠ 0 ∧ w ⬝ᵥ v = 0 := by
    by_cases h : v = 0
    · exact ⟨![1, 0], by simp [funext_iff, Fin.forall_fin_two], by simp [h]⟩
    · refine ⟨![-(v 1), v 0], fun h' => h ?_, by simp [dotProduct, Fin.sum_univ_two]; ring⟩
      have h0 := congrFun h' 0
      have h1 := congrFun h' 1
      simp at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
  have hu0 : (![-(w 1), w 0] : U 2) ≠ 0 := by
    intro h'
    apply hw0
    have h0 := congrFun h' 0
    have h1 := congrFun h' 1
    simp at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  have hwu : w ⬝ᵥ ![-(w 1), w 0] = 0 := by simp [dotProduct, Fin.sum_univ_two]; ring
  let e : Module.Dual ℝ (U 3) :=
    (w 0 * w 0 / 2) • LinearMap.proj 0 + (w 1 * w 1 / 2) • LinearMap.proj 1 +
      (w 0 * w 1 / 2) • LinearMap.proj 2
  have he : pencilMat modelF e = vecMulVec w (star w) := by
    rw [pencilMat_modelF]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, vecMulVec_apply] <;> ring
  refine ⟨_, ⟨e, he⟩, ⟨?_, ?_, ⟨_, hu0, ?_⟩⟩, ?_⟩
  · simpa using hw0
  · exact posSemidef_vecMulVec_self_star w
  · rw [vecMulVec_mulVec, star_trivial, hwu]; simp
  · rw [vecMulVec_mulVec, star_trivial, hwv]; simp

/-- Non-vacuity of `firstNormalForm`: the real model satisfies its hypotheses with `k = 1`, and
the theorem then gives a first normal space of dimension three. -/
example : 2 = 2 * 1 ∧ finrank ℝ (firstNormal modelF) = 1 + 2 :=
  let h := firstNormalForm (modelF_contDiff.contDiffAt) modelF_condI modelF_condII
  ⟨h.1.1, h.1.2.2.1⟩

/-- Junk check: (i) with `k = 0` and (ii) are never satisfied together. -/
example {m b : ℕ} (f : U m → U b) (hf : ContDiffAt ℝ 2 f 0) (hi : CondI f 0)
    (hii : CondII f) : False := by
  obtain ⟨⟨-, hk, -⟩, -⟩ := firstNormalForm hf hi hii
  omega

/-- Junk check: in tangent dimension `0`, condition (ii) fails, so Proposition 6.3 says
nothing there (and its hypothesis `1 ≤ m` excludes it anyway). -/
example {b : ℕ} (f : U 0 → U b) : ¬ CondII f := by
  intro h
  obtain ⟨Q, -, ⟨-, -, v, hv, -⟩, -⟩ := h 0
  exact hv (Subsingleton.elim _ _)

end ProjectiveFaces.Pencil
