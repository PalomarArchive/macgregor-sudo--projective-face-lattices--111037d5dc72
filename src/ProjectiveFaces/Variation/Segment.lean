module

public import ProjectiveFaces.Variation.Bend

/-!
# The first nonnegative point of a segment, and contact with the family `E`

* `firstNonneg K β η`: the least `α ∈ [0, 1]` for which `(1 - α) β + α η` is nonnegative on `K`
  (when `η` is).
* `segment_contact`: if `β` is critical at an extreme point `x₀`, equal to one at `c` and zero at a
  second extreme point `q`, and `η` is a support whose only zero is `x₀`, then the first nonnegative
  point of the segment from `β` to `η` lies in `E` and vanishes at `x₀`. This is the step "let `e_t`
  be the first point of the segment from `b_t` to `h_t` that is nonnegative on `K`" of the proof of
  Lemma 6.6.
* `eval_littleO`: a continuous linear functional vanishing on the tangent space of a `C¹` chart of
  `E` at `g` changes by `o(‖y - g‖)` along `E`.
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter Asymptotics ProjectiveFacesTargets ProjectiveFaces.SupportBase
  ProjectiveFaces.SupportData ProjectiveFaces.Graph ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

/-- The parameters `α ∈ [0, 1]` at which `(1 - α) β + α η` is nonnegative on `K`. -/
def segSet (K : Set (U N)) (β η : ℝ × U N) : Set ℝ :=
  {α | α ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ K, 0 ≤ affEval ((1 - α) • β + α • η) x}

/-- The first point of the segment from `β` to `η` that is nonnegative on `K`. -/
noncomputable def firstNonneg (K : Set (U N)) (β η : ℝ × U N) : ℝ := sInf (segSet K β η)

theorem affEval_seg (β η : ℝ × U N) (α : ℝ) (x : U N) :
    affEval ((1 - α) • β + α • η) x = (1 - α) * affEval β x + α * affEval η x := by
  rw [affEval_add_left, affEval_smul_left, affEval_smul_left]

theorem isClosed_segSet (K : Set (U N)) (β η : ℝ × U N) : IsClosed (segSet K β η) := by
  have : segSet K β η = Icc 0 1 ∩ ⋂ x ∈ K, {α : ℝ | 0 ≤ affEval ((1 - α) • β + α • η) x} := by
    ext α; simp [segSet]
  rw [this]
  refine isClosed_Icc.inter (isClosed_biInter fun x _ => isClosed_le continuous_const ?_)
  simp only [affEval_seg]
  fun_prop

theorem one_mem_segSet {K : Set (U N)} {β η : ℝ × U N} (hη : ∀ x ∈ K, 0 ≤ affEval η x) :
    (1 : ℝ) ∈ segSet K β η :=
  ⟨⟨zero_le_one, le_rfl⟩, fun x hx => by rw [affEval_seg]; simpa using hη x hx⟩

theorem segSet_bdd (K : Set (U N)) (β η : ℝ × U N) : BddBelow (segSet K β η) :=
  ⟨0, fun _ ha => ha.1.1⟩

theorem firstNonneg_mem {K : Set (U N)} {β η : ℝ × U N} (hη : ∀ x ∈ K, 0 ≤ affEval η x) :
    firstNonneg K β η ∈ segSet K β η :=
  (isClosed_segSet K β η).csInf_mem ⟨1, one_mem_segSet hη⟩ (segSet_bdd K β η)

theorem firstNonneg_le {K : Set (U N)} {β η : ℝ × U N} {α : ℝ} (hα : α ∈ segSet K β η) :
    firstNonneg K β η ≤ α :=
  csInf_le (segSet_bdd K β η) hα

/-- **Contact at the first nonnegative point.** -/
theorem segment_contact {m : ℕ} {K : Set (U N)} {c : U N} (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K) (hM1 : Embedded 1 (K.extremePoints ℝ) m)
    (hEcl : IsClosed (supportFamily K c)) {x₀ q : U N} (hx₀ : x₀ ∈ K.extremePoints ℝ)
    (hqM : q ∈ K.extremePoints ℝ) (hq : q ≠ x₀) {β η : ℝ × U N}
    (hβ : Crit (K.extremePoints ℝ) x₀ β) (hβc : affEval β c = 1) (hβq : affEval β q = 0)
    (hη : IsSupport K c η) (hηz : zeros K η = {x₀}) :
    (1 - firstNonneg K β η) • β + firstNonneg K β η • η ∈ supportFamily K c ∧
      affEval ((1 - firstNonneg K β η) • β + firstNonneg K β η • η) x₀ = 0 := by
  set α := firstNonneg K β η with hαdef
  set S : ℝ → ℝ × U N := fun a => (1 - a) • β + a • η with hS
  have hηx₀ : affEval η x₀ = 0 := by
    have : x₀ ∈ zeros K η := by rw [hηz]; rfl
    exact this.2
  have hηcrit : Crit (K.extremePoints ℝ) x₀ η :=
    crit_of_support (fun y hy => hη.1 y (extremePoints_subset hy)) hηx₀
  have hScrit : ∀ a, Crit (K.extremePoints ℝ) x₀ (S a) := fun a =>
    crit_add (crit_smul hβ _) (crit_smul hηcrit _)
  have hSc : ∀ a, affEval (S a) c = 1 := fun a => by
    simp only [hS, affEval_seg, hβc, hη.2.1]; ring
  have hmem := firstNonneg_mem (β := β) hη.1
  have hx₀0 : affEval (S α) x₀ = 0 := (hScrit α).1
  refine ⟨?_, hx₀0⟩
  have hsupp : S α ∈ supportAt K c x₀ :=
    ⟨⟨hmem.2, hSc α, x₀, extremePoints_subset hx₀, hx₀0⟩, hx₀0⟩
  refine (boundaryContacts hKc hcv hfull hc hM1 hEcl hx₀ hη hηz hsupp).2 ?_
  rintro ⟨V, hV, hgood⟩
  have hcont : Continuous S := by simp only [hS]; fun_prop
  have hev : ∀ᶠ a in 𝓝[<] α, S a ∈ V :=
    tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto α) hV
  obtain ⟨a, haV, haα⟩ := (hev.and self_mem_nhdsWithin).exists
  have hsa := (hgood _ haV (hScrit a) (hSc a)).1.1
  have hηq : 0 < affEval η q := exposing_pos hη hηz hqM hq
  rcases le_or_gt 0 a with ha0 | ha0
  · have : a ∈ segSet K β η := ⟨⟨ha0, le_trans (le_of_lt haα) hmem.1.2⟩, hsa⟩
    exact absurd (firstNonneg_le this) (not_le.2 haα)
  · have := hsa q (extremePoints_subset hqM)
    simp only [hS, affEval_seg, hβq, mul_zero, zero_add] at this
    nlinarith

/-- **Tangent functionals change to second order along `E`.** -/
theorem eval_littleO {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {E : Set X} {g : X}
    {e b : ℕ} {AE : X ≃L[ℝ] U e × U b} {ΩE : Set (U e)} {γ : U e → U b} {WE : Set X}
    (hgE : IsGraphAt 1 E g AE ΩE γ WE) (L : X →L[ℝ] ℝ) (hL : ∀ u, L (AE.symm (u, 0)) = 0)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ y in 𝓝 g, y ∈ E → |L y - L g| ≤ η * ‖y - g‖ := by
  have hd : HasFDerivAt γ (0 : U e →L[ℝ] U b) 0 := by
    have hda := (hgE.2.2.1.contDiffAt (hgE.1.mem_nhds hgE.2.1)).differentiableAt (by norm_num)
    rw [← hgE.2.2.2.2.1]; exact hda.hasFDerivAt
  have ho : (fun s => γ s) =o[𝓝 0] fun s => s := by
    have := hd.isLittleO
    simpa [hgE.2.2.2.1] using this
  set C1 := ‖L‖ * ‖(AE.symm : U e × U b →L[ℝ] X)‖ + 1 with hC1
  set C2 := ‖(AE : X →L[ℝ] U e × U b)‖ + 1 with hC2
  have hC1p : 0 < C1 := by positivity
  have hC2p : 0 < C2 := by positivity
  have hγ := ho.def (show 0 < η / (C1 * C2) by positivity)
  have hcoord : Tendsto (graphCoord g AE) (𝓝 g) (𝓝 0) := by
    have := (continuous_graphCoord g AE).tendsto g
    simpa [graphCoord] using this
  filter_upwards [hcoord.eventually hγ, hgE.2.2.2.2.2.1.mem_nhds hgE.2.2.2.2.2.2.1] with y hy hyW
  intro hyE
  obtain ⟨-, hpar⟩ := IsGraphAt.coord_mem hgE hyE hyW
  set s := graphCoord g AE y with hs
  have hyg : y - g = AE.symm (s, γ s) := by
    conv_lhs => rw [← hpar]
    simp [graphParam]
  have hsplit : AE.symm (s, γ s) = AE.symm (s, 0) + AE.symm (0, γ s) := by
    rw [← map_add]; simp
  have hLy : L y - L g = L (AE.symm (0, γ s)) := by
    rw [← map_sub, hyg, hsplit, map_add, hL, zero_add]
  have hns : ‖s‖ ≤ ‖(AE : X →L[ℝ] U e × U b)‖ * ‖y - g‖ := by
    have h1 : ‖s‖ ≤ ‖AE (y - g)‖ := by
      rw [hs]; exact norm_fst_le _
    exact h1.trans ((AE : X →L[ℝ] U e × U b).le_opNorm _)
  have hk : ‖((0 : U e), γ s)‖ = ‖γ s‖ := by simp [Prod.norm_def]
  have h2 : |L (AE.symm (0, γ s))| ≤ C1 * ‖γ s‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖L (AE.symm (0, γ s))‖ ≤ ‖L‖ * ‖AE.symm (0, γ s)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖(AE.symm : U e × U b →L[ℝ] X)‖ * ‖((0 : U e), γ s)‖) :=
          mul_le_mul_of_nonneg_left ((AE.symm : U e × U b →L[ℝ] X).le_opNorm _) (norm_nonneg _)
      _ ≤ C1 * ‖γ s‖ := by
          rw [hk, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [hLy]
  calc |L (AE.symm (0, γ s))| ≤ C1 * ‖γ s‖ := h2
    _ ≤ C1 * (η / (C1 * C2) * ‖s‖) := mul_le_mul_of_nonneg_left hy hC1p.le
    _ ≤ C1 * (η / (C1 * C2) * (C2 * ‖y - g‖)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hns.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) ?_) hC1p.le
        positivity
    _ = η * ‖y - g‖ := by field_simp

end ProjectiveFaces.Variation
