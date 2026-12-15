module

public import ProjectiveFaces.PerturbedVeronese.Cone
public import ProjectiveFaces.Atlas

/-!
# Example 8.4: `M_ε` is a smooth surface

Three pivot charts: for `k ∈ {0, 1, 2}` the map `s ↦ Ŷ(u)`, `u_k = 1`, `u_{k+1} = s₀`,
`u_{k+2} = s₁` (indices mod 3), with the smooth left inverse
`x ↦ (X̃_{k+1,k}/X̃_{kk}, X̃_{k+2,k}/X̃_{kk})` on `{X̃_{kk} > 0}`, where `X̃` is the symmetric matrix of
`x − ε x₀² e₄` (the inverse polynomial map). By `ProjectiveFaces.Atlas.graphOfParam` (inverse
function theorem) `M_ε` is a smooth local graph over `ℝ²` at each of its points.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace ProjectiveFaces.PerturbedVeronese

open ProjectiveFacesTargets ProjectiveFaces.PointwiseExamples

/-- The vector `u` with `u_k = 1`, `u_{k+1} = s₀`, `u_{k+2} = s₁`. -/
def ins (k : Fin 3) (s : U 2) : U 3 := fun i => if i = k then 1 else if i = k + 1 then s 0 else s 1

theorem ins_self (k : Fin 3) (s : U 2) : ins k s k = 1 := by simp [ins]

theorem ins_ne_zero (k : Fin 3) (s : U 2) : ins k s ≠ 0 := fun h => by
  have := congrFun h k; rw [ins_self] at this; simp at this

/-- The entries of the symmetric trace-one matrix with coordinates `x`. -/
def ment (x : U 5) (i j : Fin 3) : ℝ := !![x 0, x 2, x 3; x 2, x 1, x 4; x 3, x 4, 1 - x 0 - x 1] i j

theorem shift_yhat (ε : ℝ) (u : U 3) : shift (-ε) (yhat ε u) = yhat 0 u := by
  funext i; fin_cases i <;> simp [shift, yhat] <;> ring

theorem ment_yhat (ε : ℝ) {u : U 3} (hu : u ≠ 0) (i j : Fin 3) :
    ment (shift (-ε) (yhat ε u)) i j = u i * u j / rr u := by
  have hr := (rr_pos hu).ne'
  rw [shift_yhat]
  fin_cases i <;> fin_cases j <;> simp [ment, yhat] <;> field_simp <;> simp [rr] <;> ring

/-- The left inverse of the chart `k`. -/
def chartInv (ε : ℝ) (k : Fin 3) (x : U 5) : U 2 :=
  ![ment (shift (-ε) x) (k + 1) k / ment (shift (-ε) x) k k,
    ment (shift (-ε) x) (k + 2) k / ment (shift (-ε) x) k k]

/-- The open set `{X̃_{kk} > 0}`. -/
def chartSet (ε : ℝ) (k : Fin 3) : Set (U 5) := {x | 0 < ment (shift (-ε) x) k k}

theorem contDiff_ment (ε : ℝ) (i j : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x => ment (shift (-ε) x) i j) := by
  fin_cases i <;> fin_cases j <;> simp [ment, shift] <;> fun_prop

theorem isOpen_chartSet (ε : ℝ) (k : Fin 3) : IsOpen (chartSet ε k) :=
  isOpen_lt continuous_const (contDiff_ment ε k k (n := 0)).continuous

theorem contDiffOn_chartInv (ε : ℝ) (k : Fin 3) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (chartInv ε k) (chartSet ε k) := by
  intro x hx
  have hx' : 0 < ment (shift (-ε) x) k k := hx
  have hne : ment (shift (-ε) x) k k ≠ 0 := hx'.ne'
  refine ContDiffAt.contDiffWithinAt ?_
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact ((contDiff_ment ε (k + 1) k).contDiffAt).div (contDiff_ment ε k k).contDiffAt hne
  · exact ((contDiff_ment ε (k + 2) k).contDiffAt).div (contDiff_ment ε k k).contDiffAt hne

theorem contDiff_ins (k : Fin 3) {n : WithTop ℕ∞} : ContDiff ℝ n (ins k) := by
  refine contDiff_pi.2 fun i => ?_
  unfold ins
  split_ifs <;> fun_prop

theorem contDiff_chart (ε : ℝ) (k : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun s => yhat ε (ins k s)) :=
  contDiff_iff_contDiffAt.2 fun s =>
    (contDiffAt_yhat ε (ins_ne_zero k s)).comp s (contDiff_ins k).contDiffAt

theorem ins_succ (k : Fin 3) (s : U 2) : ins k s (k + 1) = s 0 := by
  fin_cases k <;> simp [ins]

theorem ins_succ2 (k : Fin 3) (s : U 2) : ins k s (k + 2) = s 1 := by
  fin_cases k <;> simp [ins]

theorem chartInv_chart (ε : ℝ) (k : Fin 3) (s : U 2) :
    chartInv ε k (yhat ε (ins k s)) = s := by
  have hu := ins_ne_zero k s
  have hr := (rr_pos hu).ne'
  simp only [chartInv, ment_yhat ε hu, ins_self, ins_succ, ins_succ2]
  funext i; fin_cases i <;> simp <;> field_simp

theorem chart_mem (ε : ℝ) (k : Fin 3) (s : U 2) : yhat ε (ins k s) ∈ chartSet ε k := by
  have hu := ins_ne_zero k s
  simp only [chartSet, Set.mem_ofPred_eq]
  rw [ment_yhat ε hu, ins_self]
  have := rr_pos hu
  positivity

theorem ins_scale (k : Fin 3) {u : U 3} (hk : u k ≠ 0) :
    ins k ![u (k + 1) / u k, u (k + 2) / u k] = (u k)⁻¹ • u := by
  funext i
  fin_cases k <;> fin_cases i <;> simp [ins] at hk ⊢ <;> field_simp

theorem surf_inter_chart (ε : ℝ) (k : Fin 3) :
    surf ε ∩ chartSet ε k = (fun s => yhat ε (ins k s)) '' Set.univ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨u, hu, rfl⟩, hx⟩
    rw [mem_unitSphere] at hu
    have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp [rr] at hu
    have hy := yhat_unit ε hu
    rw [← hy] at hx ⊢
    have hk : u k ≠ 0 := by
      intro h0
      have : 0 < ment (shift (-ε) (yhat ε u)) k k := hx
      rw [ment_yhat ε hu0, h0] at this; simp at this
    refine ⟨![u (k + 1) / u k, u (k + 2) / u k], Set.mem_univ _, ?_⟩
    simp only
    rw [ins_scale k hk, yhat_smul ε (inv_ne_zero hk)]
  · rintro _ ⟨s, -, rfl⟩
    exact ⟨yhat_mem ε _, chart_mem ε k s⟩

/-- **`M_ε` is a smooth surface.** At each point there is a `C^∞` local graph over `ℝ²`. -/
theorem surf_graph (ε : ℝ) {p : U 5} (hp : p ∈ surf ε) : ∃ (b : ℕ) (f : U 2 → U b),
    GraphAt ∞ (surf ε) p 2 b f := by
  obtain ⟨w, hw, rfl⟩ := hp
  rw [mem_unitSphere] at hw
  have hw0 : ∃ k, w k ≠ 0 := by
    by_contra h; simp only [not_exists, not_not] at h
    simp [rr, h] at hw
  obtain ⟨k, hk⟩ := hw0
  have hpt : yhat ε (ins k ![w (k + 1) / w k, w (k + 2) / w k]) = ymap ε w := by
    rw [ins_scale k hk, yhat_smul ε (inv_ne_zero hk), yhat_unit ε hw]
  rw [← hpt]
  exact ProjectiveFaces.Atlas.graphOfParam (by simp) (Module.finrank_fin_fun ℝ) isOpen_univ
    (isOpen_chartSet ε k) (contDiff_chart ε k).contDiffOn (contDiffOn_chartInv ε k)
    (fun s _ => chart_mem ε k s) (fun s _ => chartInv_chart ε k s) (surf_inter_chart ε k)
    (Set.mem_univ _)

theorem surf_embedded (ε : ℝ) : Embedded ∞ (surf ε) 2 := fun _ hp => surf_graph ε hp

end ProjectiveFaces.PerturbedVeronese
