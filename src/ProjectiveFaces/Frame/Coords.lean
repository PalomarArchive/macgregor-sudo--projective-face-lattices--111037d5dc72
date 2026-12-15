module

public import ProjectiveFaces.Frame.Defs

/-!
# Vertex coordinates and the separating functionals `h_s`

For a frame `e` with vertex coordinates `a` (proof of Theorem 5.2):

* `exists_vertexCoords`: vertex coordinates exist (Lemma 2.1 for each opposite hyperplane face).
* `a_vertex`: `a_i (1, e_j) = δ_{ij}`; `a_sideSp`: every `a_k` vanishes on every side space
  ("`a_i` vanishes on `X_{iℓ}` by definition and on `X_{kℓ}` for `i ∉ {k, ℓ}`").
* For `i ≠ j`, a point `s` of `L_{ij}` and an exposing functional `g` of the hyperplane face
  `s ⊔ F_{[n]∖{i,j}}` (the paper's `h_s`): `g` kills `(1, e_k)` for `k ∉ {i,j}` and every side
  space other than `X_{ij}` (`g_vertex`, `g_side`), hence `g_assemble`.
* `pair_zero`: if all these `g` kill an assembled vector, its `e_i`, `e_j` and `X_{ij}` components
  vanish (the directness argument of the paper).
-/

@[expose] public section

namespace ProjectiveFaces.Frame

open Set Module Order
open ProjectiveFacesTargets
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence
open ProjectiveFaces.Projection (spanLift)

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}

theorem IsExposing.smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K F : Set V}
    {g : ℝ × V →ₗ[ℝ] ℝ} (hg : IsExposing K F g) {c : ℝ} (hc : 0 < c) : IsExposing K F (c • g) := by
  refine ⟨fun z hz => ?_, fun z => ?_⟩
  · simpa using mul_nonneg hc.le (hg.1 z hz)
  · simp only [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne', false_or]
    exact hg.2 z

theorem spanLift_mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A B : Set V} (h : A ⊆ B) :
    spanLift A ≤ spanLift B :=
  Submodule.span_mono (image_mono h)

section Frame

variable (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) (hcv : Convex ℝ K) (hd : HasProjDim ℒ r)
  (hr : 2 ≤ r) {hf : Flat ℒ ≃o Face K} (hn : n = r + 1) {p : Fin n → P} {e : Fin n → U N}
  (hF : IsFrame hf p e)

include hP hcv hd hr hn hF in
/-- Vertex coordinates exist. -/
theorem exists_vertexCoords : ∃ a, IsVertexCoords hf p e a := by
  have key : ∀ i, ∃ g : ℝ × U N →ₗ[ℝ] ℝ, IsExposing K (hf (oppFlat ℒ p i)).1 g ∧
      g (liftPt (e i)) = 1 := by
    intro i
    obtain ⟨g, hg⟩ := exists_isExposing hcv hf (isCoatom_opp hP hd hn hF i)
      (opp_ne_bot hP hd hn hF hr i)
    have hei : e i ∉ (hf (oppFlat ℒ p i)).1 := by
      rw [vertex_mem_iff hF, oppFlat, pt_le_cflatP_iff hF]; simp
    have hpos := hg.pos (face_convex hf _) (vertex_extreme hf (hF.vertex i)).1 hei
    refine ⟨(g (liftPt (e i)))⁻¹ • g, hg.smul (inv_pos.2 hpos), ?_⟩
    simp [hpos.ne']
  choose a ha using key
  exact ⟨a, ha⟩

variable {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)} (ha : IsVertexCoords hf p e a)

include ha in
theorem a_zero_of_le {i : Fin n} {A : Flat ℒ} (hA : A ≤ oppFlat ℒ p i) {z : ℝ × U N}
    (hz : z ∈ spanLift (hf A).1) : a i z = 0 :=
  (ha i).1.zero_span (spanLift_mono ((coe_le_coe_iff hf).2 hA) hz)

include hF ha in
/-- `a_i (1, e_j) = δ_{ij}`. -/
theorem a_vertex (i j : Fin n) : a i (liftPt (e j)) = if j = i then 1 else 0 := by
  split_ifs with h
  · subst h; exact (ha j).2
  · refine (ha i).1.zero_of_mem ?_
    rw [vertex_mem_iff hF, oppFlat, pt_le_cflatP_iff hF]; simpa using h

include ha in
theorem a_nonneg (i : Fin n) {x : U N} (hx : x ∈ K) : 0 ≤ a i (liftPt x) := (ha i).1.nonneg hx

include hF ha in
/-- Every vertex coordinate vanishes on every side space. -/
theorem a_sideSp (k i j : Fin n) {x : ℝ × U N} (hx : x ∈ sideSp hf p a i j) : a k x = 0 := by
  by_cases hki : k = i
  · subst hki; exact hx.1.2
  by_cases hkj : k = j
  · subst hkj; exact hx.2
  refine a_zero_of_le ha ?_ hx.1.1
  rw [edge_eq_cflatP, oppFlat, cflatP_le_iff hF]
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl <;> simp [Ne.symm hki, Ne.symm hkj]

include hF in
theorem vertex_mem_spanLift {i : Fin n} {A : Flat ℒ} (h : pt ℒ (p i) ≤ A) :
    liftPt (e i) ∈ spanLift (hf A).1 :=
  Submodule.subset_span (mem_image_of_mem _ ((vertex_mem_iff hF i A).2 h))

include hF in
theorem vertex_mem_edge_left (i j : Fin n) : liftPt (e i) ∈ spanLift (hf (edge ℒ p i j)).1 :=
  vertex_mem_spanLift hF le_sup_left

include hF in
theorem vertex_mem_edge_right (i j : Fin n) : liftPt (e j) ∈ spanLift (hf (edge ℒ p i j)).1 :=
  vertex_mem_spanLift hF le_sup_right

section Hyp

variable {i j : Fin n} {s : P} {g : ℝ × U N →ₗ[ℝ] ℝ}
  (hg : IsExposing K (hf (hypFlat ℒ p i j s)).1 g)

include hF hg in
/-- `h_s (1, e_m) = 0` for `m ∉ {i, j}`. -/
theorem g_vertex {m : Fin n} (hmi : m ≠ i) (hmj : m ≠ j) : g (liftPt (e m)) = 0 := by
  refine hg.zero_of_mem ((vertex_mem_iff hF m _).2 (le_trans ?_ le_sup_right))
  rw [pt_le_cflatP_iff hF]; simp [hmi, hmj]

include hP hKc hd hr hF ha hg in
/-- `h_s` kills every side space `X_{kl}` with `k ∉ {i, j}` (on `L_{kl}` smoothness at `e_k` makes
`h_s` a multiple of `a_l`). -/
theorem g_side {k l : Fin n} (hkl : k ≠ l) (hki : k ≠ i) (hkj : k ≠ j) {x : ℝ × U N}
    (hx : x ∈ sideSp hf p a k l) : g x = 0 := by
  have hsm := smoothAt_vertex hf hP hKc hd hr (rank_edge hP hd hF hkl)
    (pt_le_iff.1 (le_sup_left : pt ℒ (p k) ≤ edge ℒ p k l)) (hF.vertex k)
  have h := cross_of_smooth hsm (f₁ := a l) (f₂ := g)
    (fun y hy => a_nonneg ha l (face_subset hf _ hy))
    (by rw [a_vertex hF ha]; simp [hkl])
    (fun y hy => hg.nonneg (face_subset hf _ hy)) (g_vertex hF hg hki hkj)
    (vertex_mem_edge_right hF k l) hx.1.1
  rw [(ha l).2, hx.2, one_mul, mul_zero] at h
  exact h

include hP hKc hd hr hF ha hg in
/-- `h_s` on an assembled vector sees only the `e_i`, `e_j` and `X_{ij}` components. -/
theorem g_assemble (hij : i < j) (v : FrameDom hf p a) :
    g (assemble hf p e a v) = v.1 i * g (liftPt (e i)) + v.1 j * g (liftPt (e j)) +
      g (v.2 ⟨(i, j), hij⟩) := by
  rw [assemble_apply, map_add, map_sum, map_sum]
  have h1 : ∑ m, g (v.1 m • liftPt (e m)) =
      v.1 i * g (liftPt (e i)) + v.1 j * g (liftPt (e j)) := by
    rw [Fintype.sum_eq_add i j hij.ne]
    · simp
    · intro m ⟨hmi, hmj⟩
      rw [map_smul, g_vertex hF hg hmi hmj, smul_zero]
  have h2 : ∑ q : Pair n, g (v.2 q) = g (v.2 ⟨(i, j), hij⟩) := by
    refine Fintype.sum_eq_single _ fun q hq => ?_
    obtain ⟨⟨k, l⟩, hkl⟩ := q
    have hx := (v.2 ⟨(k, l), hkl⟩).2
    simp only at hkl hx
    by_cases hk : k ≠ i ∧ k ≠ j
    · exact g_side hP hKc hd hr hF ha hg hkl.ne hk.1 hk.2 hx
    · have hl : l ≠ i ∧ l ≠ j := by
        push Not at hk
        refine ⟨fun hli => ?_, fun hlj => ?_⟩
        · subst hli
          by_cases hki : k = l
          · exact absurd hki hkl.ne
          · have := hk hki; subst this; exact absurd (hkl.trans hij) (lt_irrefl _)
        · subst hlj
          by_cases hki : k = i
          · subst hki; exact hq rfl
          · have := hk hki; subst this; exact absurd hkl (lt_irrefl _)
      have hx' : ((v.2 ⟨(k, l), hkl⟩ : sideSp hf p a k l) : ℝ × U N) ∈ sideSp hf p a l k := by
        rw [sideSp_symm]; exact hx
      exact g_side hP hKc hd hr hF ha hg hkl.ne' hl.1 hl.2 hx'
  rw [h1, h2]

end Hyp

include hP hKc hcv hd hr hn hF ha in
/-- **Pair separation.** If every exposing functional of every hyperplane face
`s ⊔ F_{[n]∖{i,j}}`, `s ∈ L_{ij}`, kills an assembled vector, then its `e_i`, `e_j` and `X_{ij}`
components vanish. -/
theorem pair_zero {i j : Fin n} (hij : i < j) (v : FrameDom hf p a)
    (hv : ∀ s ∈ (edge ℒ p i j : Set P), ∀ g,
      IsExposing K (hf (hypFlat ℒ p i j s)).1 g → g (assemble hf p e a v) = 0) :
    v.1 i = 0 ∧ v.1 j = 0 ∧ v.2 ⟨(i, j), hij⟩ = 0 := by
  set x : ℝ × U N := ↑(v.2 ⟨(i, j), hij⟩)
  have hx : x ∈ sideSp hf p a i j := (v.2 ⟨(i, j), hij⟩).2
  set w := v.1 i • liftPt (e i) + v.1 j • liftPt (e j) + x
  have hw : w ∈ spanLift (hf (edge ℒ p i j)).1 :=
    Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (vertex_mem_edge_left hF i j))
      (Submodule.smul_mem _ _ (vertex_mem_edge_right hF i j))) hx.1.1
  have hw0 : w = 0 := by
    refine sep_line hf hP hKc hcv hd hr (rank_edge hP hd hF hij.ne) (edge_inf_compl hP hd hF)
      (edge_sup_compl hP hd hn hF) hw fun s hs g hg => ?_
    have := g_assemble hP hKc hd hr hF ha hg hij v
    rw [hv s hs g hg] at this
    simp only [w, map_add, map_smul, smul_eq_mul]
    linarith
  have hai : a i w = v.1 i := by
    simp only [w, map_add, map_smul, smul_eq_mul, a_vertex hF ha, a_sideSp hF ha i i j hx]
    simp [hij.ne']
  have haj : a j w = v.1 j := by
    simp only [w, map_add, map_smul, smul_eq_mul, a_vertex hF ha, a_sideSp hF ha j i j hx]
    simp [hij.ne]
  rw [hw0, map_zero] at hai haj
  refine ⟨hai.symm, haj.symm, ?_⟩
  ext1
  have : x = w - v.1 i • liftPt (e i) - v.1 j • liftPt (e j) := by simp only [w]; abel
  show x = 0
  rw [this, hw0, ← hai, ← haj]; simp

end Frame

end ProjectiveFaces.Frame
