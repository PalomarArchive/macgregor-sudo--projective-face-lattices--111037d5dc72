module

public import ProjectiveFaces.Frame.Span

/-!
# The decomposition along a frame (proof of Theorem 5.2, first part)

Let `K` be compact and convex with faces forming the flats of a projective space of dimension
`r ≥ 2`, and let `e₀, …, e_r` be a frame (`n = r + 1` independent points) with vertex coordinates
`a_i` (exposing functionals of the opposite hyperplane faces, `a_i (1, e_i) = 1`). Then

  `E_K = ⊕_i ℝ (1, e_i) ⊕ ⊕_{i<j} X_{ij}`,  `X_{ij} = E_{L_ij} ∩ ker a_i ∩ ker a_j`,

each `X_{ij}` has the common dimension `d ≥ 1` (line faces have dimension `d + 1`), and
`dim E_K = n + d · n(n-1)/2` (`frameDecomp`, `frameEquiv`).
-/

@[expose] public section

namespace ProjectiveFaces.Frame

open Set Module Order
open ProjectiveFacesTargets
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence
open ProjectiveFaces.Projection (spanLift)

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}

/-- There are `n choose 2` ordered pairs `i < j` in `Fin n`. -/
theorem card_pair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  classical
  rw [← Finset.card_univ]
  have h2 : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = n.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← h2]
  refine Finset.card_bij (fun q _ => ({q.1.1, q.1.2} : Finset (Fin n))) ?_ ?_ ?_
  · intro q _
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact Finset.card_pair q.2.ne
  · rintro ⟨⟨a, b⟩, hab⟩ _ ⟨⟨c, d⟩, hcd⟩ _ h
    simp only at h hab hcd
    have hc : c ∈ ({a, b} : Finset (Fin n)) := h ▸ Finset.mem_insert_self c {d}
    have hd : d ∈ ({a, b} : Finset (Fin n)) := h ▸ by simp
    have ha : a ∈ ({c, d} : Finset (Fin n)) := h.symm ▸ Finset.mem_insert_self a {b}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd ha
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact absurd hcd (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (hab.trans hcd) (lt_irrefl _)
    · exact absurd hcd (lt_irrefl _)
  · intro s hs
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨⟨(a, b), h⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨(b, a), h⟩, Finset.mem_univ _, Finset.pair_comm b a⟩

/-- Frames exist: `r + 1` independent points of a projective space of dimension `r`, with their
extreme points. -/
theorem exists_isFrame (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) (hd : HasProjDim ℒ r)
    (hf : Flat ℒ ≃o Face K) : ∃ (p : Fin (r + 1) → P) (e : Fin (r + 1) → U N), IsFrame hf p e := by
  have := isModularLattice hP
  obtain ⟨T, hTa, hTi, -, hTc⟩ := exists_basis (height_top_ne hd) (⊤ : Flat ℒ)
  rw [rank_top hd] at hTc
  have hat : ∀ t : T, ∃ b, t.1 = pt ℒ b := fun t => isAtom_iff.1 (hTa t.1 t.2)
  choose b hb using hat
  set σ : Fin (r + 1) ≃ T := (T.equivFin.trans (finCongr hTc)).symm
  refine ⟨fun i => b (σ i), fun i => (exists_vertex hf hKc (b (σ i))).choose,
    ⟨?_, fun i => (exists_vertex hf hKc _).choose_spec⟩⟩
  have h1 := (sSupIndep_iff _).1 hTi
  have h2 : iSupIndep (fun i : Fin (r + 1) => ((σ i : T) : Flat ℒ)) :=
    h1.comp (f := fun i => (⟨(σ i).1, (σ i).2⟩ : (T : Set (Flat ℒ))))
      (fun i j hij => σ.injective (Subtype.ext (congrArg Subtype.val hij)))
  convert h2 using 1
  funext i; exact (hb (σ i)).symm

section Main

variable (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) (hcv : Convex ℝ K) (hd : HasProjDim ℒ r)
  (hr : 2 ≤ r) {hf : Flat ℒ ≃o Face K} (hn : n = r + 1) {p : Fin n → P} {e : Fin n → U N}
  (hF : IsFrame hf p e) {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)} (ha : IsVertexCoords hf p e a)
include hP hKc hcv hd hr hn hF ha

/-- The assembly map is injective: the sum is direct. -/
theorem assemble_injective : Function.Injective (assemble hf p e a) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hpz : ∀ (i j : Fin n) (hij : i < j), v.1 i = 0 ∧ v.1 j = 0 ∧ v.2 ⟨(i, j), hij⟩ = 0 :=
    fun i j hij => pair_zero hP hKc hcv hd hr hn hF ha hij v
      (fun s _ g _ => by rw [hv, map_zero])
  have h2 : 2 ≤ n := by omega
  refine Prod.ext (funext fun i => ?_) (funext fun q => (hpz q.1.1 q.1.2 q.2).2.2)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 (by rw [← h])⟩
  rcases lt_or_gt_of_ne hj with h | h
  · exact (hpz j i h).2.1
  · exact (hpz i j h).1

omit hr in
/-- The assembly map has image exactly the lifted span `E_K`. -/
theorem range_assemble : LinearMap.range (assemble hf p e a) = spanLift K := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [assemble_apply]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun q _ => ?_)
    · exact Submodule.subset_span (mem_image_of_mem _ (vertex_extreme hf (hF.vertex i)).1)
    · exact spanLift_mono (face_subset hf _) (v.2 q).2.1.1
  · have h := spanLift_le_suppImage hP hKc hd hF ha Finset.univ
    rw [cflatP_univ hP hd hn hF, coe_top_face hf hcv] at h
    exact h.trans LinearMap.map_le_range

/-- **The frame decomposition as a linear equivalence** `ℝⁿ × ∏_{i<j} X_{ij} ≃ E_K`, sending
`(c, x)` to `∑ c_i (1, e_i) + ∑_{i<j} x_{ij}`. -/
noncomputable def frameEquiv : FrameDom hf p a ≃ₗ[ℝ] spanLift K :=
  (LinearEquiv.ofInjective _ (assemble_injective hP hKc hcv hd hr hn hF ha)).trans
    (LinearEquiv.ofEq _ _ (range_assemble hP hKc hcv hd hn hF ha))

theorem frameEquiv_apply (v : FrameDom hf p a) :
    (frameEquiv hP hKc hcv hd hr hn hF ha v : ℝ × U N) = assemble hf p e a v := rfl

omit hP hKc hcv hd hr hn in
/-- Each side space `X_{ij}` has dimension `d`, where line faces have lifted span of dimension
`d + 2`. -/
theorem finrank_sideSp {i j : Fin n} (hij : i ≠ j) {d : ℕ}
    (hdim : finrank ℝ (spanLift (hf (edge ℒ p i j)).1) = d + 2) :
    finrank ℝ (sideSp hf p a i j) = d := by
  have h1 := ProjectiveFaces.Triangle.finrank_inf_ker_add_one (spanLift (hf (edge ℒ p i j)).1)
    (a i) (vertex_mem_edge_left hF i j) (by rw [(ha i).2]; exact one_ne_zero)
  have hj : liftPt (e j) ∈ spanLift (hf (edge ℒ p i j)).1 ⊓ LinearMap.ker (a i) :=
    ⟨vertex_mem_edge_right hF i j, by
      show a i (liftPt (e j)) = 0; rw [a_vertex hF ha]; simp [Ne.symm hij]⟩
  have h2 := ProjectiveFaces.Triangle.finrank_inf_ker_add_one _ (a j) hj
    (by rw [(ha j).2]; exact one_ne_zero)
  change finrank ℝ ↥(spanLift (hf (edge ℒ p i j)).1 ⊓ LinearMap.ker (a i) ⊓
    LinearMap.ker (a j)) = d
  omega

/-- **The frame decomposition (Theorem 5.2, proof).** For a frame `e` of `n = r + 1` independent
points and vertex coordinates `a`:

* `a_i (1, e_j) = δ_{ij}`, and every `a_k` vanishes on every side space `X_{ij}`;
* `E_K = ⊕_i ℝ (1, e_i) ⊕ ⊕_{i<j} X_{ij}`: the assembly map is injective with image `E_K`;
* there is `d ≥ 1` with every line face of dimension `d + 1`, every `X_{ij}` (`i ≠ j`) of
  dimension `d`, and `dim E_K = n + d · (n choose 2)`, that is,
  `dim K = r + d r (r + 1) / 2`. -/
theorem frameDecomp :
    (∀ i j, a i (liftPt (e j)) = if j = i then 1 else 0) ∧
    (∀ k i j, ∀ x ∈ sideSp hf p a i j, a k x = 0) ∧
    Function.Injective (assemble hf p e a) ∧
    LinearMap.range (assemble hf p e a) = spanLift K ∧
    ∃ d : ℕ, 1 ≤ d ∧
      (∀ S : Flat ℒ, rank S = 2 → finrank ℝ (vectorSpan ℝ (hf S).1) = d + 1) ∧
      (∀ i j, i ≠ j → finrank ℝ (sideSp hf p a i j) = d) ∧
      finrank ℝ (spanLift K) = n + d * n.choose 2 ∧
      finrank ℝ (vectorSpan ℝ K) + 1 = n + d * n.choose 2 := by
  have h2 : 2 ≤ n := by omega
  set i₀ : Fin n := ⟨0, by omega⟩
  set i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨d, hd1, hdS⟩ := exists_lineDim hf hP hKc hd hr (edge ℒ p i₀ i₁)
    (rank_edge hP hd hF h01)
  have hX : ∀ i j, i ≠ j → finrank ℝ (sideSp hf p a i j) = d := fun i j hij =>
    finrank_sideSp hF ha hij (hdS _ (rank_edge hP hd hF hij)).2
  have hfin : finrank ℝ (spanLift K) = n + d * n.choose 2 := by
    rw [← (frameEquiv hP hKc hcv hd hr hn hF ha).finrank_eq, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_pi_fintype]
    simp only [fun q : Pair n => hX q.1.1 q.1.2 q.2.ne, Finset.sum_const, Finset.card_univ,
      card_pair, smul_eq_mul]
    ring
  have hKne : K.Nonempty := ⟨e i₀, (vertex_extreme hf (hF.vertex i₀)).1⟩
  refine ⟨a_vertex hF ha, fun k i j x hx => a_sideSp hF ha k i j hx,
    assemble_injective hP hKc hcv hd hr hn hF ha, range_assemble hP hKc hcv hd hn hF ha,
    d, hd1, fun S hS => (hdS S hS).1, hX, hfin, ?_⟩
  rw [← hfin, spanLift, lift_span hKne]

end Main

end ProjectiveFaces.Frame
