module

public import ProjectiveFaces.Frame.Plane

/-!
# Frames, vertex coordinates and side spaces

Setting of the proof of Theorem 5.2. A *frame* is an ordered family `p : Fin n → P` of independent
points of the projective space (`n` points of a projective space of dimension `n - 1` lying in no
hyperplane), with the corresponding extreme points `e i` of `K` (`IsFrame`).

* `cflatP ℒ p I` is the coordinate flat `F_I`, the join of the points indexed by `I`;
  `oppFlat ℒ p i` is the hyperplane opposite `e i`; `edge ℒ p i j` is the line `L_{ij}`.
* `IsVertexCoords hf p e a`: `a i` exposes the hyperplane face opposite `e i` and `a i (1, e i) = 1`
  (the paper's vertex coordinates).
* `sideSp hf p a i j = E_{L_ij} ∩ ker a_i ∩ ker a_j` (the paper's `X_{ij}`).
* `Pair n` is the set of index pairs `i < j`; `assemble` is the linear map
  `(c, x) ↦ ∑ c_i (1, e_i) + ∑_{i<j} x_{ij}`.
* `hypFlat ℒ p i j s = s ⊔ F_{[n] ∖ {i,j}}`, the hyperplane joining a point `s` of `L_{ij}` to all
  vertices except `e_i`, `e_j` (the paper's `h_s` exposes its face).
-/

@[expose] public section

namespace ProjectiveFaces.Frame

open Set Module Order
open ProjectiveFacesTargets
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence
open ProjectiveFaces.Projection (spanLift)

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}

/-- A frame: independent points `p i` of the projective space, with `e i` the extreme point of `K`
whose face is the face of `p i`. -/
structure IsFrame (hf : Flat ℒ ≃o Face K) (p : Fin n → P) (e : Fin n → U N) : Prop where
  indep : iSupIndep fun i => pt ℒ (p i)
  vertex : ∀ i, (hf (pt ℒ (p i))).1 = {e i}

/-- The coordinate flat `F_I`: the join of the frame points indexed by `I`. -/
def cflatP (ℒ : Set (Set P)) (p : Fin n → P) (I : Finset (Fin n)) : Flat ℒ :=
  cflat (fun i => pt ℒ (p i)) I

/-- The hyperplane opposite the `i`-th frame point. -/
def oppFlat (ℒ : Set (Set P)) (p : Fin n → P) (i : Fin n) : Flat ℒ :=
  cflatP ℒ p (Finset.univ.erase i)

/-- The line `L_{ij}` through the `i`-th and `j`-th frame points. -/
def edge (ℒ : Set (Set P)) (p : Fin n → P) (i j : Fin n) : Flat ℒ := pt ℒ (p i) ⊔ pt ℒ (p j)

/-- The hyperplane joining a point `s` to all frame points except the `i`-th and `j`-th. -/
def hypFlat (ℒ : Set (Set P)) (p : Fin n → P) (i j : Fin n) (s : P) : Flat ℒ :=
  pt ℒ s ⊔ cflatP ℒ p (Finset.univ \ {i, j})

/-- Vertex coordinates: `a i` is an exposing functional of the hyperplane face opposite `e i`,
normalized by `a i (1, e i) = 1`. -/
def IsVertexCoords (hf : Flat ℒ ≃o Face K) (p : Fin n → P) (e : Fin n → U N)
    (a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)) : Prop :=
  ∀ i, IsExposing K (hf (oppFlat ℒ p i)).1 (a i) ∧ a i (liftPt (e i)) = 1

/-- The side space `X_{ij} = E_{L_ij} ∩ ker a_i ∩ ker a_j`. -/
noncomputable def sideSp (hf : Flat ℒ ≃o Face K) (p : Fin n → P) (a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ))
    (i j : Fin n) : Submodule ℝ (ℝ × U N) :=
  spanLift (hf (edge ℒ p i j)).1 ⊓ LinearMap.ker (a i) ⊓ LinearMap.ker (a j)

/-- Ordered index pairs `i < j`. -/
abbrev Pair (n : ℕ) := {q : Fin n × Fin n // q.1 < q.2}

/-- The coordinate domain `ℝⁿ × ∏_{i<j} X_{ij}` of the frame decomposition. -/
abbrev FrameDom (hf : Flat ℒ ≃o Face K) (p : Fin n → P) (a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)) :=
  (Fin n → ℝ) × ((q : Pair n) → sideSp hf p a q.1.1 q.1.2)

/-- The assembly map `(c, x) ↦ ∑ c_i (1, e_i) + ∑_{i<j} x_{ij}`. -/
noncomputable def assemble (hf : Flat ℒ ≃o Face K) (p : Fin n → P) (e : Fin n → U N)
    (a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)) : FrameDom hf p a →ₗ[ℝ] ℝ × U N :=
  (∑ i, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (liftPt (e i))) ∘ₗ
      LinearMap.fst ℝ _ _ +
    (∑ q : Pair n, (sideSp hf p a q.1.1 q.1.2).subtype ∘ₗ
      (LinearMap.proj q : ((q : Pair n) → sideSp hf p a q.1.1 q.1.2) →ₗ[ℝ] _)) ∘ₗ
      LinearMap.snd ℝ _ _

theorem assemble_apply (hf : Flat ℒ ≃o Face K) (p : Fin n → P) (e : Fin n → U N)
    (a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)) (v : FrameDom hf p a) :
    assemble hf p e a v = ∑ i, v.1 i • liftPt (e i) + ∑ q : Pair n, (v.2 q : ℝ × U N) := by
  simp [assemble]

theorem sideSp_symm (hf : Flat ℒ ≃o Face K) (p : Fin n → P) (a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ))
    (i j : Fin n) : sideSp hf p a j i = sideSp hf p a i j := by
  simp only [sideSp, edge, sup_comm (pt ℒ (p j))]
  rw [inf_right_comm]

theorem edge_comm (p : Fin n → P) (i j : Fin n) : edge ℒ p j i = edge ℒ p i j := by
  simp [edge, sup_comm]

theorem edge_eq_cflatP (p : Fin n → P) (i j : Fin n) : edge ℒ p i j = cflatP ℒ p {i, j} := by
  simp [edge, cflatP, cflat_pair]

section Frame

variable (hP : IsProjectiveSpace ℒ) (hd : HasProjDim ℒ r) {hf : Flat ℒ ≃o Face K}
  (hn : n = r + 1) {p : Fin n → P} {e : Fin n → U N} (hF : IsFrame hf p e)
include hF

omit hF in
theorem frame_atom (p : Fin n → P) (i : Fin n) : IsAtom (pt ℒ (p i)) := isAtom_pt _

theorem frame_injective : Function.Injective p := by
  have h := hF.indep.injective (fun i => (isAtom_pt (p i)).1)
  exact fun i j hij => h (by simp [hij])

theorem vertex_mem_iff (i : Fin n) (A : Flat ℒ) : e i ∈ (hf A).1 ↔ pt ℒ (p i) ≤ A :=
  mem_face_iff_le hf (hF.vertex i) A

theorem pt_le_cflatP_iff (i : Fin n) (I : Finset (Fin n)) : pt ℒ (p i) ≤ cflatP ℒ p I ↔ i ∈ I := by
  constructor
  · intro h; by_contra hi
    exact not_le_cflat (fun j => isAtom_pt (p j)) hF.indep hi h
  · exact fun h => le_cflat (f := fun j => pt ℒ (p j)) h

theorem cflatP_le_iff {I J : Finset (Fin n)} : cflatP ℒ p I ≤ cflatP ℒ p J ↔ I ⊆ J :=
  cflat_le_iff (fun j => isAtom_pt (p j)) hF.indep

include hP hd

theorem rank_cflatP (I : Finset (Fin n)) : rank (cflatP ℒ p I) = I.card :=
  rank_cflat (fun j => isAtom_pt (p j)) hF.indep hP hd I

theorem cflatP_inf (I J : Finset (Fin n)) :
    cflatP ℒ p I ⊓ cflatP ℒ p J = cflatP ℒ p (I ∩ J) :=
  cflat_inf (fun j => isAtom_pt (p j)) hF.indep hP hd I J

include hn in
theorem cflatP_univ : cflatP ℒ p Finset.univ = ⊤ :=
  cflat_univ (fun j => isAtom_pt (p j)) hF.indep hP hd hn

theorem rank_edge {i j : Fin n} (hij : i ≠ j) : rank (edge ℒ p i j) = 2 := by
  rw [edge_eq_cflatP, rank_cflatP hP hd hF, Finset.card_pair hij]

include hn in
theorem isCoatom_opp (i : Fin n) : IsCoatom (oppFlat ℒ p i) :=
  isCoatom_cflat_erase (fun j => isAtom_pt (p j)) hF.indep hP hd hn i

include hn in
theorem opp_ne_bot (hr : 2 ≤ r) (i : Fin n) : oppFlat ℒ p i ≠ ⊥ := by
  intro h
  have := rank_cflatP hP hd hF (Finset.univ.erase i)
  rw [oppFlat] at h; rw [h, ProjectiveFaces.Incidence.rank_bot,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
  omega

/-- The complement flat `F_{[n] ∖ {i,j}}` of a line `L_{ij}` meets it in `⊥` and joins it to `⊤`. -/
theorem edge_inf_compl {i j : Fin n} :
    edge ℒ p i j ⊓ cflatP ℒ p (Finset.univ \ {i, j}) = ⊥ := by
  rw [edge_eq_cflatP, cflatP_inf hP hd hF]
  simp [cflatP]

include hn in
theorem edge_sup_compl {i j : Fin n} :
    edge ℒ p i j ⊔ cflatP ℒ p (Finset.univ \ {i, j}) = ⊤ := by
  rw [edge_eq_cflatP, cflatP, cflatP, ← cflat_union, Finset.union_sdiff_of_subset
    (Finset.subset_univ _)]
  exact cflatP_univ hP hd hn hF

include hn in
/-- `s ⊔ F_{[n] ∖ {i,j}}` is a hyperplane for every point `s` of `L_{ij}`. -/
theorem hyp_coatom {i j : Fin n} (hij : i ≠ j) {s : P} (hs : s ∈ (edge ℒ p i j : Set P)) :
    IsCoatom (hypFlat ℒ p i j s) ∧ hypFlat ℒ p i j s ≠ ⊥ := by
  have := isModularLattice hP
  set C := cflatP ℒ p (Finset.univ \ {i, j})
  have hrk := rankFormula (edge ℒ p i j) C (height_ne_top' hd _)
  rw [edge_sup_compl hP hd hn hF, edge_inf_compl hP hd hF, rank_top hd,
    ProjectiveFaces.Incidence.rank_bot, rank_edge hP hd hF hij] at hrk
  have hsC : ¬ pt ℒ s ≤ C := fun h => by
    have : pt ℒ s ≤ edge ℒ p i j ⊓ C := le_inf (pt_le_iff.2 hs) h
    rw [edge_inf_compl hP hd hF] at this; exact (isAtom_pt s).1 (le_bot_iff.1 this)
  have h1 := rank_sup_atom (isAtom_pt s) hsC (height_ne_top' hd _)
  refine ⟨isCoatom_of_rank hP hd (by rw [hypFlat, sup_comm, h1]; omega), fun h => ?_⟩
  have : pt ℒ s ≤ ⊥ := h ▸ le_sup_left
  exact (isAtom_pt s).1 (le_bot_iff.1 this)

end Frame

end ProjectiveFaces.Frame
