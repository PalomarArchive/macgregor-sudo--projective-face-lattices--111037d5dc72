module

public import ProjectiveFaces.Faces.Support
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.RelSeries

/-!
# Faces of convex sets in finite dimension

A face of a set `K` in a real vector space is a set `F` with `Convex ℝ F` and `IsExtreme ℝ K F`;
the empty set and `K` itself are faces. This file proves the elementary structure of faces of a
convex set in a finite-dimensional real normed space `V`:

* `faceSpanCut`: a nonempty face is cut out of `K` by its own affine hull, `F = K ∩ aff F`;
* `isClosed_face`: faces of a closed set are closed;
* `subfaceInterval`: for a face `F` of `K`, the faces of `K` contained in `F` are exactly the
  faces of `F`;
* `face_subset_intrinsicFrontier`, `finrank_vectorSpan_lt_of_face`: a proper face lies in the
  relative boundary and has strictly smaller affine dimension;
* `finiteFaceLength`: a strict chain `F₀ ⊂ ⋯ ⊂ Fₙ` of faces has `n ≤ dim K + 1`;
* `exists_maximal_face`, `maximal_face_nonempty`: every proper face lies in a maximal proper face,
  which is nonempty when `K` is compact of dimension at least one;
* `exists_face_of_not_mem_intrinsicInterior`: a point of `K` outside the relative interior lies
  in a proper (exposed) face.

These facts are standard; see R. T. Rockafellar, *Convex Analysis*, Section 18, and
R. Schneider, *Convex Bodies: the Brunn–Minkowski Theory*, Section 2.1.
-/

@[expose] public section

namespace ProjectiveFaces.Faces

open Set Module

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The faces of `K`, ordered by inclusion: sets `F` with `Convex ℝ F` and `IsExtreme ℝ K F`. -/
abbrev Face (K : Set V) : Type _ := {F : Set V // Convex ℝ F ∧ IsExtreme ℝ K F}

/-- For `ε > 0`, the point `y` lies on the open segment from `x` to `y + ε • (y - x)`. -/
theorem mem_openSegment_extend {x y : V} {ε : ℝ} (hε : 0 < ε) :
    y ∈ openSegment ℝ x (y + ε • (y - x)) := by
  have h1 : (1 + ε) ≠ 0 := by positivity
  refine ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity,
    by rw [← add_div, add_comm]; exact div_self h1, ?_⟩
  match_scalars
  · field_simp
    ring
  · field_simp

/-- A face meeting the relative interior of `K` is all of `K`. -/
theorem face_eq_of_mem_intrinsicInterior {K F : Set V} (hF : IsExtreme ℝ K F) {y : V}
    (hyF : y ∈ F) (hyK : y ∈ intrinsicInterior ℝ K) : F = K := by
  refine Subset.antisymm hF.1 fun x hx => ?_
  obtain ⟨ε, hε, hz⟩ := extend_past_intrinsicInterior hyK (subset_affineSpan ℝ K hx)
  exact hF.2 hx hz hyF (mem_openSegment_extend hε)

/-- **`subfaceInterval`.** If `F` is a face of `K` and `G ⊆ F`, then `G` is an extreme subset of
`K` exactly when it is an extreme subset of `F`. In particular a face of a face is a face. -/
theorem subfaceInterval {K F G : Set V} (hF : IsExtreme ℝ K F) (hGF : G ⊆ F) :
    IsExtreme ℝ K G ↔ IsExtreme ℝ F G :=
  ⟨fun h => h.mono hF.1 hGF, fun h => hF.trans h⟩

/-- A face of a face of `K` is a face of `K`. -/
theorem face_trans {K F G : Set V} (hF : IsExtreme ℝ K F) (hG : IsExtreme ℝ F G) :
    IsExtreme ℝ K G :=
  hF.trans hG

/-- A proper face of `K` lies in the relative boundary of `K`. -/
theorem face_subset_intrinsicFrontier {K F : Set V} (hF : IsExtreme ℝ K F) (hFK : F ≠ K) :
    F ⊆ intrinsicFrontier ℝ K := by
  intro y hy
  rw [← intrinsicClosure_sdiff_intrinsicInterior]
  exact ⟨subset_intrinsicClosure (hF.1 hy), fun hyi => hFK (face_eq_of_mem_intrinsicInterior hF hy hyi)⟩

variable [FiniteDimensional ℝ V]

/-- **`faceSpanCut`.** A nonempty face of `K` is the intersection of `K` with the affine hull of the
face: `F = K ∩ aff F`. (Paper: setup of Section 2; Rockafellar, *Convex Analysis*, Theorem 18.1.) -/
theorem faceSpanCut {K F : Set V} (hF : IsExtreme ℝ K F) (hFc : Convex ℝ F) (hne : F.Nonempty) :
    F = K ∩ affineSpan ℝ F := by
  refine Subset.antisymm (fun x hx => ⟨hF.1 hx, subset_affineSpan ℝ F hx⟩) ?_
  rintro x ⟨hxK, hxA⟩
  obtain ⟨y, hy⟩ := (intrinsicInterior_nonempty hFc).2 hne
  obtain ⟨ε, hε, hz⟩ := extend_past_intrinsicInterior hy hxA
  exact hF.2 hxK (hF.1 hz) (intrinsicInterior_subset hy) (mem_openSegment_extend hε)

/-- Every face of a closed set in finite dimension is closed. (Paper: setup of Section 2.) -/
theorem isClosed_face {K F : Set V} (hK : IsClosed K) (hF : IsExtreme ℝ K F) (hFc : Convex ℝ F) :
    IsClosed F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact isClosed_empty
  · rw [faceSpanCut hF hFc hne]
    exact hK.inter (AffineSubspace.isClosed_of_finiteDimensional _)

/-- A nonempty proper face has strictly smaller affine dimension than `K`. -/
theorem finrank_vectorSpan_lt_of_face {K F : Set V} (hF : IsExtreme ℝ K F) (hFc : Convex ℝ F)
    (hne : F.Nonempty) (hFK : F ≠ K) :
    finrank ℝ (vectorSpan ℝ F) < finrank ℝ (vectorSpan ℝ K) := by
  have hle : vectorSpan ℝ F ≤ vectorSpan ℝ K := vectorSpan_mono ℝ hF.1
  refine lt_of_le_of_ne (Submodule.finrank_mono hle) fun heq => hFK ?_
  have hV := Submodule.eq_of_le_of_finrank_eq hle heq
  obtain ⟨p, hp⟩ := hne
  have hA : affineSpan ℝ F = affineSpan ℝ K :=
    AffineSubspace.ext_of_direction_eq (by simp [direction_affineSpan, hV])
      ⟨p, subset_affineSpan ℝ F hp, subset_affineSpan ℝ K (hF.1 hp)⟩
  rw [faceSpanCut hF hFc ⟨p, hp⟩, hA]
  exact inter_eq_left.2 (subset_affineSpan ℝ K)

open Classical in
/-- Height of a set used to bound chains of faces: `0` for the empty set and affine dimension plus
one otherwise. -/
noncomputable def faceHeight (F : Set V) : ℕ :=
  if F.Nonempty then finrank ℝ (vectorSpan ℝ F) + 1 else 0

theorem faceHeight_le {K F : Set V} (hF : IsExtreme ℝ K F) :
    faceHeight F ≤ finrank ℝ (vectorSpan ℝ K) + 1 := by
  unfold faceHeight
  split_ifs
  · exact Nat.succ_le_succ (Submodule.finrank_mono (vectorSpan_mono ℝ hF.1))
  · exact Nat.zero_le _

theorem faceHeight_lt {K G H : Set V} (hG : IsExtreme ℝ K G) (hGc : Convex ℝ G)
    (hH : IsExtreme ℝ K H) (hGH : G ⊂ H) : faceHeight G < faceHeight H := by
  have hHne : H.Nonempty := by
    obtain ⟨x, hx, -⟩ := exists_of_ssubset hGH
    exact ⟨x, hx⟩
  unfold faceHeight
  simp only [hHne, ↓reduceIte]
  split_ifs with hGne
  · exact Nat.succ_lt_succ (finrank_vectorSpan_lt_of_face ((subfaceInterval hH hGH.1).1 hG) hGc
      hGne hGH.ne)
  · exact Nat.succ_pos _

/-- **`finiteFaceLength`.** A strict chain `F₀ ⊂ F₁ ⊂ ⋯ ⊂ Fₙ` of faces of `K` has
`n ≤ dim K + 1`, where `dim K` is the dimension of the affine hull. -/
theorem finiteFaceLength {K : Set V} {n : ℕ} (f : Fin (n + 1) → Set V) (hf : StrictMono f)
    (hface : ∀ i, Convex ℝ (f i) ∧ IsExtreme ℝ K (f i)) :
    n ≤ finrank ℝ (vectorSpan ℝ K) + 1 := by
  have hg : ∀ k (hk : k < n + 1), k ≤ faceHeight (f ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : f ⟨k, by omega⟩ ⊂ f ⟨k + 1, hk⟩ := hf (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
      have h3 := faceHeight_lt (hface _).2 (hface _).1 (hface _).2 h2
      omega
  exact (hg n (Nat.lt_succ_self n)).trans (faceHeight_le (hface _).2)

/-- `finiteFaceLength` for a series in the order of faces. -/
theorem finiteFaceLength_ltSeries {K : Set V} (s : LTSeries (Face K)) :
    s.length ≤ finrank ℝ (vectorSpan ℝ K) + 1 :=
  finiteFaceLength (fun i => (s i).1) (fun _ _ h => s.strictMono h) fun i => (s i).2

/-- Every proper face of `K` lies in a maximal proper face of `K`. -/
theorem exists_maximal_face {K F : Set V} (hF : IsExtreme ℝ K F) (hFc : Convex ℝ F)
    (hFK : F ≠ K) :
    ∃ L : Set V, Convex ℝ L ∧ IsExtreme ℝ K L ∧ L ≠ K ∧ F ⊆ L ∧
      ∀ H : Set V, Convex ℝ H → IsExtreme ℝ K H → L ⊆ H → H = L ∨ H = K := by
  set B := finrank ℝ (vectorSpan ℝ K) + 1
  let S : Set (Set V) := {L | Convex ℝ L ∧ IsExtreme ℝ K L ∧ L ≠ K ∧ F ⊆ L}
  obtain ⟨L, ⟨hLc, hL, hLK, hFL⟩, hmin⟩ :=
    (measure fun L : Set V => B - faceHeight L).wf.has_min S ⟨F, hFc, hF, hFK, subset_rfl⟩
  refine ⟨L, hLc, hL, hLK, hFL, fun H hHc hH hLH => ?_⟩
  by_cases hHK : H = K
  · exact Or.inr hHK
  by_cases hHL : H = L
  · exact Or.inl hHL
  exfalso
  have hlt := faceHeight_lt hL hLc hH (ssubset_of_subset_of_ne hLH (Ne.symm hHL))
  have hle := faceHeight_le (K := K) hH
  exact hmin H ⟨hHc, hH, hHK, hFL.trans hLH⟩ (by
    show B - faceHeight H < B - faceHeight L
    omega)

/-- A maximal proper face of a compact convex set of dimension at least one is nonempty. -/
theorem maximal_face_nonempty {K L : Set V} (hKc : IsCompact K)
    (hdim : 1 ≤ finrank ℝ (vectorSpan ℝ K)) (hLK : L ≠ K)
    (hmax : ∀ H : Set V, Convex ℝ H → IsExtreme ℝ K H → L ⊆ H → H = L ∨ H = K) :
    L.Nonempty := by
  have hKne : K.Nonempty := by
    rcases K.eq_empty_or_nonempty with rfl | h
    · simp at hdim
    · exact h
  obtain ⟨x, hx⟩ := hKc.extremePoints_nonempty hKne
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have hxs : IsExtreme ℝ K {x} := isExtreme_singleton.2 hx
  rcases hmax {x} (convex_singleton x) hxs (empty_subset _) with h | h
  · exact singleton_ne_empty x h
  · subst h
    simp at hdim

/-- A nonempty proper face exists in every compact convex set of dimension at least one, and
every proper face lies in a nonempty maximal proper face. -/
theorem exists_nonempty_maximal_face {K F : Set V} (hKc : IsCompact K)
    (hdim : 1 ≤ finrank ℝ (vectorSpan ℝ K)) (hF : IsExtreme ℝ K F) (hFc : Convex ℝ F)
    (hFK : F ≠ K) :
    ∃ L : Set V, Convex ℝ L ∧ IsExtreme ℝ K L ∧ L ≠ K ∧ F ⊆ L ∧ L.Nonempty ∧
      ∀ H : Set V, Convex ℝ H → IsExtreme ℝ K H → L ⊆ H → H = L ∨ H = K := by
  obtain ⟨L, hLc, hL, hLK, hFL, hmax⟩ := exists_maximal_face hF hFc hFK
  exact ⟨L, hLc, hL, hLK, hFL, maximal_face_nonempty hKc hdim hLK hmax, hmax⟩

/-- A point of a convex set `K` outside its relative interior lies in a proper face of `K`, namely
the face exposed by a supporting functional at that point. -/
theorem exists_face_of_not_mem_intrinsicInterior {K : Set V} (hK : Convex ℝ K) {x : V}
    (hxK : x ∈ K) (hx : x ∉ intrinsicInterior ℝ K) :
    ∃ F : Set V, Convex ℝ F ∧ IsExtreme ℝ K F ∧ x ∈ F ∧ F ≠ K := by
  obtain ⟨f, hf, y, hyK, hy⟩ := exists_support_of_not_mem_intrinsicInterior hK hxK hx
  refine ⟨{z ∈ K | f z = f x}, convex_level hK f _, isExtreme_level f hf, ⟨hxK, rfl⟩, ?_⟩
  intro h
  have : y ∈ {z ∈ K | f z = f x} := by rw [h]; exact hyK
  exact hy.ne' this.2

/-- A point of `K` on the relative boundary lies in a proper face of `K`. -/
theorem exists_face_of_mem_intrinsicFrontier {K : Set V} (hK : Convex ℝ K) {x : V}
    (hxK : x ∈ K) (hx : x ∈ intrinsicFrontier ℝ K) :
    ∃ F : Set V, Convex ℝ F ∧ IsExtreme ℝ K F ∧ x ∈ F ∧ F ≠ K := by
  rw [← intrinsicClosure_sdiff_intrinsicInterior] at hx
  exact exists_face_of_not_mem_intrinsicInterior hK hxK hx.2

end ProjectiveFaces.Faces
