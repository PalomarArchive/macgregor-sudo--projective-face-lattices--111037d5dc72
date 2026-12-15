module

public import ProjectiveFaces.Modular.Geometry
public import ProjectiveFaces.Modular.Factors

/-!
# Modular face lattices (Theorem B, Corollary 5.4)

`modularIffFreeJoin_of`: the face lattice of a nonempty compact convex set `K ⊆ ℝ^N` is modular
if and only if `K` is the free join of finitely many (at least one) nonempty faces, each a point,
a compact convex body of dimension at least two whose relative boundary consists of extreme
points, or an affine copy of a model `Sₙ(D)` with `n ≥ 3`. The conclusion and the hypotheses on
`K` are those of `ProjectiveFacesTargets.modularIffFreeJoin`. Two results proved elsewhere enter
as explicit hypotheses:

* `hA`, the statement of Theorem A (`ProjectiveFacesTargets.projectiveFaces`), used for the
  irreducible factors of length at least three;
* `hModel`, each model `Sₙ(D)`, `n ≥ 3`, has an affine copy in some `ℝ^M` whose face lattice
  is the lattice of flats of a projective space of dimension `n - 1`; it is used, through
  modularity, for the converse. For `n = 3` it is `ModelFaces.modelFlats`, so
  `modularIffFreeJoin_of'` needs it only for `n ≥ 4`.

Proof (the paper's proof of Corollary 5.4). If the face lattice is modular, it splits into
irreducible factors along the classes of collinear extreme points, and `K` is the free join of
the corresponding faces (`FreeJoin.modular_freeJoin`; Barker, Labardini-Fragoso–Neumann-Coto–
Takane, Birkhoff). Each factor has an irreducible modular atomistic face lattice with at least
three points on each line. Its length is one (a point), two (all proper nonempty faces are
points, so the relative boundary consists of extreme points; three extreme points force
dimension two), or at least three, when the factor's faces form a projective space
(`projective_of_irreducible`) and Theorem A applies. Conversely the face lattice of a free join
is the product of the face lattices of the factors (`FreeJoin.freeJoin_modular_iff`), and the
face lattice of each listed factor is modular.

References: G. P. Barker, *Theory of cones*, Linear Algebra Appl. 39 (1981), Theorem 2.A.23;
D. Labardini-Fragoso, M. Neumann-Coto and M. Takane, *Cones and convex bodies with modular face lattices*
(2012), Lemma 1; G. Birkhoff, *Lattice Theory*, revised edition (1948).
-/

@[expose] public section

namespace ProjectiveFaces.Modular

set_option linter.unusedSectionVars false

open Set Module Order ProjectiveFacesTargets ProjectiveFaces.Incidence ProjectiveFaces.Split
  ProjectiveFaces.Homogeneous

/-- Affine isomorphism of sets is symmetric. -/
theorem AffIsoOn.symm' {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {A : Set E} {B : Set F} (h : AffIsoOn A B) : AffIsoOn B A := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  exact ⟨g, f, hg, hf, hfg, hgf⟩

/-- Affine isomorphism of sets is transitive. -/
theorem AffIsoOn.trans' {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup G] [Module ℝ G] {A : Set E} {B : Set F} {C : Set G}
    (h₁ : AffIsoOn A B) (h₂ : AffIsoOn B C) : AffIsoOn A C := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁⟩ := h₁
  obtain ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂⟩ := h₂
  refine ⟨f₂.comp f₁, g₁.comp g₂, hf₂.comp hf₁, hg₁.comp hg₂, fun x hx => ?_, fun y hy => ?_⟩
  · simp [hgf₂ _ (hf₁ hx), hgf₁ x hx]
  · simp [hfg₁ _ (hg₂ hy), hfg₂ y hy]

/-- **Classification of an irreducible factor.** Let `S ⊆ ℝ^N` be nonempty, compact and convex,
with modular atomistic face lattice in which any two extreme points are related. Suppose that `S`
is a point when all its extreme points coincide, and that two distinct extreme points always
have a third extreme point. Assuming Theorem A (`hA`), `S` is a point, a compact convex body of
dimension at least two whose relative boundary consists of extreme points, or affinely
isomorphic to `Sₙ(D)` with `n ≥ 3` and `D` allowed. -/
theorem factorKind_of_irreducible
    (hA : ∀ {N : ℕ} (K : Set (U N)), K.Nonempty → IsCompact K → Convex ℝ K →
      ∀ {P : Type} (ℒ : Set (Set P)), IsProjectiveSpace ℒ → ∀ (r : ℕ), 2 ≤ r →
      HasProjDim ℒ r → ∀ (h : Flat ℒ ≃o Face K),
      ∃ d : ℕ, Allowed (r + 1) d ∧ AffIsoOn K (St (r + 1) d) ∧
        2 * adim K = 2 * r + d * r * (r + 1) ∧
        ∀ L : Flat ℒ, L.1 ∈ ℒ →
          Nonempty (intrinsicFrontier ℝ (h L).1 ≃ₜ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    {N : ℕ} {S : Set (U N)} [hS : Fact (Convex ℝ S)] (hne : S.Nonempty) (hSc : IsCompact S)
    [IsModularLattice (Faces.Face S)] (hat : IsAtomistic (Faces.Face S))
    (hirr : ∀ a b : Faces.Face S, IsAtom a → IsAtom b → atomRel a b)
    (hpt : (∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, x = y) → ∃ x, S = {x})
    (hthird : ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, x ≠ y →
      ∃ z ∈ S.extremePoints ℝ, z ≠ x ∧ z ≠ y) :
    FactorKind S := by
  by_cases hall : ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, x = y
  · exact Or.inl (hpt hall)
  push Not at hall
  obtain ⟨x, hx, y, hy, hxy⟩ := hall
  obtain ⟨z, hz, hzx, hzy⟩ := hthird x hx y hy hxy
  right
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (height_top_ne_top (S := S))
  by_cases hk2 : k ≤ 2
  · left
    refine ⟨hSc, two_le_finrank hx hy hz hxy (Ne.symm hzx) (Ne.symm hzy), ?_⟩
    exact frontier_subset_extremePoints hSc (by rw [← hk]; exact_mod_cast hk2)
  · right
    have := hat
    have hr : height (⊤ : Faces.Face S) = ((k - 1 : ℕ) : ℕ∞) + 1 := by
      rw [← hk]; norm_cast; omega
    obtain ⟨hP, hdim, ⟨ι⟩⟩ := projective_of_irreducible hr hirr
    obtain ⟨d, hd, hAff, -⟩ :=
      hA S hne hSc hS.out (atomLines (Faces.Face S)) hP (k - 1) (by omega) hdim ι
    exact ⟨k - 1 + 1, d, by omega, hd, hAff⟩

/-- **Theorem B, forward direction** (Corollary 5.4: modular implies free join), assuming
Theorem A (`hA`). The factors are faces of `K`. -/
theorem freeJoin_of_faceModular
    (hA : ∀ {N : ℕ} (K : Set (U N)), K.Nonempty → IsCompact K → Convex ℝ K →
      ∀ {P : Type} (ℒ : Set (Set P)), IsProjectiveSpace ℒ → ∀ (r : ℕ), 2 ≤ r →
      HasProjDim ℒ r → ∀ (h : Flat ℒ ≃o Face K),
      ∃ d : ℕ, Allowed (r + 1) d ∧ AffIsoOn K (St (r + 1) d) ∧
        2 * adim K = 2 * r + d * r * (r + 1) ∧
        ∀ L : Flat ℒ, L.1 ∈ ℒ →
          Nonempty (intrinsicFrontier ℝ (h L).1 ≃ₜ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K) (hcv : Convex ℝ K)
    (hmod : FaceModular K) :
    ∃ (m : ℕ) (F : Fin m → Set (U N)), 0 < m ∧
      (∀ i, IsFace K (F i) ∧ (F i).Nonempty ∧ FactorKind (F i)) ∧ FreeJoin K F := by
  have hKf : Fact (Convex ℝ K) := ⟨hcv⟩
  have : IsModularLattice (Faces.Face K) := faceModular_iff.1 hmod
  obtain ⟨hfin, hnon, hne', hhull, hind, hsup, hfac, hpt, hthird⟩ :=
    FreeJoin.modular_freeJoin hK hne
  let e : Fin (Nat.card (atomClasses (Faces.Face K))) ≃ atomClasses (Faces.Face K) :=
    (Finite.equivFin _).symm
  refine ⟨Nat.card (atomClasses (Faces.Face K)), fun j => FreeJoin.factor (e j), Nat.card_pos,
    fun j => ⟨⟨FreeJoin.factor_convex _, FreeJoin.factor_isExtreme _⟩, hne' _, ?_⟩, ?_, ?_, ?_⟩
  · have : Fact (Convex ℝ (FreeJoin.factor (e j))) := ⟨FreeJoin.factor_convex _⟩
    obtain ⟨hm, ha, hr⟩ := hfac (e j)
    exact factorKind_of_irreducible hA (hne' _) (FreeJoin.factor_isCompact hK _) ha hr (hpt _)
      fun x hx y hy hxy => by
        obtain ⟨z, hz, h1, h2, -⟩ := hthird (e j) x hx y hy hxy
        exact ⟨z, hz, h1, h2⟩
  · have hU : (⋃ j, FreeJoin.factor (K := K) (e j)) = ⋃ i, FreeJoin.factor i :=
      e.surjective.iUnion_comp _
    rw [hU]; exact hhull
  · exact hind.comp e.injective
  · show ⨆ j, Submodule.span ℝ (liftPt '' FreeJoin.factor (K := K) (e j)) =
      Submodule.span ℝ (liftPt '' K)
    rw [e.iSup_comp (g := fun i => Submodule.span ℝ (liftPt '' FreeJoin.factor (K := K) i))]
    exact hsup

/-- **Theorem B, converse direction**: a free join of points, compact convex bodies of dimension
at least two whose relative boundary consists of extreme points, and affine copies of models
`Sₙ(D)`, `n ≥ 3`, has modular face lattice, assuming (`hModel`) that each such model has an
affine copy in some `ℝ^M` whose face lattice is the lattice of flats of a projective space (of
projective dimension `n - 1`; only the projective structure is used). -/
theorem faceModular_of_freeJoin
    (hModel : ∀ n d : ℕ, 3 ≤ n → Allowed n d →
      ∃ (M : ℕ) (L : Set (U M)), L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧ AffIsoOn L (St n d) ∧
        ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ (n - 1) ∧
          Nonempty (Flat ℒ ≃o Face L))
    {N : ℕ} (K : Set (U N)) (hcv : Convex ℝ K) {m : ℕ} (F : Fin m → Set (U N))
    (hF : ∀ i, IsFace K (F i) ∧ (F i).Nonempty ∧ FactorKind (F i)) (hJ : FreeJoin K F) :
    FaceModular K := by
  obtain ⟨hhull, hind, -⟩ := hJ
  have : Fact (Convex ℝ K) := ⟨hcv⟩
  have : ∀ i, Fact (Convex ℝ (F i)) := fun i => ⟨(hF i).1.1⟩
  have hind' : iSupIndep fun i => Submodule.span ℝ (liftPt '' F i) := hind
  refine faceModular_iff.2 ((FreeJoin.freeJoin_modular_iff (fun i => (hF i).1.1) hhull
    hind').2 fun i => ?_)
  rcases (hF i).2.2 with ⟨x, hx⟩ | ⟨-, -, hfr⟩ | ⟨n, d, hn, hd, hiso⟩
  · exact modular_singleton hx
  · exact modular_strict hfr
  · obtain ⟨M, L, -, -, -, hL, P, ℒ, hP, -, ⟨ι⟩⟩ := hModel n d hn hd
    exact modular_of_projective (M := L) ⟨P, ℒ, hP, ⟨ι⟩⟩ (AffIsoOn.trans' hiso (AffIsoOn.symm' hL))

/-- **Theorem B** (`ProjectiveFacesTargets.modularIffFreeJoin`), assuming Theorem A (`hA`) and
that each model `Sₙ(D)`, `n ≥ 3`, has an affine copy in some `ℝ^M` whose face lattice is the
lattice of flats of a projective space of dimension `n - 1` (`hModel`). For a nonempty compact
convex `K ⊆ ℝ^N`, the face lattice is modular if and only if `K` is the free join of a nonempty
finite family of nonempty faces, each a point, a compact convex body of dimension at least two whose relative boundary consists of extreme
points, or an affine copy of `Sₙ(D)` with `n ≥ 3`. -/
theorem modularIffFreeJoin_of
    (hA : ∀ {N : ℕ} (K : Set (U N)), K.Nonempty → IsCompact K → Convex ℝ K →
      ∀ {P : Type} (ℒ : Set (Set P)), IsProjectiveSpace ℒ → ∀ (r : ℕ), 2 ≤ r →
      HasProjDim ℒ r → ∀ (h : Flat ℒ ≃o Face K),
      ∃ d : ℕ, Allowed (r + 1) d ∧ AffIsoOn K (St (r + 1) d) ∧
        2 * adim K = 2 * r + d * r * (r + 1) ∧
        ∀ L : Flat ℒ, L.1 ∈ ℒ →
          Nonempty (intrinsicFrontier ℝ (h L).1 ≃ₜ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (hModel : ∀ n d : ℕ, 3 ≤ n → Allowed n d →
      ∃ (M : ℕ) (L : Set (U M)), L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧ AffIsoOn L (St n d) ∧
        ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ (n - 1) ∧
          Nonempty (Flat ℒ ≃o Face L))
    {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) :
    FaceModular K ↔ ∃ (m : ℕ) (F : Fin m → Set (U N)), 0 < m ∧
      (∀ i, IsFace K (F i) ∧ (F i).Nonempty ∧ FactorKind (F i)) ∧ FreeJoin K F := by
  constructor
  · exact freeJoin_of_faceModular hA K hne hK hcv
  · rintro ⟨m, F, -, hF, hJ⟩
    exact faceModular_of_freeJoin hModel K hcv F hF hJ

end ProjectiveFaces.Modular
