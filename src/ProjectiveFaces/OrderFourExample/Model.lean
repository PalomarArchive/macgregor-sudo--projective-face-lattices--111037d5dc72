module

public import ProjectiveFaces.Reverse.Basic
public import ProjectiveFaces.Spectral.Main

/-!
# Affine copies of a model: extreme points and dimension

Let `K ⊆ ℝ^N` be affinely isomorphic to a model `Sₙ(D)` (`AffIsoOn K (St n d)`), through affine
maps `f : ℝ^N → Mat n` and `g : Mat n → ℝ^N` mutually inverse on `K` and `Sₙ(D)`. Then `K` is the
image of `Sₙ(D)` under `g`, its extreme points are the images of the trace-one idempotents and form
a compact connected embedded smooth submanifold of dimension `(n - 1) d` (Lemma 2.7(iii) of the
paper), and the dimension of `K` is that of `Sₙ(D)`: the trace-zero Hermitian matrices, of
dimension `n + d n (n - 1)/2 - 1`. For `n = 4` this is `9` over `ℝ` and `15` over `ℂ`.

The chart argument for the extreme points is the one of the order-three converse, with `3`
replaced by `n`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.Spectral
    ProjectiveFaces.AnalyticContinuation
  ProjectiveFaces.Atlas ProjectiveFaces.Reverse Set Module

open scoped Matrix.Norms.Elementwise Pointwise

set_option linter.unusedSectionVars false

/-- An affine isomorphism of `K ⊆ ℝ^N` with `Sₙ(D)`, as in `AffIsoOn`. -/
structure ModelIso (n d N : ℕ) (K : Set (U N)) where
  f : U N →ᵃ[ℝ] Mat n
  g : Mat n →ᵃ[ℝ] U N
  hf : MapsTo f K (St n d)
  hg : MapsTo g (St n d) K
  hgf : ∀ x ∈ K, g (f x) = x
  hfg : ∀ y ∈ St n d, f (g y) = y

variable {n d N : ℕ} {K : Set (U N)}

theorem nonempty_modelIso (hK : AffIsoOn K (St n d)) : Nonempty (ModelIso n d N K) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := hK
  exact ⟨⟨f, g, hf, hg, hgf, hfg⟩⟩

/-- The trace-one idempotents are not empty. -/
theorem idem_nonempty (h : Allowed n d) : (Idem n d).Nonempty := by
  obtain ⟨-, -, -, hcov, hk⟩ := pivotAtlas h
  have hn : 0 < n := by rcases h with ⟨h1, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨-, hrange, -⟩ := hk ⟨0, hn⟩
  have : pivotParam (d := d) (⟨0, hn⟩ : Fin n) 0 ∈ chart n d ⟨0, hn⟩ := hrange ▸ mem_range_self _
  exact ⟨_, this.1⟩

theorem idem_subset_st (h : Allowed n d) : Idem n d ⊆ St n d := by
  rw [(coneByIdempotents h).2.2.2.2.1.2.2]; exact subset_convexHull ℝ _

/-- **The direction of the model**: the trace-zero Hermitian matrices. -/
theorem vectorSpan_St (h : Allowed n d) :
    vectorSpan ℝ (St n d) = hermSub n d ⊓ LinearMap.ker (htrL n) := by
  apply le_antisymm
  · rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨mem_hermSub.2 ?_, ?_⟩
    · exact (hermSub n d).sub_mem (mem_hermSub.2 hx.1.1) (mem_hermSub.2 hy.1.1)
    · show htrL n (x -ᵥ y) = 0
      rw [vsub_eq_sub, map_sub, htrL_apply, htrL_apply, hx.2, hy.2, sub_self]
  · obtain ⟨P₀, hP₀⟩ := idem_nonempty h
    have hP₀S := idem_subset_st h hP₀
    have key : ∀ Y ∈ hermSub n d, Y - htr Y • P₀ ∈ vectorSpan ℝ (St n d) := by
      intro Y hY
      rw [← openSpan h isOpen_univ (by simpa using idem_nonempty h)] at hY
      induction hY using Submodule.span_induction with
      | mem P hP =>
        rw [hP.1.2.2, one_smul]
        exact vsub_mem_vectorSpan ℝ (idem_subset_st h hP.1) hP₀S
      | zero =>
        rw [show htr (0 : Mat n) = 0 from map_zero (htrL n), zero_smul, sub_zero]
        exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        rw [show htr (x + y) = htr x + htr y from map_add (htrL n) x y, add_smul]
        convert Submodule.add_mem _ hx hy using 1; abel
      | smul r x _ hx =>
        have hs : htr (r • x) = r * htr x := by
          have := map_smul (htrL n) r x
          simp only [htrL_apply, smul_eq_mul] at this; exact this
        rw [hs, mul_smul, ← smul_sub]
        exact Submodule.smul_mem _ r hx
    rintro X ⟨hXH, hXk⟩
    have hX0 : htr X = 0 := hXk
    simpa [hX0] using key X hXH

/-- The dimension of the model: one less than that of the Hermitian matrices. -/
theorem finrank_vectorSpan_St (h : Allowed n d) :
    finrank ℝ (vectorSpan ℝ (St n d)) + 1 = finrank ℝ (hermSub n d) := by
  rw [vectorSpan_St h]
  set T : hermSub n d →ₗ[ℝ] ℝ := htrL n ∘ₗ (hermSub n d).subtype
  obtain ⟨P₀, hP₀⟩ := idem_nonempty h
  have hsurj : LinearMap.range T = ⊤ := by
    refine eq_top_iff.2 fun r _ => ⟨r • ⟨P₀, hP₀.1⟩, ?_⟩
    simp [T, hP₀.2.2]
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  rw [hsurj, finrank_top, finrank_self] at h1
  have h2 : (LinearMap.ker T).map (hermSub n d).subtype = hermSub n d ⊓ LinearMap.ker (htrL n) := by
    ext X; constructor
    · rintro ⟨Y, hY, rfl⟩; exact ⟨Y.2, hY⟩
    · rintro ⟨hX, hk⟩; exact ⟨⟨X, hX⟩, hk, rfl⟩
  have h3 := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (hermSub n d).injective_subtype (LinearMap.ker T))
  rw [← h2, ← h3]; omega

namespace ModelIso

variable (I : ModelIso n d N K)
include I

theorem K_eq : K = I.g '' St n d := by
  ext x; constructor
  · intro hx; exact ⟨I.f x, I.hf hx, I.hgf x hx⟩
  · rintro ⟨y, hy, rfl⟩; exact I.hg hy

/-- **The dimension of an affine copy of a model is that of the model.** -/
theorem adim_eq : adim K = finrank ℝ (vectorSpan ℝ (St n d)) := by
  unfold adim
  set V := vectorSpan ℝ (St n d)
  have hmap : vectorSpan ℝ K = V.map I.g.linear :=
    (congrArg (vectorSpan ℝ) I.K_eq).trans (AffineMap.map_vectorSpan _).symm
  have hfg0 : ∀ v ∈ Submodule.span ℝ (St n d -ᵥ St n d), I.f.linear (I.g.linear v) = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hw
      rw [AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub, I.hfg x hx, I.hfg y hy]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  have hfg : ∀ v ∈ V, I.f.linear (I.g.linear v) = v := fun v hv =>
    hfg0 v (by rw [← vectorSpan_def]; exact hv)
  have hback : (V.map I.g.linear).map I.f.linear = V := by
    rw [← Submodule.map_comp]
    ext v; constructor
    · rintro ⟨w, hw, rfl⟩; simp only [LinearMap.coe_comp, Function.comp_apply]; rw [hfg w hw]
      exact hw
    · intro hv; exact ⟨v, hv, by simp [hfg v hv]⟩
  rw [hmap]
  apply le_antisymm (Submodule.finrank_map_le _ _)
  calc finrank ℝ V = finrank ℝ ((V.map I.g.linear).map I.f.linear) := by rw [hback]
    _ ≤ _ := Submodule.finrank_map_le _ _

/-- **Order four**: the dimension is `9` over `ℝ` and `15` over `ℂ`. -/
theorem adim_four (hn : n = 4) (hd : d = 1 ∨ d = 2) : adim K = 6 * d + 3 := by
  subst hn
  have h : Allowed 4 d := Or.inl ⟨by norm_num, by omega⟩
  have h1 := finrank_vectorSpan_St h
  have h2 := hermDim (n := 4) (d := d) (by omega)
  rw [I.adim_eq]
  norm_num at h2
  omega

/-- The extreme points of `K` are the images of the trace-one idempotents. -/
theorem ext_eq (h : Allowed n d) : extremePoints ℝ K = I.g '' Idem n d := by
  have hE : extremePoints ℝ (St n d) = Idem n d := (coneByIdempotents h).2.2.2.2.2
  ext x
  constructor
  · intro hx
    have := extreme_transfer I.f I.g I.hf I.hg I.hgf I.hfg hx
    rw [hE] at this
    exact ⟨I.f x, this, I.hgf x hx.1⟩
  · rintro ⟨P, hP, rfl⟩
    rw [← hE] at hP
    exact extreme_transfer I.g I.f I.hg I.hf I.hfg I.hgf hP

theorem continuous_g : Continuous I.g := AffineMap.continuous_of_finiteDimensional _

theorem continuous_f : Continuous I.f := AffineMap.continuous_of_finiteDimensional _

/-- **The extreme points form an embedded `C^j` submanifold of dimension `(n - 1) d`.** -/
theorem embedded_ext (h : Allowed n d) (j : WithTop ℕ∞) (hj : 1 ≤ j) :
    Embedded j (extremePoints ℝ K) ((n - 1) * d) := by
  obtain ⟨-, -, -, hcov, hk⟩ := Atlas.pivotAtlas h
  rw [I.ext_eq h]
  rintro p ⟨P, hP, rfl⟩
  rw [hcov] at hP
  obtain ⟨k, hPk⟩ := mem_iUnion.1 hP
  obtain ⟨hfin, hrange, -, hpp, hinv, hleft⟩ := hk k
  rw [← hrange] at hPk
  obtain ⟨s, rfl⟩ := hPk
  have hmem : ∀ t : Param n d k, pivotParam k t ∈ Idem n d := fun t => by
    have : pivotParam k t ∈ chart n d k := hrange ▸ mem_range_self t
    exact this.1
  have hpos : ∀ t : Param n d k, 0 < (I.f (I.g (pivotParam k t)) k k).1.re := fun t => by
    rw [I.hfg _ (idem_subset_st h (hmem t))]
    have : pivotParam k t ∈ chart n d k := hrange ▸ mem_range_self t
    exact this.2
  exact graphOfParam (X := U N) (E := Param n d k) hj hfin (M := I.g '' Idem n d)
    (O := I.f ⁻¹' {x | 0 < (x k k).1.re}) (V := univ) (φ := fun t => I.g (pivotParam k t))
    (ψ := fun x => pivotInv (d := d) k (I.f x)) isOpen_univ
    ((isOpen_pivotOpen k).preimage I.continuous_f)
    ((contDiff_affine I.g j).comp (hpp j)).contDiffOn
    ((hinv j).comp (contDiff_affine I.f j).contDiffOn (fun x hx => hx))
    (fun t _ => hpos t)
    (fun t _ => by
      show pivotInv k (I.f (I.g (pivotParam k t))) = t
      rw [I.hfg _ (idem_subset_st h (hmem t)), hleft])
    (by
      ext x
      constructor
      · rintro ⟨⟨Q, hQ, rfl⟩, hQO⟩
        have hQO' : 0 < (Q k k).1.re := by
          have : 0 < (I.f (I.g Q) k k).1.re := hQO
          rwa [I.hfg _ (idem_subset_st h hQ)] at this
        have : Q ∈ range (pivotParam (d := d) k) := hrange ▸ ⟨hQ, hQO'⟩
        obtain ⟨t, rfl⟩ := this
        exact ⟨t, mem_univ _, rfl⟩
      · rintro ⟨t, -, rfl⟩
        exact ⟨⟨pivotParam k t, hmem t, rfl⟩, hpos t⟩) (mem_univ s)

/-- The extreme points of `K` are compact and connected. -/
theorem ext_compact_connected (h : Allowed n d) :
    IsCompact (extremePoints ℝ K) ∧ IsConnected (extremePoints ℝ K) := by
  obtain ⟨hc, hconn, -⟩ := Atlas.pivotAtlas h
  rw [I.ext_eq h]
  exact ⟨hc.image I.continuous_g, hconn.image _ I.continuous_g.continuousOn⟩

end ModelIso

end ProjectiveFaces.OrderFourExample
