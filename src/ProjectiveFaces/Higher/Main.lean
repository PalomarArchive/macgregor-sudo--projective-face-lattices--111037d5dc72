module

public import ProjectiveFaces.Higher.Cone
public import ProjectiveFaces.Glue.Extend
public import ProjectiveFaces.Plane

/-!
# Theorem 5.2: projective spaces of faces are state bodies

Let the faces of a compact convex set `K` form the flats of a projective space of dimension
`r ≥ 2`. Choose a frame of `n = r + 1` independent points with vertex coordinates; the induction of
`ProjectiveFaces.Glue.glued_all` glues the block arrays over the whole frame, the cone equivalence
`coneEquiv_of_glued` and the trace adjustment of Proposition 4.8 give an affine isomorphism of `K`
with `St_n(D)`, and the frame decomposition gives `dim K = r + d r (r + 1) / 2`. Each line face lies
in a plane face, so its relative boundary is a sphere `S^d` by Theorem 2.4 (`higherState`).

For `r ≥ 3` this is the paper's Theorem 5.2 (then `D ≠ 𝕆`); for `r = 2` the same argument reproves
Theorem 4.7.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Higher

open Set Module Metric
open ProjectiveFacesTargets
open ProjectiveFaces.Homogeneous ProjectiveFaces.Incidence ProjectiveFaces.Frame
  ProjectiveFaces.Compression ProjectiveFaces.Minors ProjectiveFaces.Herm ProjectiveFaces.Glue
open ProjectiveFaces.Projection (spanLift)

set_option linter.unusedSectionVars false

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}
  {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {e : Fin n → U N} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}

/-- The side spaces of the frame have the dimension of the coefficient algebra of a gluing. -/
theorem side_dim_of_glued (C : Ctx hf r p e a) {d : ℕ} (h : Allowed n d)
    {y : Gauge hf p a (le_refl n)} (hG : Glued C (le_refl n) d y) {dF : ℕ}
    (hX : ∀ i j : Fin n, i ≠ j → finrank ℝ (sideSp hf p a i j) = dF) : dF = d := by
  have hn3 : 3 ≤ n := by have := C.hn; have := C.hr; omega
  have i0 : (0 : ℕ) < n := by omega
  have i1 : (1 : ℕ) < n := by omega
  have h01 : (⟨0, i0⟩ : Fin n) < ⟨1, i1⟩ := by simp [Fin.lt_def]
  have hr1 := LinearMap.finrank_range_of_inj (hG.1 _ _ h01).1
  have hrange : LinearMap.range (y ⟨0, i0⟩ ⟨1, i1⟩) = ProjectiveFaces.Scalar.coefSub d := by
    ext z; rw [LinearMap.mem_range]; exact (Set.ext_iff.1 (hG.1 _ _ h01).2 z)
  rw [hrange, (ProjectiveFaces.Scalar.subalgebra (dims_of_allowed h)).1] at hr1
  rw [hr1]
  exact (hX _ _ (by simp [Fin.ext_iff])).symm

/-- The affine isomorphism with the state body from a gluing of the whole frame. -/
theorem affIsoOn_of_glued (C : Ctx hf r p e a) {d : ℕ} (h : Allowed n d)
    {y : Gauge hf p a (le_refl n)} (hG : Glued C (le_refl n) d y) : AffIsoOn K (St n d) := by
  obtain ⟨Φ, hΦ⟩ := coneEquiv_of_glued C h hG
  let η : spanLift K →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (U N) ∘ₗ (spanLift K).subtype
  obtain ⟨Ψ, hΨ, hΨtr, -⟩ := ProjectiveFaces.Normalize.normalizeSection h Φ η
    {v | (v : ℝ × U N) ∈ liftCone K} hΦ (by
      intro v hv hv0
      rcases (mem_liftCone C.hcv).1 hv with h0 | ⟨t, ht, x, -, hxe⟩
      · exact absurd (Subtype.ext h0) hv0
      · show 0 < (v : ℝ × U N).1
        rw [hxe]; simpa [liftPt] using ht)
  refine affIsoOn_of_coneN C.hcv (Φ.trans Ψ) (fun v => ?_) (fun v => hΨtr v)
  rw [hΦ v]
  exact (hΨ (Φ v)).symm

/-- **Theorem 5.2 (and Theorem 4.7 for `r = 2`).** If the faces of a nonempty compact convex `K`
form the flats of a projective space of dimension `r ≥ 2`, then `K` is affinely isomorphic to
`St_{r+1}(D)` for an allowed `D` (`d = dim D`), `2 dim K = 2r + d r (r + 1)`, and the relative
boundary of the face of every line is homeomorphic to the sphere `S^d`. -/
theorem higherState (K : Set (U N)) (hK : IsCompact K) (hcv : Convex ℝ K)
    (ℒ : Set (Set P)) (hP : IsProjectiveSpace ℒ) (r : ℕ) (hr : 2 ≤ r) (hdim : HasProjDim ℒ r)
    (h : Flat ℒ ≃o Face K) :
    ∃ d : ℕ, Allowed (r + 1) d ∧ AffIsoOn K (St (r + 1) d) ∧
      2 * adim K = 2 * r + d * r * (r + 1) ∧
      ∀ L : Flat ℒ, L.1 ∈ ℒ →
        Nonempty (intrinsicFrontier ℝ (h L).1 ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨p, e, hF⟩ := exists_isFrame hP hK hdim h
  obtain ⟨a, ha⟩ := exists_vertexCoords hP hcv hdim hr rfl hF
  have C : Ctx h r p e a := ⟨hP, hK, hcv, hdim, hr, rfl, hF, ha⟩
  obtain ⟨d, y, hA, hG⟩ := glued_all C
  obtain ⟨-, -, -, -, dF, -, hline, hX, -, hvs⟩ := frameDecomp hP hK hcv hdim hr rfl hF ha
  have hdF := side_dim_of_glued C hA hG hX
  subst hdF
  refine ⟨dF, hA, affIsoOn_of_glued C hA hG, ?_, fun L hL => ?_⟩
  · have hc : 2 * (r + 1).choose 2 = (r + 1) * r := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 1)).two_dvd
    have : dF * r * (r + 1) = 2 * (dF * (r + 1).choose 2) := by
      calc dF * r * (r + 1) = dF * ((r + 1) * r) := by ring
        _ = dF * (2 * (r + 1).choose 2) := by rw [hc]
        _ = 2 * (dF * (r + 1).choose 2) := by ring
    simp only [adim]
    omega
  · have hL2 : rank L = 2 := by
      have : L = lineFlat hP hL := Subtype.ext rfl
      rw [this]; exact rank_lineFlat hP hL
    obtain ⟨Q, hLQ, hQ⟩ := exists_plane_above hP hdim hr hL2
    have hPQ := planeRestriction hP hK h hQ
    obtain ⟨-, -, -, -, -, d', -, -, hLf⟩ := ProjectiveFaces.PlaneTopology.planeTopology
      (face_compact h hK Q) (face_convex h Q) hPQ
    have hl := isLineFace_of_le h hQ hLQ hL2
    obtain ⟨-, hd', hsph⟩ := hLf _ hl
    have : d' = dF := by have h1 := hline L hL2; rw [hd'] at h1; omega
    subst this
    exact hsph

end ProjectiveFaces.Higher
