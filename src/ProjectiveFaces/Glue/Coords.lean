module

public import ProjectiveFaces.Compression.Main
public import ProjectiveFaces.Glue.Algebra

/-!
# Frame coordinates and the block matrices of the first `m` frame indices

Setting of the proof of Theorem 5.2: the faces of a compact convex set `K` form the flats of a
projective space of dimension `r ≥ 2`, `e₀, …, e_r` is a frame of extreme points with vertex
coordinates `a_i`, and `E_K = ⊕_i ℝ (1, e_i) ⊕ ⊕_{i<j} X_{ij}` is the frame decomposition
(`ProjectiveFaces.Frame.frameDecomp`). `Ctx` collects these hypotheses.

* `Ctx.crd` reads the coordinates of a vector of `E_K`; `crd_fst` identifies the vertex entries
  with the vertex coordinates `a_i`, `crd_vertex` and `crd_side` compute the coordinates of the
  frame vertices and of side vectors.
* For `m ≤ n` and a family `y` of linear maps `X_{st} → D` (`s < t < m`), `bmat y v` is the
  Hermitian array of order `m` with diagonal the vertex entries of `v` and upper entries
  `y_{st}(v_{st})`. The proof of Theorem 5.2 shows by induction on `m` that a suitable `y` makes
  `bmat y` carry the cone over the face `F_{[m]}` of the first `m` frame points onto the positive
  cone (`Glued`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Glue

open Set Module
open ProjectiveFacesTargets (U Flat Face IsProjectiveSpace HasProjDim Coef Mat cmul cconj coef
  Herm PosCone Idem htr Allowed)
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence
open ProjectiveFaces.Projection (spanLift)
open ProjectiveFaces.Frame
open ProjectiveFaces.Compression
open ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Minors

set_option linter.unusedSectionVars false

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}

/-- The standing hypotheses of the proof of Theorem 5.2: `K` compact convex, its faces the flats
of a projective space of dimension `r ≥ 2` via `hf`, `p` a frame of `n = r + 1` independent points
with extreme points `e`, and vertex coordinates `a`. -/
structure Ctx (hf : Flat ℒ ≃o Face K) (r : ℕ) (p : Fin n → P) (e : Fin n → U N)
    (a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)) : Prop where
  hP : IsProjectiveSpace ℒ
  hKc : IsCompact K
  hcv : Convex ℝ K
  hd : HasProjDim ℒ r
  hr : 2 ≤ r
  hn : n = r + 1
  hF : IsFrame hf p e
  ha : IsVertexCoords hf p e a

variable {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {e : Fin n → U N}
  {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}

namespace Ctx

variable (C : Ctx hf r p e a)

/-- The frame decomposition as a linear equivalence. -/
def E : FrameDom hf p a ≃ₗ[ℝ] spanLift K :=
  frameEquiv C.hP C.hKc C.hcv C.hd C.hr C.hn C.hF C.ha

/-- The frame coordinates of a vector of `E_K`. -/
def crd : spanLift K →ₗ[ℝ] FrameDom hf p a := C.E.symm.toLinearMap

theorem E_apply (v : FrameDom hf p a) : (C.E v : ℝ × U N) = assemble hf p e a v := rfl

theorem crd_eq {z : spanLift K} {v : FrameDom hf p a} (h : assemble hf p e a v = z) :
    C.crd z = v := by
  have : C.E v = z := Subtype.ext h
  rw [← this]; exact C.E.symm_apply_apply v

theorem assemble_crd (z : spanLift K) : assemble hf p e a (C.crd z) = z := by
  rw [← C.E_apply]; simp [crd]

theorem crd_injective : Function.Injective C.crd := C.E.symm.injective

/-- The vertex entries of the frame coordinates are the vertex coordinates. -/
theorem crd_fst (z : spanLift K) (i : Fin n) : (C.crd z).1 i = a i z := by
  conv_rhs => rw [← C.assemble_crd z]
  rw [assemble_apply, map_add, map_sum, map_sum]
  simp only [map_smul, a_vertex C.hF C.ha, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_zero fun q _ => a_sideSp C.hF C.ha i _ _ ((C.crd z).2 q).2, add_zero]

/-- The frame coordinates of the vertex `(1, e_i)`. -/
theorem crd_vertex (i : Fin n) (h : liftPt (e i) ∈ spanLift K) :
    C.crd ⟨liftPt (e i), h⟩ = (Pi.single i 1, 0) := by
  refine C.crd_eq ?_
  rw [assemble_apply]
  simp [Pi.single_apply]

/-- The frame coordinates of a side vector `x ∈ X_{ij}`, `i < j`. -/
theorem crd_side {i j : Fin n} (hij : i < j) {x : ℝ × U N} (hx : x ∈ sideSp hf p a i j)
    (h : x ∈ spanLift K) :
    C.crd ⟨x, h⟩ = (0, Pi.single (⟨(i, j), hij⟩ : Pair n) ⟨x, hx⟩) := by
  refine C.crd_eq ?_
  rw [assemble_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single (⟨(i, j), hij⟩ : Pair n)]
  · simp
  · intro q _ hq; simp [hq]
  · simp

end Ctx

/-- Hermitian arrays built by `mkMat` from values in `coef d` lie in `Herm m d`. -/
theorem mkMat_mem_herm {m d : ℕ} (hd : 1 ≤ d) (c : Fin m → ℝ) (z : Fin m → Fin m → Coef)
    (hz : ∀ s t, s < t → z s t ∈ coef d) : mkMat c z ∈ Herm m d := by
  refine ⟨fun s t => ?_, fun s t => ?_⟩
  · rcases lt_trichotomy s t with h | rfl | h
    · rw [mkMat_lt _ _ h]; exact hz s t h
    · rw [mkMat_diag]; exact smul_cone_mem_coef hd _
    · rw [mkMat_gt _ _ h]; exact cconj_mem_coef (hz t s h)
  · rcases lt_trichotomy s t with h | rfl | h
    · rw [mkMat_lt _ _ h, mkMat_gt _ _ h]
    · rw [mkMat_diag, cconj_smul, cconj_one]
    · rw [mkMat_lt _ _ h, mkMat_gt _ _ h, cconj_cconj]

theorem mkMat_add {m : ℕ} (c c' : Fin m → ℝ) (z z' : Fin m → Fin m → Coef) :
    mkMat (c + c') (z + z') = mkMat c z + mkMat c' z' := by
  funext s t
  show _ = mkMat c z s t + mkMat c' z' s t
  rcases lt_trichotomy s t with h | rfl | h
  · simp only [mkMat_lt _ _ h, Pi.add_apply]
  · simp only [mkMat_diag, Pi.add_apply, add_smul]
  · simp only [mkMat_gt _ _ h, Pi.add_apply, cconj_add]

theorem mkMat_smul {m : ℕ} (k : ℝ) (c : Fin m → ℝ) (z : Fin m → Fin m → Coef) :
    mkMat (k • c) (k • z) = k • mkMat c z := by
  funext s t
  show _ = k • mkMat c z s t
  rcases lt_trichotomy s t with h | rfl | h
  · simp only [mkMat_lt _ _ h, Pi.smul_apply]
  · simp only [mkMat_diag, Pi.smul_apply, smul_eq_mul, mul_smul]
  · simp only [mkMat_gt _ _ h, Pi.smul_apply, cconj_smul]

/-- The first `m` frame indices. -/
def Gs (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < m

theorem mem_Gs {m : ℕ} {i : Fin n} : i ∈ Gs n m ↔ i.val < m := by simp [Gs]

/-- A gauge on the first `m` indices: linear maps `X_{st} → D` for the side spaces of the frame. -/
abbrev Gauge (hf : Flat ℒ ≃o Face K) (p : Fin n → P) (a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)) {m : ℕ}
    (hm : m ≤ n) :=
  ∀ s t : Fin m, sideSp hf p a (Fin.castLE hm s) (Fin.castLE hm t) →ₗ[ℝ] Coef

/-- The block array of order `m` of a coordinate vector: diagonal the vertex entries `v_s`,
upper entries `y_{st}(v_{st})`. -/
def bmat {m : ℕ} (hm : m ≤ n) (y : Gauge hf p a hm) (v : FrameDom hf p a) : Mat m :=
  mkMat (fun s => v.1 (Fin.castLE hm s))
    (fun s t => if h : s < t then y s t (v.2 ⟨(Fin.castLE hm s, Fin.castLE hm t), h⟩) else 0)

theorem bmat_diag {m : ℕ} (hm : m ≤ n) (y : Gauge hf p a hm) (v : FrameDom hf p a) (s : Fin m) :
    bmat hm y v s s = v.1 (Fin.castLE hm s) • cone := mkMat_diag _ _ s

theorem bmat_lt {m : ℕ} (hm : m ≤ n) (y : Gauge hf p a hm) (v : FrameDom hf p a) {s t : Fin m}
    (h : s < t) :
    bmat hm y v s t = y s t (v.2 ⟨(Fin.castLE hm s, Fin.castLE hm t), h⟩) := by
  rw [bmat, mkMat_lt _ _ h, dite_eq_left_of_eq_true (eq_true h)]

theorem bmat_gt {m : ℕ} (hm : m ≤ n) (y : Gauge hf p a hm) (v : FrameDom hf p a) {s t : Fin m}
    (h : t < s) :
    bmat hm y v s t = cconj (y t s (v.2 ⟨(Fin.castLE hm t, Fin.castLE hm s), h⟩)) := by
  rw [bmat, mkMat_gt _ _ h, dite_eq_left_of_eq_true (eq_true h)]

theorem bmat_add {m : ℕ} (hm : m ≤ n) (y : Gauge hf p a hm) (v w : FrameDom hf p a) :
    bmat hm y (v + w) = bmat hm y v + bmat hm y w := by
  rw [bmat, bmat, bmat, ← mkMat_add]
  congr 1
  funext s t
  simp only [Pi.add_apply]
  split_ifs <;> simp

theorem bmat_smul {m : ℕ} (hm : m ≤ n) (y : Gauge hf p a hm) (k : ℝ) (v : FrameDom hf p a) :
    bmat hm y (k • v) = k • bmat hm y v := by
  rw [bmat, bmat, ← mkMat_smul]
  congr 1
  funext s t
  simp only [Pi.smul_apply]
  split_ifs <;> simp

/-- `bmat` as a linear map. -/
def bmatL {m : ℕ} (hm : m ≤ n) (y : Gauge hf p a hm) : FrameDom hf p a →ₗ[ℝ] Mat m where
  toFun := bmat hm y
  map_add' := bmat_add hm y
  map_smul' := bmat_smul hm y

theorem bmat_mem_herm {m d : ℕ} (hd : 1 ≤ d) (hm : m ≤ n) (y : Gauge hf p a hm)
    (hy : ∀ s t, s < t → ∀ x : sideSp hf p a (Fin.castLE hm s) (Fin.castLE hm t), y s t x ∈ coef d)
    (v : FrameDom hf p a) : bmat hm y v ∈ Herm m d :=
  mkMat_mem_herm hd _ _ fun s t h => by simp only [h, ↓reduceDIte]; exact hy s t h _

theorem htr_bmat {m : ℕ} (hm : m ≤ n) (y : Gauge hf p a hm) (v : FrameDom hf p a) :
    htr (bmat hm y v) = ∑ s : Fin m, v.1 (Fin.castLE hm s) := by
  simp only [htr, bmat_diag, re_smul_cone]

end ProjectiveFaces.Glue

namespace ProjectiveFaces.Glue

open Set Module
open ProjectiveFacesTargets (U Flat Face Coef Mat coef Idem)
open ProjectiveFaces.Homogeneous ProjectiveFaces.Incidence ProjectiveFaces.Frame
  ProjectiveFaces.Compression ProjectiveFaces.Minors
open ProjectiveFaces.Projection (spanLift)

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}
  {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {e : Fin n → U N} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}

/-- **The induction statement of the proof of Theorem 5.2** for the first `m` frame indices: the
gauge `y` identifies every side space `X_{st}` (`s < t < m`) with `D = coef d`; the block array of
the lift of every extreme point of the face `F_{[m]}` is a real multiple of a trace-one idempotent;
and every trace-one idempotent of order `m` is the block array of a vector of the cone over
`F_{[m]}`. -/
def Glued (C : Ctx hf r p e a) {m : ℕ} (hm : m ≤ n) (d : ℕ) (y : Gauge hf p a hm) : Prop :=
  (∀ s t : Fin m, s < t → Function.Injective (y s t) ∧ Set.range (y s t) = coef d) ∧
  (∀ (b : P) (x : U N) (hx : (hf (pt ℒ b)).1 = {x}), pt ℒ b ≤ cflatP ℒ p (Gs n m) →
    bmat hm y (C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩) ∈ rankOne m d) ∧
  (∀ A ∈ Idem m d, ∃ (z : ℝ × U N) (hz : z ∈ spanLift K),
    z ∈ liftCone (hf (cflatP ℒ p (Gs n m))).1 ∧ bmat hm y (C.crd ⟨z, hz⟩) = A)

end ProjectiveFaces.Glue
