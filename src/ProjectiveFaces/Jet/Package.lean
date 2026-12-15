module

public import ProjectiveFaces.Jet.Pencil
public import ProjectiveFaces.Jet.Dual

/-!
# A chosen local graph at a point

`PencilAt M p` packages one `C²` local graph of `M` at `p`. Every quantity computed from it that
appears in the paper (conditions (i)-(iii), the dimension of the first normal space and of the
pencil, the type of the second fundamental form) is independent of the choice
(`ProjectiveFaces.Jet.chartIndependent`).
-/

@[expose] public section

namespace ProjectiveFaces.Jet

open ProjectiveFacesTargets ProjectiveFaces.Graph

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A `C²` local graph of `M` at `p`, with its numbers of tangent and normal coordinates. -/
structure PencilAt (M : Set X) (p : X) where
  /-- Number of tangent coordinates. -/
  m : ℕ
  /-- Number of normal coordinates. -/
  b : ℕ
  /-- The graph function. -/
  f : U m → U b
  isGraph : GraphAt 2 M p m b f

namespace PencilAt

variable {M : Set X} {p : X}

/-- A chosen `C²` local graph at a point of an embedded `C^j` submanifold, `j ≥ 2`. -/
noncomputable def ofEmbedded {j : WithTop ℕ∞} {m : ℕ} (hM : Embedded j M m) (hj : 2 ≤ j)
    (hp : p ∈ M) : PencilAt M p :=
  ⟨m, (hM p hp).choose, (hM p hp).choose_spec.choose,
    GraphAt.mono (hM p hp).choose_spec.choose_spec hj⟩

theorem ofEmbedded_m {j : WithTop ℕ∞} {m : ℕ} (hM : Embedded j M m) (hj : 2 ≤ j) (hp : p ∈ M) :
    (ofEmbedded hM hj hp).m = m := rfl

/-- The pencil: the span of all Hessians `e ∘ D²f(0)`. -/
noncomputable def pencil (P : PencilAt M p) : Submodule ℝ (Matrix (Fin P.m) (Fin P.m) ℝ) :=
  Submodule.span ℝ (Set.range (pencilMat P.f))

theorem finrank_pencil (P : PencilAt M p) :
    Module.finrank ℝ P.pencil = Module.finrank ℝ (firstNormal P.f) :=
  ProjectiveFaces.Jet.finrank_pencil P.f

/-- Two chosen graphs have the same dimensions and the same conditions. -/
theorem indep (P Q : PencilAt M p) :
    P.m = Q.m ∧ P.b = Q.b ∧ (∀ k, CondI P.f k ↔ CondI Q.f k) ∧ (CondII P.f ↔ CondII Q.f) ∧
      (CondIII P.f ↔ CondIII Q.f) ∧
      Module.finrank ℝ (firstNormal P.f) = Module.finrank ℝ (firstNormal Q.f) ∧
      ∀ d, FormTypeIn P.f d ↔ FormTypeIn Q.f d :=
  chartIndependent le_rfl P.isGraph Q.isGraph

end PencilAt

end ProjectiveFaces.Jet
