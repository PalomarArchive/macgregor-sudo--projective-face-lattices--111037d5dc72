module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import ProjectiveFaces.Topology.OpenMaps

/-!
# Punctured spheres and the dimension of a sphere

Two elementary facts about round spheres used for the dimension count in a projective plane of
faces.

* `puncturedChart`: a subset `S` homeomorphic to the unit sphere of `ℝ^{k+1}`, with one point
  `p ∈ S` removed, is homeomorphic to `ℝ^k`; the homeomorphism and its inverse are given as maps
  on the ambient space (stereographic projection from the image of `p`).
* `sphereDim_le`, `sphereDim_eq`: a continuous injection between spheres cannot lower the
  dimension; homeomorphic spheres have equal dimension. This is Brouwer's invariance of dimension
  (L. E. J. Brouwer, *Beweis der Invarianz der Dimensionenzahl*, Math. Ann. 70 (1911)), applied to
  stereographic charts.
-/

@[expose] public section

namespace ProjectiveFaces.PlaneTopology

open Set Module Metric

/-- A subset `S` homeomorphic to the unit sphere of `ℝ^{k+1}`, punctured at a point `p ∈ S`, is
homeomorphic to `ℝ^k`: there are maps `σ` (continuous on `S \ {p}`) and `τ` (continuous, with
values in `S \ {p}`) inverse to each other. -/
theorem puncturedChart {X : Type*} [TopologicalSpace X] {S : Set X} {k : ℕ}
    (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {p : X} (hp : p ∈ S) :
    ∃ (σ : X → EuclideanSpace ℝ (Fin k)) (τ : EuclideanSpace ℝ (Fin k) → X),
      ContinuousOn σ (S \ {p}) ∧ Continuous τ ∧ (∀ u, τ u ∈ S \ {p}) ∧
      (∀ u, σ (τ u) = u) ∧ ∀ x ∈ S \ {p}, τ (σ x) = x := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set v := e ⟨p, hp⟩ with hv
  set ψ := stereographic' k v with hψ
  have hsrc : ψ.source = {v}ᶜ := stereographic'_source v
  have htgt : ψ.target = univ := stereographic'_target v
  have hne : ∀ x (hx : x ∈ S), x ≠ p → e ⟨x, hx⟩ ∈ ψ.source := by
    intro x hx hxp
    rw [hsrc]
    intro h
    apply hxp
    have := e.injective h
    simpa using congrArg Subtype.val this
  let σ : X → EuclideanSpace ℝ (Fin k) := fun x => if hx : x ∈ S then ψ (e ⟨x, hx⟩) else 0
  let τ : EuclideanSpace ℝ (Fin k) → X := fun u => ((e.symm (ψ.symm u)) : X)
  have hσ : ∀ x (hx : x ∈ S), σ x = ψ (e ⟨x, hx⟩) := fun x hx => by simp [σ, hx]
  have hψs : Continuous ψ.symm := by
    rw [← continuousOn_univ, ← htgt]; exact ψ.continuousOn_symm
  refine ⟨σ, τ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (S \ {p}).domRestrict σ = fun x => ψ (e ⟨x.1, x.2.1⟩) := by
      funext x; exact hσ x.1 x.2.1
    rw [this]
    refine ψ.continuousOn.comp_continuous ?_ ?_
    · exact e.continuous.comp (by fun_prop)
    · intro x; exact hne x.1 x.2.1 x.2.2
  · exact continuous_subtype_val.comp (e.symm.continuous.comp hψs)
  · intro u
    refine ⟨(e.symm (ψ.symm u)).2, ?_⟩
    intro h
    have h1 : ψ.symm u ∈ ψ.source := ψ.map_target (by rw [htgt]; trivial)
    rw [hsrc] at h1
    apply h1
    have : e.symm (ψ.symm u) = ⟨p, hp⟩ := Subtype.ext h
    show ψ.symm u = v
    rw [hv, ← this, Homeomorph.apply_symm_apply]
  · intro u
    have hu : τ u ∈ S := (e.symm (ψ.symm u)).2
    rw [hσ _ hu]
    have : (⟨τ u, hu⟩ : S) = e.symm (ψ.symm u) := rfl
    rw [this, Homeomorph.apply_symm_apply]
    exact ψ.right_inv (by rw [htgt]; trivial)
  · intro x hx
    simp only [τ]
    rw [hσ x hx.1, ψ.left_inv (hne x hx.1 hx.2), Homeomorph.symm_apply_apply]

/-- A continuous injection from the `a`-sphere into the `b`-sphere forces `a ≤ b` (invariance of
dimension, applied to stereographic charts). -/
theorem sphereDim_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b : ℕ}
    (eX : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1)
    (eY : Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1) (f : X → Y) (hf : Continuous f)
    (hinj : Function.Injective f) : a ≤ b := by
  have hmem : (EuclideanSpace.single (0 : Fin (a + 1)) (1 : ℝ)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1 := by
    simp
  set x₀ : X := eX.symm ⟨_, hmem⟩
  obtain ⟨σX, τX, -, hτX, hτXmem, hστX, -⟩ :=
    puncturedChart ((Homeomorph.Set.univ X).trans eX) (mem_univ x₀)
  obtain ⟨σY, τY, hσY, -, -, -, hστY⟩ :=
    puncturedChart ((Homeomorph.Set.univ Y).trans eY) (mem_univ (f x₀))
  have hne : ∀ u, f (τX u) ∈ (univ : Set Y) \ {f x₀} := by
    intro u
    refine ⟨mem_univ _, ?_⟩
    intro h
    exact (hτXmem u).2 (hinj h)
  have hle := ProjectiveFaces.Topology.chartDimLe (E := EuclideanSpace ℝ (Fin a))
    (F := EuclideanSpace ℝ (Fin b)) isOpen_univ univ_nonempty (f := fun u => σY (f (τX u)))
    (hσY.comp_continuous (hf.comp hτX) hne).continuousOn ?_
  · simpa using hle
  · intro u _ w _ h
    have h1 : f (τX u) = f (τX w) := by
      rw [← hστY _ (hne u), ← hστY _ (hne w)]
      exact congrArg τY h
    rw [← hστX u, ← hστX w, hinj h1]

/-- Homeomorphic spheres have equal dimension. -/
theorem sphereDim_eq {X : Type*} [TopologicalSpace X] {a b : ℕ}
    (eA : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1)
    (eB : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1) : a = b :=
  le_antisymm (sphereDim_le eA eB id continuous_id Function.injective_id)
    (sphereDim_le eB eA id continuous_id Function.injective_id)

end ProjectiveFaces.PlaneTopology
