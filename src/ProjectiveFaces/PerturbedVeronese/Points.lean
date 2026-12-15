module

public import ProjectiveFaces.PerturbedVeronese.Third

/-!
# Example 8.4: the pointwise conditions in every local graph, and the form type `ℝ`
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology

namespace ProjectiveFaces.PerturbedVeronese

open ProjectiveFacesTargets ProjectiveFaces.PointwiseExamples ProjectiveFaces.Graph
    ProjectiveFaces.Jet

/-- At every point of `M_ε`, for every `C²` local graph: `m = 2`, `b = 3`, (iii), a pencil of
dimension three, (i) with `k = 1` and (ii). -/
theorem surf_point {ε : ℝ} (hε : |ε| < 1 / 2) {p : U 5} (hp : p ∈ surf ε) {m b : ℕ}
    {f : U m → U b} (hf : GraphAt 2 (surf ε) p m b f) :
    m = 2 ∧ b = 3 ∧ CondIII f ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat f))) = 3 ∧
      CondI f 1 ∧ CondII f := by
  obtain ⟨b', f', hg⟩ := surf_graph ε hp
  have hm : m = 2 := ((graphDimEq (GraphAt.mono hg two_le_infty) hf).1).symm
  have hdim := ProjectiveFaces.Pencil.dim_eq_of_graphAt hf
  subst hm
  have hb : b = 3 := by omega
  subst hb
  have h3 := surf_condIII hε hp hf
  have hinj : Function.Injective (pencilLin f) := h3
  have hfin : Module.finrank ℝ (LinearMap.range (pencilLin f)) = 3 := by
    rw [LinearMap.finrank_range_of_inj hinj, Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  have hc := ProjectiveFaces.Pencil.contDiffAt_of_graphAt hf
  have hle : LinearMap.range (pencilLin f) ≤ symTwo := by
    rintro Q ⟨e, rfl⟩
    rw [mem_symTwo]; exact pencilMat_isSymm hc e
  have heq : LinearMap.range (pencilLin f) = symTwo :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin, finrank_symTwo])
  have hall : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsSymm → Q ∈ Set.range (pencilMat f) := by
    intro Q hQ
    rw [range_pencilMat_eq, SetLike.mem_coe, heq, mem_symTwo]; exact hQ
  obtain ⟨hI, hII⟩ := condI_condII_of_two hall
  refine ⟨rfl, rfl, h3, ?_, hI, hII⟩
  rw [span_range_pencilMat, hfin]

/-- **Form type `ℝ` at every point.** The second fundamental form of `M_ε` has type `ℝ`
(`d = 1`) at each point (Proposition 6.3 with `k = 1`, `Pencil.pencilAtPoint`). -/
theorem surf_formType {ε : ℝ} (hε : |ε| < 1 / 2) {p : U 5} (hp : p ∈ surf ε) :
    SecondFormType (surf ε) p 1 := by
  obtain ⟨hK, hcv, hext, -⟩ := body_facts hε
  obtain ⟨b, f, hg⟩ := surf_graph ε hp
  have hg2 := GraphAt.mono hg two_le_infty
  obtain ⟨-, -, -, -, hI, hII⟩ := surf_point hε hp hg2
  have hp' : p ∈ Set.extremePoints ℝ (body ε) := by rw [hext]; exact hp
  have hg2' : GraphAt 2 (Set.extremePoints ℝ (body ε)) p 2 b f := by rw [hext]; exact hg2
  obtain ⟨-, -, σ, χ, hσ, hrσ, hχ, himχ, hJ, -⟩ :=
    ProjectiveFaces.Pencil.pencilAtPoint (body ε) ⟨p, (extremePoints_subset hp')⟩ hK hcv
      (body_affineSpan ε) p hp' f hg2' (by norm_num) 1 hI hII
  refine ⟨2, b, f, hg2, σ, (2 : ℝ) • χ, hσ, hrσ, ?_, ?_, ?_⟩
  · intro X hX Y hY hXY
    apply hχ hX hY
    have := congrArg (fun z => (1 / 2 : ℝ) • z) hXY
    simpa [smul_smul] using this
  · apply Set.Subset.antisymm
    · rintro _ ⟨X, hX, rfl⟩
      have : χ X ∈ firstNormal f := by
        rw [← SetLike.mem_coe, ← himχ]; exact ⟨X, hX, rfl⟩
      exact Submodule.smul_mem _ 2 this
    · intro y hy
      have : (1 / 2 : ℝ) • y ∈ χ '' Herm 2 1 := by
        rw [himχ, SetLike.mem_coe]; exact Submodule.smul_mem _ _ hy
      obtain ⟨X, hX, hXy⟩ := this
      refine ⟨X, hX, ?_⟩
      simp only [LinearMap.smul_apply, hXy, smul_smul]; norm_num
  · intro s
    simp only [LinearMap.smul_apply, hJ s, smul_smul]; norm_num

end ProjectiveFaces.PerturbedVeronese
