module

public import ProjectiveFaces.Parallel.Model
public import ProjectiveFaces.SpinBasic.Fibre

/-!
# The second normal component is a constant multiple of the first

In the proof of the reduction lemma (Lemma 7.4) the graph has two normal components with Hessians
`B` and `C = α B`, `α` depending on the base point. Differentiating `C = α B` shows that
`(∂_y α) B(x, z)` is symmetric in `x, y, z`. In model coordinates `B = J(·, ·)` on `C²`, this
forces `∂_y α = 0`; that is `constantFactor`.

Proof as in the paper: for `y ≠ 0` and `n = J(y)`, a nonzero `x ∈ Σ_n` orthogonal to `y` has
`J(y, x) = 0` and `J(x) ∈ ℝ_{>0} n`, so `(∂_y α)(n) = 0` after interchanging `x` and `y`; the
symmetric trilinear map `(x, y, z) ↦ (∂_y α) J(x, z)` then vanishes on the diagonal, hence
everywhere, and the values `J(x, z)` span `Herm₂(C)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Reduction

open CompositionAlgebra ProjectiveFaces.SpinBasic ProjectiveFaces.Parallel Module

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]
variable {W' : Type*} [AddCommGroup W'] [Module ℝ W']

/-- If `(x, y, z) ↦ A y (J(x, z))` is symmetric under exchanging `x` and `y`, then `A = 0`
(dimension of `C` at least two). -/
theorem constantFactor (hC : 2 ≤ finrank ℝ C) (A : (C × C) →ₗ[ℝ] Herm2 C →ₗ[ℝ] W')
    (hsym : ∀ x y z, A y (Jpair x z) = A x (Jpair y z)) : A = 0 := by
  have := ProjectiveFaces.Symbol.nontrivial_of_two_le hC
  -- diagonal values vanish
  have hdiag : ∀ y : C × C, A y (J y) = 0 := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    obtain ⟨hd, htr⟩ := det_J_tr_J hy
    obtain ⟨x, hx0, hξ, r, hr, hJx⟩ := Symbol.exists_ker_mem_plane hC (ip2Dual y) hy
    rw [ip2Dual_apply] at hξ
    have hxm : x ∈ plane (J y) := (mem_plane_iff hd htr x).mpr ⟨r, hr.le, hJx⟩
    have hym : y ∈ plane (J y) := (mem_plane_iff hd htr y).mpr ⟨1, zero_le_one, by simp⟩
    have hyx : Jpair y x = 0 := by
      rw [Jpair_of_mem_plane hd htr hym hxm, ip2_symm, hξ, zero_div, zero_smul]
    have e := hsym x y x
    rw [Jpair_self, hJx, hyx, map_zero, map_smul] at e
    exact (smul_eq_zero.mp e).resolve_left hr.ne'
  -- the symmetric trilinear map vanishes
  have hT := trilinear_eq_zero (fun x y z => A y (Jpair x z))
    (fun x x' y z => by simp only [Jpair_add_left, map_add])
    (fun r x y z => by simp only [Jpair_smul_left, map_smul])
    (fun x y z => hsym x y z)
    (fun x y z => by
      show A y (Jpair x z) = A z (Jpair x y)
      rw [Jpair_symm x z, hsym z y x, Jpair_symm y x])
    (fun x => by simp only [Jpair_self, hdiag])
  refine LinearMap.ext fun y => ?_
  have hspan : Submodule.span ℝ (Set.range (J (C := C))) ≤ LinearMap.ker (A y) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← Jpair_self]
    exact hT x y x
  rw [span_range_J] at hspan
  refine LinearMap.ext fun n => ?_
  exact hspan (Submodule.mem_top (x := n))

end ProjectiveFaces.Reduction
