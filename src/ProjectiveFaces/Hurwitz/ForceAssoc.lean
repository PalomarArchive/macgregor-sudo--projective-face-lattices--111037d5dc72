module

public import CompositionAlgebras.Composition.Classification

/-!
# A conjugation identity forces associativity

In a real composition algebra `D` with conjugation `a ↦ ā` and norm form `|a|²`, consider the
identity
`|a|² (b c) = (b ā) (a c)` for all `a, b, c`.
For an imaginary `v` (`v̄ = -v`) the elements `1 + v` and `1 - v` have the same norm and
conjugates `1 - v` and `1 + v`. Expanding both instances by bilinearity and subtracting gives
`2 (b (v c) - (b v) c) = 0`, so imaginary elements associate with everything; real multiples of
the unit associate trivially, hence `D` is associative. No division is used and Artin's theorem is
not invoked. This is the step in the proof of the paper's Theorem 5.2 where a fourth independent
point forces associativity.

The octonions do not satisfy the identity: with the dependency's basis `e₀, …, e₇`, the triple
`a = 1 + e₂`, `b = e₁`, `c = e₃` violates it (the octonions are not associative; Baez,
*The octonions*, Bull. AMS 39 (2002), §2.2).

Conjugation and norm form are those of the dependency: `CompositionAlgebra.cstar` and
`CompositionAlgebra.nf` (albert-sequential-measurements v3.0.1, `4bdf217`).
-/

@[expose] public section

namespace ProjectiveFaces.Hurwitz

open CompositionAlgebra

section General

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]

/-- An element with `v̄ = -v` is orthogonal to the unit. -/
theorem ip_one_eq_zero_of_cstar_eq_neg {v : C} (hv : cstar v = -v) : ip v 1 = 0 := by
  have h : (2 * ip v 1) • (1 : C) = 0 := by
    have := hv
    rw [cstar_apply] at this
    linear_combination (norm := module) this
  rcases smul_eq_zero.mp h with h | h
  · linarith
  · exact absurd h one_ne_zero

/-- **The associativity step** (proof of the paper's Theorem 5.2). If
`|a|² (b c) = (b ā) (a c)` for all `a, b, c`, then `(b v) c = b (v c)` for every imaginary `v`
(`v̄ = -v`) and all `b, c`. The proof subtracts the instances `a = 1 + v` and `a = 1 - v`. -/
theorem assoc_imag_of_conjIdentity
    (h : ∀ a b c : C, nf a • (b * c) = (b * cstar a) * (a * c))
    {v : C} (hv : cstar v = -v) (b c : C) : (b * v) * c = b * (v * c) := by
  have hv1 : ip v 1 = 0 := ip_one_eq_zero_of_cstar_eq_neg hv
  have hn : nf (1 - v) = nf (1 + v) := by
    rw [nf_add, nf_sub, ip_symm, hv1]; ring
  have hc₁ : cstar (1 + v) = 1 - v := by rw [cstar_add, cstar_one, hv, sub_eq_add_neg]
  have hc₂ : cstar (1 - v) = 1 + v := by rw [cstar_sub, cstar_one, hv, sub_neg_eq_add]
  have h₁ := h (1 + v) b c
  have h₂ := h (1 - v) b c
  rw [hc₁] at h₁
  rw [hc₂, hn] at h₂
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul] at h₁ h₂
  linear_combination (norm := module) (1 / 2 : ℝ) • (h₁ - h₂)

/-- **A conjugation identity forces associativity** (proof of the paper's Theorem 5.2). In a
real composition algebra, if `|a|² (b c) = (b ā) (a c)` for all `a, b, c`, then the product is
associative. -/
theorem forceAssoc (h : ∀ a b c : C, nf a • (b * c) = (b * cstar a) * (a * c)) (a b c : C) :
    (a * b) * c = a * (b * c) := by
  have hb : b = (ip b 1) • (1 : C) + impart b := (impart_add_re b).symm
  have hv : cstar (impart b) = -impart b := cstar_of_pure (isPure_impart b)
  have key := assoc_imag_of_conjIdentity h hv a c
  rw [hb]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, key]

omit [Nontrivial C] in
/-- The converse: an associative composition algebra satisfies the conjugation identity, since
`ā a = |a|² 1`. -/
theorem conjIdentity_of_assoc (hassoc : ∀ a b c : C, (a * b) * c = a * (b * c))
    (a b c : C) : nf a • (b * c) = (b * cstar a) * (a * c) := by
  rw [hassoc, ← hassoc (cstar a), cstar_mul_self, smul_mul_assoc, one_mul, mul_smul_comm]

end General

/-! ### The octonionic witness -/

/-- **The octonions violate the conjugation identity.** For `a = 1 + e₂`, `b = e₁`, `c = e₃`
in the dependency's basis, `|a|² (b c) ≠ (b ā) (a c)`: the left side is `2 e₇`, the right side
`2 e₆`. -/
theorem octWitness :
    nf (1 + Octonion.basisVec 2) • (Octonion.basisVec 1 * Octonion.basisVec 3) ≠
      (Octonion.basisVec 1 * cstar (1 + Octonion.basisVec 2)) *
        ((1 + Octonion.basisVec 2) * Octonion.basisVec 3) := by
  intro h
  have hmul : ∀ x y : Octonion, x * y = Octonion.mul x y := fun _ _ => rfl
  have h7 := congrArg (fun x : Octonion => x.coords 7) h
  simp only [cstar_apply, ip, nf, CompositionAlgebra.B, Octonion.ipBilin_apply, Octonion.octIp,
    Fin.sum_univ_eight, hmul, sub_eq_add_neg, Octonion.smul_coords, Octonion.add_coords,
    Octonion.neg_coords, Octonion.mul, Octonion.basisVec, Octonion.one_def, Octonion.one] at h7
  norm_num at h7

/-- The conjugation identity does not hold in the octonions. -/
theorem oct_not_conjIdentity :
    ¬ ∀ a b c : Octonion, nf a • (b * c) = (b * cstar a) * (a * c) :=
  fun h => octWitness (h _ _ _)

end ProjectiveFaces.Hurwitz
