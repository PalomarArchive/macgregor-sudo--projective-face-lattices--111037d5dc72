module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Data.Nat.Cast.Field

/-!
# A Leibniz rule for iterated forward differences without shifts

For a biadditive map `B` and functions `f`, `g`, the `j`-th forward difference of `y ↦ B (f y) (g y)` at a
point `x` is a combination of the products `B (δ^a f x) (δ^b g x)` of differences at the *same* point
`x`, with integer coefficients `leibnizCoef j a b = ∑ₙ (-1)^(j-n) C(j,n) C(n,a) C(n,b)`
(`fwdDiff_iter_bilin`). The coefficient vanishes when `a + b < j` (`leibnizCoef_eq_zero`), because
`n ↦ C(n,a) C(n,b)` is a polynomial of degree `a + b`. So only products whose orders add up to at least
`j` occur. The proof combines the two Newton formulae of Mathlib (`fwdDiff_iter_eq_sum_shift`,
`shift_eq_sum_fwdDiff_iter`).

This is the form of the discrete product rule used for the higher-order difference estimates: every
term is a product of differences at one point, so Hölder's inequality and the interpolation
inequalities apply without translating factors.
-/

@[expose] public section

open Finset Polynomial

namespace ProjectiveFaces.Nested

/-- The coefficient `∑ₙ (-1)^(j-n) C(j,n) C(n,a) C(n,b)` in the Leibniz rule. -/
def leibnizCoef (j a b : ℕ) : ℤ :=
  ∑ n ∈ range (j + 1), (-1 : ℤ) ^ (j - n) * (j.choose n : ℤ) * (n.choose a : ℤ) * (n.choose b : ℤ)

/-- Extending a binomial sum beyond its natural range. -/
theorem sum_choose_extend {G : Type*} [AddCommMonoid G] {n j : ℕ} (hn : n ≤ j) (u : ℕ → G) :
    ∑ a ∈ range (n + 1), n.choose a • u a = ∑ a ∈ range (j + 1), n.choose a • u a := by
  refine Finset.sum_subset (range_subset_range.2 (by omega)) fun a _ ha => ?_
  rw [mem_range, not_lt] at ha
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]

/-- **Leibniz rule without shifts** for a biadditive map. -/
theorem fwdDiff_iter_bilin {M E F K : Type*} [AddCommMonoid M] [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup K] (B : E →+ F →+ K) (f : M → E) (g : M → F) (h : M) (j : ℕ) (x : M) :
    (fwdDiff h)^[j] (fun y => B (f y) (g y)) x =
      ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1),
        leibnizCoef j a b • B ((fwdDiff h)^[a] f x) ((fwdDiff h)^[b] g x) := by
  rw [fwdDiff_iter_eq_sum_shift]
  have hexp : ∀ n ∈ range (j + 1), B (f (x + n • h)) (g (x + n • h)) =
      ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1),
        ((n.choose a : ℤ) * (n.choose b : ℤ)) • B ((fwdDiff h)^[a] f x) ((fwdDiff h)^[b] g x) := by
    intro n hn
    have hn' : n ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hn)
    rw [shift_eq_sum_fwdDiff_iter h f n x, shift_eq_sum_fwdDiff_iter h g n x,
      sum_choose_extend hn', sum_choose_extend hn']
    simp only [map_sum, AddMonoidHom.finsetSum_apply, map_nsmul, AddMonoidHom.nsmul_apply]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [smul_smul, ← Nat.cast_smul_eq_nsmul ℤ]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl fun n hn => by rw [hexp n hn]]
  simp_rw [smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [leibnizCoef, sum_smul]
  refine sum_congr rfl fun n _ => ?_
  rw [smul_smul]
  ring_nf

/-- The polynomial `X ↦ C(X, a) C(X, b)` over `ℚ`, of degree `a + b`. -/
noncomputable def chooseProd (a b : ℕ) : ℚ[X] :=
  ((a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹) • (descPochhammer ℚ a * descPochhammer ℚ b)

theorem chooseProd_eval (a b n : ℕ) :
    (chooseProd a b).eval (n : ℚ) = (n.choose a : ℚ) * (n.choose b : ℚ) := by
  have ha : ((n.choose a : ℕ) : ℚ) = (n.descFactorial a : ℚ) / a.factorial := by
    rw [Nat.choose_eq_descFactorial_div_factorial, Nat.cast_div_charZero (Nat.factorial_dvd_descFactorial n a)]
  have hb : ((n.choose b : ℕ) : ℚ) = (n.descFactorial b : ℚ) / b.factorial := by
    rw [Nat.choose_eq_descFactorial_div_factorial, Nat.cast_div_charZero (Nat.factorial_dvd_descFactorial n b)]
  rw [chooseProd, eval_smul, eval_mul, descPochhammer_eval_eq_descFactorial,
    descPochhammer_eval_eq_descFactorial, ha, hb, smul_eq_mul]
  ring

theorem chooseProd_natDegree_le (a b : ℕ) : (chooseProd a b).natDegree ≤ a + b := by
  rw [chooseProd]
  refine (natDegree_smul_le _ _).trans ?_
  refine natDegree_mul_le.trans ?_
  rw [descPochhammer_natDegree, descPochhammer_natDegree]

/-- The Leibniz coefficient vanishes when the orders add up to less than `j`. -/
theorem leibnizCoef_eq_zero {j a b : ℕ} (hab : a + b < j) : leibnizCoef j a b = 0 := by
  have hdeg : (chooseProd a b).natDegree < j := (chooseProd_natDegree_le a b).trans_lt hab
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at h0
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply] at h0
  have : ((leibnizCoef j a b : ℤ) : ℚ) = 0 := by
    rw [← h0, leibnizCoef]
    push_cast
    refine sum_congr rfl fun n _ => ?_
    rw [zsmul_eq_mul, chooseProd_eval]
    push_cast
    ring
  exact_mod_cast this

end ProjectiveFaces.Nested
