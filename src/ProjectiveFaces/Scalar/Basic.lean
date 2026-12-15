module

public import ProjectiveFaces.Canonical.Shared
public import CompositionAlgebras.Composition.Isomorphisms
public import CompositionAlgebras.Composition.Doubling

/-!
# The coefficient carrier: pairs of quaternions with the Cayley–Dickson product

The definitions of `ProjectiveFaces.Canonical` use `Coef = ℍ × ℍ` with the Cayley–Dickson product
`cmul (a, b) (c, d) = (a c - d̄ b, d a + b c̄)` and conjugation `cconj (a, b) = (ā, -b)`.
This file records

* the real-linear structure of the eight coordinates (`coordL`), the Euclidean pairing
  `cip x y = ∑ coord x c * coord y c` and its square `csq x = cip x x`;
* the subspaces `coefSub d` with carrier `coef d`;
* the identification `toCD` of `Coef` with the Cayley–Dickson double `CD ℍ[ℝ]` of the
  dependency, which carries `cmul` to the product, `cconj` to the conjugation `cstar` and `cip`
  to the defining inner product `ip`;
* consequently, for all of `Coef` (the octonions): norm multiplicativity (`normMul`), the
  adjoint identities `⟨a b, c⟩ = ⟨b, ā c⟩ = ⟨a, c b̄⟩` (`adjointMul`), alternativity and the
  cancellation `ā (a b) = |a|² b = (b a) ā` (`altCancel`), and conjugation as an
  anti-automorphism (`cconj_cmul`).

References: J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. 39 (2002), §2.2 (the
Cayley–Dickson construction) and §1.1; J. H. Conway and D. A. Smith, *On quaternions and
octonions*, A K Peters 2003, Chapter 6 (composition algebras, the adjoint identities and
alternativity). The composition-algebra identities themselves are those of the
`CompositionAlgebras` library of the dependency albert-sequential-measurements v3.0.1
(`CompositionAlgebras.Composition.Defs`, `Doubling`, `CayleyDickson`); they are imported, not
copied.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Scalar

open ProjectiveFacesTargets CompositionAlgebra
open scoped Quaternion

/-! ### Coordinates, pairing and the subspaces `coef d` -/

/-- The eight real coordinates as a real-linear map. -/
def coordL : Coef →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun := coord
  map_add' x y := by ext i; fin_cases i <;> simp [coord]
  map_smul' r x := by ext i; fin_cases i <;> simp [coord]

@[simp] theorem coordL_apply (x : Coef) : coordL x = coord x := rfl

theorem coord_add (x y : Coef) : coord (x + y) = coord x + coord y := coordL.map_add x y

theorem coord_smul (r : ℝ) (x : Coef) : coord (r • x) = r • coord x := coordL.map_smul r x

theorem coord_injective : Function.Injective coord := by
  intro x y h
  have h' : ∀ i, coord x i = coord y i := fun i => congrFun h i
  have h0 := h' 0; have h1 := h' 1; have h2 := h' 2; have h3 := h' 3
  have h4 := h' 4; have h5 := h' 5; have h6 := h' 6; have h7 := h' 7
  simp [coord] at h0 h1 h2 h3 h4 h5 h6 h7
  exact Prod.ext (by ext <;> assumption) (by ext <;> assumption)

/-- The Euclidean inner product of the eight real coordinates. -/
def cip (x y : Coef) : ℝ := ∑ c : Fin 8, coord x c * coord y c

/-- The sum of the squares of the eight real coordinates, `|x|²`. -/
def csq (x : Coef) : ℝ := cip x x

theorem cip_eq (x y : Coef) :
    cip x y = x.1.re * y.1.re + x.1.imI * y.1.imI + x.1.imJ * y.1.imJ + x.1.imK * y.1.imK +
      (x.2.re * y.2.re + x.2.imI * y.2.imI + x.2.imJ * y.2.imJ + x.2.imK * y.2.imK) := by
  simp [cip, coord, Fin.sum_univ_eight]; ring

theorem csq_eq_sum_sq (x : Coef) : csq x = ∑ c : Fin 8, coord x c ^ 2 := by
  simp [csq, cip, sq]

theorem cip_comm (x y : Coef) : cip x y = cip y x := by
  simp only [cip, mul_comm]

theorem csq_nonneg (x : Coef) : 0 ≤ csq x := by
  rw [csq_eq_sum_sq]; exact Finset.sum_nonneg fun c _ => sq_nonneg _

theorem csq_eq_zero_iff {x : Coef} : csq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [csq_eq_sum_sq] at h
    have hc : ∀ c ∈ (Finset.univ : Finset (Fin 8)), coord x c ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).1 h
    apply coord_injective
    ext c
    have := hc c (Finset.mem_univ c)
    have h0 : coord (0 : Coef) c = 0 := by fin_cases c <;> simp [coord]
    rw [h0]; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · rintro rfl; simp [csq, cip, coord, Fin.sum_univ_eight]

theorem cip_add_left (x y z : Coef) : cip (x + y) z = cip x z + cip y z := by
  simp only [cip, coord_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem cip_add_right (x y z : Coef) : cip x (y + z) = cip x y + cip x z := by
  rw [cip_comm, cip_add_left, cip_comm y, cip_comm z]

theorem cip_smul_left (r : ℝ) (x y : Coef) : cip (r • x) y = r * cip x y := by
  simp only [cip, coord_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem cip_smul_right (r : ℝ) (x y : Coef) : cip x (r • y) = r * cip x y := by
  rw [cip_comm, cip_smul_left, cip_comm]

/-- `coef d` as a real subspace of `Coef`. -/
def coefSub (d : ℕ) : Submodule ℝ Coef where
  carrier := coef d
  add_mem' {x y} hx hy i hi := by
    rw [coord_add, Pi.add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' i _ := by fin_cases i <;> simp [coord]
  smul_mem' r x hx i hi := by
    rw [coord_smul, Pi.smul_apply, hx i hi, smul_zero]

@[simp] theorem mem_coefSub {d : ℕ} {x : Coef} : x ∈ coefSub d ↔ x ∈ coef d := Iff.rfl

theorem mem_coef_eight (x : Coef) : x ∈ coef 8 := by
  intro i hi; exact absurd i.isLt (by omega)

theorem mem_coef_four {x : Coef} : x ∈ coef 4 ↔ x.2 = 0 := by
  constructor
  · intro h
    have h4 := h 4 (by decide); have h5 := h 5 (by decide)
    have h6 := h 6 (by decide); have h7 := h 7 (by decide)
    simp [coord] at h4 h5 h6 h7
    ext <;> simpa
  · intro h i hi
    fin_cases i <;> simp_all [coord]

theorem mem_coef_two {x : Coef} : x ∈ coef 2 ↔ x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0 := by
  constructor
  · intro h
    have h2 := h 2 (by decide); have h3 := h 3 (by decide)
    have h4 := h 4 (by decide); have h5 := h 5 (by decide)
    have h6 := h 6 (by decide); have h7 := h 7 (by decide)
    simp [coord] at h2 h3 h4 h5 h6 h7
    exact ⟨by ext <;> simpa, h2, h3⟩
  · rintro ⟨h, hj, hk⟩ i hi
    fin_cases i <;> simp_all [coord]

theorem mem_coef_one {x : Coef} :
    x ∈ coef 1 ↔ x.2 = 0 ∧ x.1.imI = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0 := by
  constructor
  · intro h
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide); have h3 := h 3 (by decide)
    have h4 := h 4 (by decide); have h5 := h 5 (by decide)
    have h6 := h 6 (by decide); have h7 := h 7 (by decide)
    simp [coord] at h1 h2 h3 h4 h5 h6 h7
    exact ⟨by ext <;> simpa, h1, h2, h3⟩
  · rintro ⟨h, hi', hj, hk⟩ i hi
    fin_cases i <;> simp_all [coord]

/-! ### Basic algebra of `cmul` and `cconj` -/

/-- The unit `(1, 0)` of `Coef`. -/
abbrev cone : Coef := (1, 0)

theorem cmul_add_left (x y z : Coef) : cmul (x + y) z = cmul x z + cmul y z := by
  simp only [cmul, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  ext <;> simp <;> ring

theorem cmul_add_right (x y z : Coef) : cmul x (y + z) = cmul x y + cmul x z := by
  simp only [cmul, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, star_add]
  ext <;> simp <;> ring

theorem cmul_smul_left (r : ℝ) (x y : Coef) : cmul (r • x) y = r • cmul x y := by
  simp only [cmul, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk]
  ext <;> simp <;> ring

theorem cmul_smul_right (r : ℝ) (x y : Coef) : cmul x (r • y) = r • cmul x y := by
  simp only [cmul, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk]
  ext <;> simp <;> ring

theorem cmul_zero_left (y : Coef) : cmul 0 y = 0 := by
  simpa using cmul_smul_left 0 0 y

theorem cmul_zero_right (x : Coef) : cmul x 0 = 0 := by
  simpa using cmul_smul_right 0 x 0

theorem cmul_sum_left {ι : Type*} (s : Finset ι) (f : ι → Coef) (y : Coef) :
    cmul (∑ i ∈ s, f i) y = ∑ i ∈ s, cmul (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cmul_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cmul_add_left, ih]

theorem cmul_sum_right {ι : Type*} (s : Finset ι) (x : Coef) (f : ι → Coef) :
    cmul x (∑ i ∈ s, f i) = ∑ i ∈ s, cmul x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cmul_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cmul_add_right, ih]

/-- `cmul` as a real bilinear map. -/
def cmulL : Coef →ₗ[ℝ] Coef →ₗ[ℝ] Coef :=
  LinearMap.mk₂ ℝ cmul cmul_add_left cmul_smul_left cmul_add_right cmul_smul_right

@[simp] theorem cmulL_apply (x y : Coef) : cmulL x y = cmul x y := rfl

theorem cconj_add (x y : Coef) : cconj (x + y) = cconj x + cconj y := by
  simp [cconj, add_comm]

theorem cconj_smul (r : ℝ) (x : Coef) : cconj (r • x) = r • cconj x := by
  simp [cconj]

theorem cconj_cconj (x : Coef) : cconj (cconj x) = x := by simp [cconj]

theorem cconj_zero : cconj 0 = 0 := by simp [cconj]

theorem cconj_sum {ι : Type*} (s : Finset ι) (f : ι → Coef) :
    cconj (∑ i ∈ s, f i) = ∑ i ∈ s, cconj (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cconj_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cconj_add, ih]

/-- `cconj` as a real-linear map. -/
def cconjL : Coef →ₗ[ℝ] Coef where
  toFun := cconj
  map_add' := cconj_add
  map_smul' := cconj_smul

@[simp] theorem cconjL_apply (x : Coef) : cconjL x = cconj x := rfl

theorem cmul_one_left (x : Coef) : cmul cone x = x := by
  ext <;> simp [cmul]

theorem cmul_one_right (x : Coef) : cmul x cone = x := by
  ext <;> simp [cmul]

theorem cconj_one : cconj cone = cone := by ext <;> simp [cconj]

/-! ### The identification with the Cayley–Dickson double of the dependency -/

theorem quat_cstar (q : ℍ[ℝ]) : cstar q = star q := by
  rw [Quaternion.cstar_eq]; ext <;> simp

theorem quat_ip (p q : ℍ[ℝ]) : ip p q = p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK :=
  rfl

/-- `Coef` as the Cayley–Dickson double `CD ℍ[ℝ]` of the dependency (the same pairs). -/
def toCD (x : Coef) : CD ℍ[ℝ] := CD.mk x.1 x.2

/-- Back from the double. -/
def ofCD (y : CD ℍ[ℝ]) : Coef := (y.fst, y.snd)

@[simp] theorem ofCD_toCD (x : Coef) : ofCD (toCD x) = x := rfl
@[simp] theorem toCD_ofCD (y : CD ℍ[ℝ]) : toCD (ofCD y) = y := rfl
@[simp] theorem toCD_fst (x : Coef) : (toCD x).fst = x.1 := rfl
@[simp] theorem toCD_snd (x : Coef) : (toCD x).snd = x.2 := rfl

theorem toCD_injective : Function.Injective toCD := fun x y h => by
  simpa using congrArg ofCD h

theorem toCD_add (x y : Coef) : toCD (x + y) = toCD x + toCD y := rfl
theorem toCD_smul (r : ℝ) (x : Coef) : toCD (r • x) = r • toCD x := rfl
theorem toCD_zero : toCD 0 = 0 := rfl
theorem toCD_one : toCD cone = 1 := rfl

theorem toCD_cmul (x y : Coef) : toCD (cmul x y) = toCD x * toCD y := by
  apply CD.ext <;> simp [cmul, quat_cstar]

theorem toCD_cconj (x : Coef) : toCD (cconj x) = cstar (toCD x) := by
  rw [CD.cstar_eq]; apply CD.ext <;> simp [cconj, quat_cstar]

theorem ip_toCD (x y : Coef) : ip (toCD x) (toCD y) = cip x y := by
  rw [CD.ip_eq, quat_ip, quat_ip, cip_eq]; rfl

theorem nf_toCD (x : Coef) : nf (toCD x) = csq x := ip_toCD x x

/-- `toCD` as a real-linear equivalence. -/
def toCDEquiv : Coef ≃ₗ[ℝ] CD ℍ[ℝ] where
  toFun := toCD
  map_add' := toCD_add
  map_smul' := toCD_smul
  invFun := ofCD
  left_inv := ofCD_toCD
  right_inv := toCD_ofCD

/-! ### Identities of the octonions in `Coef` -/

/-- Norm multiplicativity `|a b|² = |a|² |b|²` (Baez, *The octonions*, §1.1). -/
theorem normMul (a b : Coef) : csq (cmul a b) = csq a * csq b := by
  rw [← nf_toCD, ← nf_toCD, ← nf_toCD, toCD_cmul, comp]

/-- The adjoint identities `⟨a b, c⟩ = ⟨b, ā c⟩` and `⟨a b, c⟩ = ⟨a, c b̄⟩` (Conway–Smith,
*On quaternions and octonions*, §6.3). -/
theorem adjointMul (a b c : Coef) :
    cip (cmul a b) c = cip b (cmul (cconj a) c) ∧ cip (cmul a b) c = cip a (cmul c (cconj b)) := by
  refine ⟨?_, ?_⟩
  · rw [← ip_toCD, ← ip_toCD, toCD_cmul, toCD_cmul, toCD_cconj, ip_mul_adj_left]
  · rw [← ip_toCD, ← ip_toCD, toCD_cmul, toCD_cmul, toCD_cconj, ip_mul_adj_right]

/-- Alternativity `a (a b) = (a a) b`, `(b a) a = b (a a)` and the cancellation laws
`ā (a b) = |a|² b`, `(b a) ā = |a|² b` (Baez, *The octonions*, §1.1; Conway–Smith §6.3). -/
theorem altCancel (a b : Coef) :
    cmul a (cmul a b) = cmul (cmul a a) b ∧ cmul (cmul b a) a = cmul b (cmul a a) ∧
      cmul (cconj a) (cmul a b) = csq a • b ∧ cmul (cmul b a) (cconj a) = csq a • b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply toCD_injective <;>
    simp only [toCD_cmul, toCD_cconj, toCD_smul, ← nf_toCD]
  · exact left_alternative _ _
  · exact right_alternative _ _
  · exact cstar_mul_mul _ _
  · exact mul_mul_cstar _ _

/-- Conjugation reverses products: `(a b)* = b* a*`. -/
theorem cconj_cmul (a b : Coef) : cconj (cmul a b) = cmul (cconj b) (cconj a) := by
  apply toCD_injective
  simp only [toCD_cmul, toCD_cconj]
  exact cstar_mul _ _

/-- `a ā = ā a = |a|² 1`. -/
theorem cmul_cconj_self (a : Coef) : cmul a (cconj a) = csq a • cone ∧
    cmul (cconj a) a = csq a • cone := by
  refine ⟨?_, ?_⟩ <;> apply toCD_injective <;>
    simp only [toCD_cmul, toCD_cconj, toCD_smul, ← nf_toCD, toCD_one]
  · exact mul_cstar_self _
  · exact cstar_mul_self _

/-- The real part of `x ȳ` is the coordinate pairing: `Re (x ȳ) = ⟨x, y⟩`. -/
theorem re_cmul_cconj (x y : Coef) : (cmul x (cconj y)).1.re = cip x y := by
  simp [cmul, cconj, cip_eq]; ring

theorem re_cconj (x : Coef) : (cconj x).1.re = x.1.re := by simp [cconj]

theorem re_cmul_comm (x y : Coef) : (cmul x y).1.re = (cmul y x).1.re := by
  simp [cmul]; ring

theorem csq_cconj (x : Coef) : csq (cconj x) = csq x := by
  rw [← nf_toCD, ← nf_toCD, toCD_cconj, nf_cstar]

end ProjectiveFaces.Scalar
