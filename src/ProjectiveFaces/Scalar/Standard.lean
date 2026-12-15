module

public import ProjectiveFaces.Scalar.Basic
public import ProjectiveFaces.Hurwitz.ForceAssoc

/-!
# The four coefficient algebras as the standard algebras

For `d = 1, 2, 4, 8` the subspace `coef d` of `Coef = ℍ × ℍ` (the elements whose real
coordinates of index at least `d` vanish) is a copy of `ℝ`, `ℂ`, `ℍ`, `𝕆`. A `CoefEmb D d`
records a real-linear injection of a composition algebra `D` onto `coef d` carrying the product
to `cmul`, the unit to `(1, 0)`, the conjugation `cstar` to `cconj` and the inner product `ip`
to the coordinate pairing `cip`. The four instances are `embReal`, `embComplex`, `embQuat`
(onto `coef 1`, `coef 2`, `coef 4`) and `embOct` (onto all of `Coef`), the last being the
inverse of `octEquiv : Coef ≃ₗ[ℝ] Octonion`, the composite of `Coef = CD ℍ` with the
identification `cdQuaternionEquiv` of the dependency. The composition-algebra structures on
`ℝ`, `ℂ`, `ℍ[ℝ]` and `Octonion` are the instances of the dependency
(`CompositionAlgebras.Composition.Instances`).

`subalgebra` collects, for `d = 1, 2, 4, 8`: `coef d` is a real subspace of dimension `d`
containing the unit and closed under `cmul` and `cconj`. `octWitness` and `coef_nonassoc`
transport the failure of the conjugation identity and of associativity from the octonions.

References: J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. 39 (2002), §§1.1, 2.2;
A. Hurwitz, *Über die Composition der quadratischen Formen von beliebig vielen Variablen*,
Nachr. Ges. Wiss. Göttingen (1898) (the four normed division algebras).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Scalar

open ProjectiveFacesTargets CompositionAlgebra
open scoped Quaternion

variable {D : Type*} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]

/-- A real-linear injection of the composition algebra `D` onto `coef d`, carrying the unit,
product, conjugation and inner product of `D` to `(1, 0)`, `cmul`, `cconj` and `cip`. -/
structure CoefEmb (D : Type*) [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D]
    [SMulCommClass ℝ D D] [CompositionAlgebra D] (d : ℕ) where
  /-- The underlying linear map. -/
  toLin : D →ₗ[ℝ] Coef
  injective : Function.Injective toLin
  range_eq : Set.range toLin = coef d
  map_one : toLin 1 = cone
  map_mul : ∀ x y : D, toLin (x * y) = cmul (toLin x) (toLin y)
  map_cstar : ∀ x : D, toLin (cstar x) = cconj (toLin x)
  map_ip : ∀ x y : D, cip (toLin x) (toLin y) = ip x y

namespace CoefEmb

variable {d : ℕ} (e : CoefEmb D d)
include e

theorem mem (x : D) : e.toLin x ∈ coef d := e.range_eq ▸ Set.mem_range_self x

theorem exists_eq {x : Coef} (hx : x ∈ coef d) : ∃ y : D, e.toLin y = x := by
  rw [← e.range_eq] at hx; exact hx

theorem map_nf (x : D) : csq (e.toLin x) = nf x := e.map_ip x x

theorem map_smul_one (r : ℝ) : e.toLin (r • (1 : D)) = r • cone := by
  rw [map_smul, e.map_one]

theorem range_eq_submodule : LinearMap.range e.toLin = coefSub d := by
  ext x; simp only [LinearMap.mem_range, mem_coefSub]
  rw [← e.range_eq]; rfl

/-- The real-linear equivalence of `D` with the subspace `coef d`. -/
def equiv : D ≃ₗ[ℝ] coefSub d :=
  (LinearEquiv.ofInjective e.toLin e.injective).trans (LinearEquiv.ofEq _ _ e.range_eq_submodule)

@[simp] theorem equiv_apply (x : D) : (e.equiv x : Coef) = e.toLin x := rfl

theorem finrank_coefSub : Module.finrank ℝ (coefSub d) = Module.finrank ℝ D :=
  e.equiv.finrank_eq.symm

theorem cmul_mem {x y : Coef} (hx : x ∈ coef d) (hy : y ∈ coef d) : cmul x y ∈ coef d := by
  obtain ⟨a, rfl⟩ := e.exists_eq hx
  obtain ⟨b, rfl⟩ := e.exists_eq hy
  rw [← e.map_mul]; exact e.mem _

theorem cconj_mem {x : Coef} (hx : x ∈ coef d) : cconj x ∈ coef d := by
  obtain ⟨a, rfl⟩ := e.exists_eq hx
  rw [← e.map_cstar]; exact e.mem _

theorem one_mem : cone ∈ coef d := e.map_one ▸ e.mem 1

end CoefEmb

/-! ### Transport along isomorphisms of composition algebras -/

section Iso

variable {E : Type*} [NonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
  [CompositionAlgebra E]

theorem compIso_map_ip {f : D ≃ₗ[ℝ] E} (h : IsCompIso f) (x y : D) :
    ip (f x) (f y) = ip x y := by
  have hxy := h.map_nf (x + y)
  rw [map_add, nf_add, nf_add, h.map_nf, h.map_nf] at hxy
  linarith

theorem compIso_map_cstar {f : D ≃ₗ[ℝ] E} (h : IsCompIso f) (x : D) :
    f (cstar x) = cstar (f x) := by
  rw [cstar_apply, cstar_apply, map_sub, map_smul, h.map_one]
  congr 3
  rw [← h.map_one]; exact (compIso_map_ip h x 1).symm

end Iso

/-! ### The four embeddings -/

/-- `ℝ` onto `coef 1`: `r ↦ (r, 0)`. -/
def embReal : CoefEmb ℝ 1 where
  toLin :=
    { toFun := fun r => ((⟨r, 0, 0, 0⟩ : ℍ[ℝ]), (0 : ℍ[ℝ]))
      map_add' := fun r s => by ext <;> simp
      map_smul' := fun r s => by ext <;> simp }
  injective r s h := by simpa using congrArg (fun x : Coef => x.1.re) h
  range_eq := by
    ext x; simp only [Set.mem_range, LinearMap.coe_mk, AddHom.coe_mk, mem_coef_one]
    constructor
    · rintro ⟨r, rfl⟩; simp
    · rintro ⟨h2, hi, hj, hk⟩
      exact ⟨x.1.re, Prod.ext (by ext <;> simp [hi, hj, hk]) h2.symm⟩
  map_one := by ext <;> rfl
  map_mul x y := by ext <;> simp [cmul]
  map_cstar x := by ext <;> simp [cconj]
  map_ip x y := by rw [cip_eq]; simp; rfl

/-- `ℂ` onto `coef 2`: `a + b i ↦ (a + b i, 0)`. -/
def embComplex : CoefEmb ℂ 2 where
  toLin :=
    { toFun := fun z => ((⟨z.re, z.im, 0, 0⟩ : ℍ[ℝ]), (0 : ℍ[ℝ]))
      map_add' := fun z w => by ext <;> simp
      map_smul' := fun r z => by ext <;> simp }
  injective z w h := by
    have h1 := congrArg (fun x : Coef => x.1.re) h
    have h2 := congrArg (fun x : Coef => x.1.imI) h
    simp at h1 h2
    exact Complex.ext h1 h2
  range_eq := by
    ext x; simp only [Set.mem_range, LinearMap.coe_mk, AddHom.coe_mk, mem_coef_two]
    constructor
    · rintro ⟨z, rfl⟩; simp
    · rintro ⟨h2, hj, hk⟩
      exact ⟨⟨x.1.re, x.1.imI⟩, Prod.ext (by ext <;> simp [hj, hk]) h2.symm⟩
  map_one := by ext <;> rfl
  map_mul x y := by ext <;> simp [cmul]; ring
  map_cstar x := by ext <;> simp [cconj]
  map_ip x y := by rw [cip_eq]; simp; rfl

/-- `ℍ` onto `coef 4`: `q ↦ (q, 0)`. -/
def embQuat : CoefEmb ℍ[ℝ] 4 where
  toLin :=
    { toFun := fun q => (q, (0 : ℍ[ℝ]))
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun r q => by ext <;> simp }
  injective p q h := congrArg Prod.fst h
  range_eq := by
    ext x; simp only [Set.mem_range, LinearMap.coe_mk, AddHom.coe_mk, mem_coef_four]
    constructor
    · rintro ⟨q, rfl⟩; rfl
    · intro h2; exact ⟨x.1, Prod.ext rfl h2.symm⟩
  map_one := rfl
  map_mul x y := by ext <;> simp [cmul]
  map_cstar x := by ext <;> simp [cconj, quat_cstar]
  map_ip x y := by rw [cip_eq, quat_ip]; simp

/-- `Coef` and the octonions of the dependency: `Coef = CD ℍ` followed by the identification
`cdQuaternionEquiv : CD ℍ[ℝ] ≃ₗ[ℝ] Octonion`. -/
def octEquiv : Coef ≃ₗ[ℝ] Octonion := toCDEquiv.trans cdQuaternionEquiv

theorem octEquiv_apply (x : Coef) : octEquiv x = cdQuaternionEquiv (toCD x) := rfl

theorem octEquiv_cmul (x y : Coef) : octEquiv (cmul x y) = octEquiv x * octEquiv y := by
  rw [octEquiv_apply, toCD_cmul, cdQuaternionEquiv_isCompIso.map_mul]; rfl

theorem octEquiv_cconj (x : Coef) : octEquiv (cconj x) = cstar (octEquiv x) := by
  rw [octEquiv_apply, toCD_cconj, compIso_map_cstar cdQuaternionEquiv_isCompIso]; rfl

theorem octEquiv_one : octEquiv cone = 1 := by
  rw [octEquiv_apply, toCD_one, cdQuaternionEquiv_isCompIso.map_one]

theorem ip_octEquiv (x y : Coef) : ip (octEquiv x) (octEquiv y) = cip x y := by
  rw [octEquiv_apply, octEquiv_apply, compIso_map_ip cdQuaternionEquiv_isCompIso, ip_toCD]

theorem nf_octEquiv (x : Coef) : nf (octEquiv x) = csq x := ip_octEquiv x x

/-- The octonions onto `coef 8 = Coef`: the inverse of `octEquiv`. -/
def embOct : CoefEmb Octonion 8 where
  toLin := octEquiv.symm.toLinearMap
  injective := octEquiv.symm.injective
  range_eq := by
    ext x; simp only [LinearEquiv.coe_coe, Set.mem_range]
    exact ⟨fun _ => mem_coef_eight x, fun _ => ⟨octEquiv x, octEquiv.symm_apply_apply x⟩⟩
  map_one := by
    apply octEquiv.injective; simp [octEquiv_one]
  map_mul x y := by
    apply octEquiv.injective; simp [octEquiv_cmul]
  map_cstar x := by
    apply octEquiv.injective; simp [octEquiv_cconj]
  map_ip x y := by
    rw [← ip_octEquiv]; simp

theorem coef_eight_eq_univ : coef 8 = Set.univ := Set.eq_univ_of_forall mem_coef_eight

/-! ### Summary -/

/-- The real-linear equivalences of `coef 1, 2, 4, 8` with `ℝ, ℂ, ℍ, 𝕆`. -/
def coefEquivReal : coefSub 1 ≃ₗ[ℝ] ℝ := embReal.equiv.symm
/-- See `coefEquivReal`. -/
def coefEquivComplex : coefSub 2 ≃ₗ[ℝ] ℂ := embComplex.equiv.symm
/-- See `coefEquivReal`. -/
def coefEquivQuat : coefSub 4 ≃ₗ[ℝ] ℍ[ℝ] := embQuat.equiv.symm
/-- See `coefEquivReal`. -/
def coefEquivOct : coefSub 8 ≃ₗ[ℝ] Octonion := embOct.equiv.symm

/-- For `d = 1, 2, 4, 8`, `coef d` is a real subspace of dimension `d` containing the unit
`(1, 0)` and closed under the Cayley–Dickson product and conjugation (paper, Section 2: the
coefficient algebras `ℝ, ℂ, ℍ, 𝕆` inside the pairs of quaternions). -/
theorem subalgebra {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) :
    Module.finrank ℝ (coefSub d) = d ∧ cone ∈ coef d ∧
      (∀ x ∈ coef d, ∀ y ∈ coef d, cmul x y ∈ coef d) ∧ (∀ x ∈ coef d, cconj x ∈ coef d) := by
  have key : ∀ {D : Type} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D]
      [SMulCommClass ℝ D D] [CompositionAlgebra D] (e : CoefEmb D d),
      Module.finrank ℝ D = d → Module.finrank ℝ (coefSub d) = d ∧ cone ∈ coef d ∧
        (∀ x ∈ coef d, ∀ y ∈ coef d, cmul x y ∈ coef d) ∧ (∀ x ∈ coef d, cconj x ∈ coef d) :=
    fun e h => ⟨e.finrank_coefSub.trans h, e.one_mem, fun _ hx _ hy => e.cmul_mem hx hy,
      fun _ hx => e.cconj_mem hx⟩
  rcases hd with rfl | rfl | rfl | rfl
  · exact key embReal Real.finrank_comp
  · exact key embComplex Complex.finrank_comp
  · exact key embQuat Quaternion.finrank_comp
  · exact key embOct Octonion.finrank_comp

/-- The conjugation identity `|a|² (b c) = (b ā)(a c)`, valid in every associative composition
algebra, fails in `Coef`: transported from the octonion witness `a = 1 + e₂`, `b = e₁`,
`c = e₃`. -/
theorem octWitness : ∃ a b c : Coef, csq a • cmul b c ≠ cmul (cmul b (cconj a)) (cmul a c) := by
  refine ⟨octEquiv.symm (1 + Octonion.basisVec 2), octEquiv.symm (Octonion.basisVec 1),
    octEquiv.symm (Octonion.basisVec 3), fun h => ProjectiveFaces.Hurwitz.octWitness ?_⟩
  have h' := congrArg octEquiv h
  simp only [map_smul, octEquiv_cmul, octEquiv_cconj, LinearEquiv.apply_symm_apply] at h'
  rw [← nf_octEquiv, LinearEquiv.apply_symm_apply] at h'
  exact h'

/-- `cmul` is not associative on `Coef`. -/
theorem coef_nonassoc : ∃ a b c : Coef, cmul (cmul a b) c ≠ cmul a (cmul b c) := by
  obtain ⟨a, b, c, h⟩ := Octonion.non_associative
  refine ⟨octEquiv.symm a, octEquiv.symm b, octEquiv.symm c, fun h' => h ?_⟩
  have h'' := congrArg octEquiv h'
  simp only [octEquiv_cmul, LinearEquiv.apply_symm_apply] at h''
  exact h''

end ProjectiveFaces.Scalar
