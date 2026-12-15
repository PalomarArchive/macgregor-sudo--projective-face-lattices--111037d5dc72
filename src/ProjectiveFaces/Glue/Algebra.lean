module

public import ProjectiveFaces.Minors
public import ProjectiveFaces.PlaneMap

/-!
# Gluing the entries of the triangles along a common side

Algebraic core of the proof of Theorem 5.2 (higher projective dimension). Consider index spaces
`X_s`, `s < m`, of a common real dimension `d`, positive definite quadratic forms `Q_s` on them and
bilinear maps `B_{st} : X_s × X_t → D` (`s < t`) with values in the coefficient algebra `coef d`.
Form, for every family `u = (u_s)`, the Hermitian array `M(u)` with diagonal `Q_s(u_s)` and entries
`B_{st}(u_s, u_t)` above the diagonal (`mkMat`). If every `M(u)` satisfies the minor identities of
Lemma 2.7 and `m ≥ 3`, then (`overlap`) there are linear isometries `y_s : X_s → D` onto `coef d`
with `B_{st}(x, x') = y_s(x) · conj (y_t(x'))`, and (`Scalar.octWitness`) `D` is not the octonions.

This is the paragraph of the proof of Theorem 5.2 that fixes `u` with `Q₁(u) = 1`, sets
`y_i = conj B_{1i}(u, ·)`, uses every index as a pivot and finally evaluates the pivot identity
`|α|²(βγ) = (βᾱ)(αγ)`, which fails for the octonions.

References: the paper's proof of Theorem 5.2; J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. 39
(2002), §2.2, for the loss of associativity from the quaternions to the octonions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Glue

open Module
open ProjectiveFacesTargets (Coef Mat cmul cconj coef)
open ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Minors

set_option linter.unusedSectionVars false

/-- The Hermitian array with real diagonal `c` and the entries `z s t` above the diagonal (the
entries below are their conjugates). -/
def mkMat {m : ℕ} (c : Fin m → ℝ) (z : Fin m → Fin m → Coef) : Mat m :=
  fun s t => if s < t then z s t else if t < s then cconj (z t s) else c s • cone

theorem mkMat_diag {m : ℕ} (c : Fin m → ℝ) (z : Fin m → Fin m → Coef) (s : Fin m) :
    mkMat c z s s = c s • cone := by simp [mkMat]

theorem mkMat_lt {m : ℕ} (c : Fin m → ℝ) (z : Fin m → Fin m → Coef) {s t : Fin m}
    (h : s < t) : mkMat c z s t = z s t := by simp [mkMat, h]

theorem mkMat_gt {m : ℕ} (c : Fin m → ℝ) (z : Fin m → Fin m → Coef) {s t : Fin m}
    (h : t < s) : mkMat c z s t = cconj (z t s) := by
  simp [mkMat, h, not_lt.2 h.le]

theorem re_smul_cone (r : ℝ) : (r • cone).1.re = r := by simp [cone]

theorem csq_cone : csq cone = 1 := by
  have h := (cmul_cconj_self cone).1
  rw [cconj_one, cmul_one_left] at h
  have := congrArg (fun z : Coef => z.1.re) h
  simpa [cone] using this.symm

/-- A linear map into the coefficients with squared norm a positive definite form, on a space of
dimension `d`, with values in `coef d`, is injective with range `coef d`. -/
theorem range_eq_of_csq {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] {d : ℕ}
    (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) (hM : finrank ℝ M = d) (L : M →ₗ[ℝ] Coef)
    (Q : QuadraticForm ℝ M) (hQ : Q.PosDef) (hL : ∀ x, csq (L x) = Q x)
    (hval : ∀ x, L x ∈ coef d) : Function.Injective L ∧ Set.range L = coef d := by
  have hinj := ProjectiveFaces.PlaneMap.injective_of_csq L Q hQ hL
  refine ⟨hinj, ?_⟩
  have hle : LinearMap.range L ≤ coefSub d := by
    rintro _ ⟨x, rfl⟩; exact hval x
  have heq : LinearMap.range L = coefSub d := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [LinearMap.finrank_range_of_inj hinj, hM, (subalgebra hd).1]
  ext z
  constructor
  · rintro ⟨x, rfl⟩; exact hval x
  · intro hz
    have : z ∈ LinearMap.range L := heq ▸ (show z ∈ coefSub d from hz)
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, rfl⟩

section Core

variable {m d : ℕ} {X : Fin m → Type*} [∀ s, AddCommGroup (X s)] [∀ s, Module ℝ (X s)]

/-- The entry in position `(i, j)` (`i ≠ j`) of the array `M(u)`, read from the two components. -/
def ent (B : ∀ s t, X s →ₗ[ℝ] X t →ₗ[ℝ] Coef) (i j : Fin m) (x : X i) (x' : X j) : Coef :=
  if i < j then B i j x x' else cconj (B j i x' x)

theorem mkMat_ne (Q : ∀ s, QuadraticForm ℝ (X s)) (B : ∀ s t, X s →ₗ[ℝ] X t →ₗ[ℝ] Coef)
    (u : ∀ s, X s) {i j : Fin m} (hij : i ≠ j) :
    mkMat (fun s => Q s (u s)) (fun s t => B s t (u s) (u t)) i j = ent B i j (u i) (u j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp [mkMat_lt _ _ h, ent, h]
  · simp [mkMat_gt _ _ h, ent, not_lt.2 h.le]

variable [DecidableEq (Fin m)]

/-- The family with the three prescribed components and zero elsewhere. -/
def upd3 (i j k : Fin m) (x : X i) (x' : X j) (x'' : X k) : ∀ s, X s :=
  Function.update (Function.update (Function.update (0 : ∀ s, X s) i x) j x') k x''

theorem upd3_i {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (x : X i) (x' : X j) (x'' : X k) :
    upd3 i j k x x' x'' i = x := by
  simp [upd3, Function.update_of_ne hij, Function.update_of_ne hik]

theorem upd3_j {i j k : Fin m} (hjk : j ≠ k) (x : X i) (x' : X j) (x'' : X k) :
    upd3 i j k x x' x'' j = x' := by
  simp [upd3, Function.update_of_ne hjk]

theorem upd3_k {i j k : Fin m} (x : X i) (x' : X j) (x'' : X k) :
    upd3 i j k x x' x'' k = x'' := by
  simp [upd3]

variable (Q : ∀ s, QuadraticForm ℝ (X s)) (B : ∀ s t, X s →ₗ[ℝ] X t →ₗ[ℝ] Coef)
  (hM : ∀ u : ∀ s, X s, MinorEqs (mkMat (fun s => Q s (u s)) (fun s t => B s t (u s) (u t))))

include hM in
/-- The norm identity `Q_i(x) Q_j(x') = |B_{ij}(x, x')|²`. -/
theorem norm_ent {i j : Fin m} (hij : i ≠ j) (x : X i) (x' : X j) :
    Q i x * Q j x' = csq (ent B i j x x') := by
  set u := upd3 i j j x x' x'
  have h := (hM u).1 i j
  rw [mkMat_diag, mkMat_diag, re_smul_cone, re_smul_cone, mkMat_ne Q B u hij] at h
  have hui : u i = x := by
    simp only [u, upd3]; rw [Function.update_of_ne hij, Function.update_of_ne hij]; simp
  have huj : u j = x' := by simp [u, upd3]
  rw [hui, huj] at h
  exact h

include hM in
/-- The pivot identity `Q_k(x'') E_{ij}(x, x') = E_{ik}(x, x'') E_{kj}(x'', x')`. -/
theorem pivot_ent {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : X i) (x' : X j)
    (x'' : X k) :
    Q k x'' • ent B i j x x' = cmul (ent B i k x x'') (ent B k j x'' x') := by
  set u := upd3 i j k x x' x''
  have h := (hM u).2 i j k
  rw [mkMat_diag, re_smul_cone, mkMat_ne Q B u hij, mkMat_ne Q B u hik,
    mkMat_ne Q B u (Ne.symm hjk)] at h
  rw [show u i = x from upd3_i hij hik x x' x'', show u j = x' from upd3_j hjk x x' x'',
    show u k = x'' from upd3_k x x' x''] at h
  exact h

end Core

/-- **Gluing along the common sides, and no octonions** (proof of Theorem 5.2). Let `m ≥ 3`,
`d ∈ {1, 2, 4, 8}`, `X_s` (`s < m`) real spaces of dimension `d` with positive definite quadratic
forms `Q_s`, and `B_{st}` bilinear with values in `coef d`. If for every family `u` the array
`M(u)` with diagonal `Q_s(u_s)` and upper entries `B_{st}(u_s, u_t)` satisfies the minor identities
of Lemma 2.7, then `d ≠ 8` and there are linear maps `y_s : X_s → Coef`, injective onto `coef d`,
with `|y_s(x)|² = Q_s(x)` and `B_{st}(x, x') = y_s(x) · conj (y_t(x'))` for `s < t`. -/
theorem overlap {m d : ℕ} (hm : 3 ≤ m) (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8)
    {X : Fin m → Type*} [∀ s, AddCommGroup (X s)] [∀ s, Module ℝ (X s)]
    [∀ s, FiniteDimensional ℝ (X s)] (hX : ∀ s, finrank ℝ (X s) = d)
    (Q : ∀ s, QuadraticForm ℝ (X s)) (hQ : ∀ s, (Q s).PosDef)
    (B : ∀ s t, X s →ₗ[ℝ] X t →ₗ[ℝ] Coef) (hB : ∀ s t x x', B s t x x' ∈ coef d)
    (hM : ∀ u : ∀ s, X s, MinorEqs (mkMat (fun s => Q s (u s)) (fun s t => B s t (u s) (u t)))) :
    d ≠ 8 ∧ ∃ y : ∀ s, X s →ₗ[ℝ] Coef,
      (∀ s, Function.Injective (y s) ∧ Set.range (y s) = coef d) ∧
      (∀ s x, csq (y s x) = Q s x) ∧
      ∀ s t, s < t → ∀ x x', B s t x x' = cmul (y s x) (cconj (y t x')) := by
  classical
  have i0 : (0 : ℕ) < m := by omega
  have i1 : (1 : ℕ) < m := by omega
  have i2 : (2 : ℕ) < m := by omega
  set o : Fin m := ⟨0, i0⟩
  set l : Fin m := ⟨1, i1⟩
  set w : Fin m := ⟨2, i2⟩
  have hol : o ≠ l := by simp [o, l, Fin.ext_iff]
  have how : o ≠ w := by simp [o, w, Fin.ext_iff]
  have hlw : l ≠ w := by simp [l, w, Fin.ext_iff]
  have hpos : ∀ s, 0 < finrank ℝ (X s) := fun s => by rw [hX s]; rcases hd with h | h | h | h <;> omega
  -- a unit vector of `Q₀`
  have : Nontrivial (X o) := Module.nontrivial_of_finrank_pos (hpos o)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X o)
  · obtain ⟨u₀, hu₀⟩ := ProjectiveFaces.PlaneMap.exists_unit (Q o) (hQ o) hv₀
    -- the provisional coordinates `conj B_{0s}(u₀, ·)`
    set yR : ∀ s, X s →ₗ[ℝ] Coef := fun s => cconjL ∘ₗ B o s u₀ with hyR
    have yR_apply : ∀ s x, yR s x = cconj (B o s u₀ x) := fun s x => rfl
    have hent0 : ∀ s, o < s → ∀ x, ent B s o x u₀ = yR s x := by
      intro s hs x; simp [ent, not_lt.2 hs.le, yR_apply]
    have hent0' : ∀ s, o < s → ∀ x, ent B o s u₀ x = cconj (yR s x) := by
      intro s hs x; simp [ent, hs, yR_apply, cconj_cconj]
    have hos : ∀ s, s ≠ o → o < s := fun s hs =>
      Fin.lt_def.2 (Nat.pos_of_ne_zero (fun h => hs (Fin.ext h)))
    have csqR : ∀ s, s ≠ o → ∀ x, csq (yR s x) = Q s x := by
      intro s hs x
      have h := norm_ent Q B hM hs.symm u₀ x
      rw [hu₀, one_mul, hent0' s (hos s hs), csq_cconj] at h
      exact h.symm
    have valR : ∀ s x, yR s x ∈ coef d := fun s x => cconj_mem_coef (hB o s u₀ x)
    have rangeR : ∀ s, s ≠ o → Function.Injective (yR s) ∧ Set.range (yR s) = coef d :=
      fun s hs => range_eq_of_csq hd (hX s) (yR s) (Q s) (hQ s) (csqR s hs) (valR s)
    -- off the index `o`, every entry is `yR_i · conj yR_j`
    have hoff : ∀ i j, i ≠ o → j ≠ o → i ≠ j → ∀ x x',
        ent B i j x x' = cmul (yR i x) (cconj (yR j x')) := by
      intro i j hi hj hij x x'
      have h := pivot_ent Q B hM hij hi hj x x' u₀
      rw [hu₀, one_smul, hent0 i (hos i hi), hent0' j (hos j hj)] at h
      exact h
    -- unit preimages `x_s⁰` with `yR_s(x_s⁰) = 1`
    have hex : ∀ s, ∃ x : X s, s ≠ o → yR s x = cone := by
      intro s
      by_cases hs : s = o
      · exact ⟨0, fun h => absurd hs h⟩
      · have : cone ∈ Set.range (yR s) := by rw [(rangeR s hs).2]; exact (subalgebra hd).2.1
        obtain ⟨x, hx⟩ := this
        exact ⟨x, fun _ => hx⟩
    choose x0 hx0 using hex
    -- the common value `y_o = B_{o i}(·, x_i⁰)`
    have hpiv : ∀ i j, i ≠ o → j ≠ o → i ≠ j → ∀ (x : X o) (x' : X j),
        B o j x x' = cmul (B o i x (x0 i)) (cconj (yR j x')) := by
      intro i j hi hj hij x x'
      have h := pivot_ent Q B hM (Ne.symm hj) (Ne.symm hi) (Ne.symm hij) x x' (x0 i)
      rw [hoff i j hi hj hij, hx0 i hi, cmul_one_left, ← csqR i hi, hx0 i hi] at h
      have hc : csq cone = 1 := csq_cone
      rw [hc, one_smul] at h
      simp only [ent, hos j hj, hos i hi, ↓reduceIte] at h
      exact h
    have hcommon : ∀ i, i ≠ o → ∀ x : X o, B o i x (x0 i) = B o l x (x0 l) := by
      intro i hi x
      by_cases hil : i = l
      · subst hil; rfl
      · have h := hpiv l i (Ne.symm hol) hi (Ne.symm hil) x (x0 i)
        rw [hx0 i hi, cconj_one, cmul_one_right] at h
        exact h
    set y : ∀ s, X s →ₗ[ℝ] Coef := fun s => if s = o then (B s l).flip (x0 l) else yR s with hy
    have y_o : ∀ x : X o, y o x = B o l x (x0 l) := fun x => by simp [hy]
    have y_ne : ∀ s, s ≠ o → ∀ x, y s x = yR s x := fun s hs x => by simp [hy, hs]
    have hBo : ∀ j, j ≠ o → ∀ (x : X o) (x' : X j), B o j x x' = cmul (y o x) (cconj (y j x')) := by
      intro j hj x x'
      obtain ⟨i, hi, hij⟩ : ∃ i, i ≠ o ∧ i ≠ j := by
        by_cases hjl : j = l
        · exact ⟨w, Ne.symm how, by rw [hjl]; exact Ne.symm hlw⟩
        · exact ⟨l, Ne.symm hol, Ne.symm hjl⟩
      rw [hpiv i j hi hj hij, hcommon i hi, y_o, y_ne j hj]
    have csq_o : ∀ x, csq (y o x) = Q o x := by
      intro x
      have h := norm_ent Q B hM hol x (x0 l)
      rw [← csqR l (Ne.symm hol), hx0 l (Ne.symm hol)] at h
      have hc : csq cone = 1 := csq_cone
      rw [hc, mul_one] at h
      rw [y_o, h]; simp [ent, show o < l from hos l (Ne.symm hol)]
    have csqY : ∀ s x, csq (y s x) = Q s x := by
      intro s x
      by_cases hs : s = o
      · subst hs; exact csq_o x
      · rw [y_ne s hs]; exact csqR s hs x
    have valY : ∀ s x, y s x ∈ coef d := by
      intro s x
      by_cases hs : s = o
      · subst hs; rw [y_o]; exact hB _ _ _ _
      · rw [y_ne s hs]; exact valR s x
    have hrange : ∀ s, Function.Injective (y s) ∧ Set.range (y s) = coef d :=
      fun s => range_eq_of_csq hd (hX s) (y s) (Q s) (hQ s) (csqY s) (valY s)
    have hBall : ∀ s t, s < t → ∀ x x', B s t x x' = cmul (y s x) (cconj (y t x')) := by
      intro s t hst x x'
      by_cases hs : s = o
      · subst hs; exact hBo t (ne_of_gt hst) x x'
      · have ht : t ≠ o := fun h => by
          rw [h] at hst; exact absurd (Fin.lt_def.1 hst) (by simp [o])
        have h := hoff s t hs ht (ne_of_lt hst) x x'
        simp only [ent, hst, ↓reduceIte] at h
        rw [h, y_ne s hs, y_ne t ht]
    refine ⟨?_, y, hrange, csqY, hBall⟩
    -- the pivot identity at `o` excludes the octonions
    rintro rfl
    obtain ⟨α, β, γ, hne⟩ := octWitness
    have hall : ∀ s (z : Coef), ∃ x, y s x = z := fun s z => by
      have : z ∈ Set.range (y s) := by rw [(hrange s).2]; exact mem_coef_eight z
      exact this
    obtain ⟨x, hxα⟩ := hall o α
    obtain ⟨x', hxβ⟩ := hall l β
    obtain ⟨x'', hxγ⟩ := hall w (cconj γ)
    apply hne
    have h := pivot_ent Q B hM hlw (Ne.symm hol) (Ne.symm how) x' x'' x
    have hlw' : l < w := by simp [l, w, Fin.lt_def]
    have hol' : o < l := hos l (Ne.symm hol)
    have how' : o < w := hos w (Ne.symm how)
    simp only [ent, hlw', how', not_lt.2 hol'.le, ↓reduceIte] at h
    rw [hBall l w hlw', hBall o l hol', hBall o w how', ← csqY, hxα, hxβ, hxγ,
      cconj_cconj, cconj_cmul, cconj_cconj] at h
    exact h

end ProjectiveFaces.Glue
