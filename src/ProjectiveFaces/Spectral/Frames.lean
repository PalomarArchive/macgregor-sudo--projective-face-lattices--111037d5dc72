module

public import ProjectiveFaces.Spectral.Main
public import ProjectiveFaces.Spectral.AutoOct

/-!
# Jordan automorphisms between frames, for every model

* `diagFrame n`: the diagonal matrix units `Eᵢᵢ` (unit `cone` at `(i, i)`), a Jordan frame of
  every model with `d ≥ 1`;
* `jordanAutomorphism`: in every allowed model, any two Jordan frames are related by a Jordan
  automorphism, which preserves the pairing, the trace-one idempotents, the positive cone and the
  trace-one section;
* `spectralAut`: the paper's form of Lemma 2.7(i): every Hermitian `T` is `g(diag(t))` for a
  Jordan automorphism `g`, that is `T = ∑ tᵢ g(Eᵢᵢ)`.

Reference: J. Faraut and A. Korányi, *Analysis on symmetric cones*, Oxford 1994, Theorem IV.2.5;
I. Yokota, *Exceptional Lie groups*, Proposition 2.8.2.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Spectral

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm

set_option linter.unusedSectionVars false

variable {n d : ℕ}

/-- The diagonal matrix unit `Eᵢᵢ`. -/
def diagUnit (n : ℕ) (i : Fin n) : Mat n := fun a b => if a = i ∧ b = i then cone else 0

theorem diagUnit_mmul (i j : Fin n) :
    mmul (diagUnit n i) (diagUnit n j) = if i = j then diagUnit n i else 0 := by
  funext a b
  by_cases hij : i = j
  · subst hij
    simp only [mmul, diagUnit, ite_true]
    rw [Finset.sum_eq_single i]
    · by_cases ha : a = i <;> by_cases hb : b = i <;>
        simp [ha, hb, cmul_one_left, cmul_zero_left, cmul_zero_right]
    · intro k _ hk; simp [hk, cmul_zero_left, cmul_zero_right]
    · simp
  · simp only [mmul, diagUnit, ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [hij, cmul_zero_right]
    · simp [hk, cmul_zero_left]

theorem diagFrame (hd : 1 ≤ d) : IsFrame n d (diagUnit n) := by
  have hc : cone ∈ coef d := by
    have := smul_cone_mem_coef (d := d) hd 1; rwa [one_smul] at this
  have h0 : (0 : Coef) ∈ coef d := (coefSub d).zero_mem
  refine ⟨fun i => ⟨⟨fun a b => ?_, fun a b => ?_⟩, ?_, ?_⟩, fun i j hij => ?_, ?_⟩
  · unfold diagUnit; split_ifs <;> assumption
  · unfold diagUnit
    by_cases h : a = i ∧ b = i
    · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h, cconj_one]
    · rw [ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), ite_eq_right h, cconj_zero]
  · simp [jprod, diagUnit_mmul, ← two_smul ℝ (diagUnit n i), smul_smul]
  · simp only [htr, diagUnit, and_self]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp
  · simp [jprod, diagUnit_mmul, hij, Ne.symm hij]
  · funext a b
    simp only [Matrix.sum_apply, diagUnit, hone]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right hab]
      exact Finset.sum_eq_zero fun c _ => ite_eq_right fun h => hab (h.1.trans h.2.symm)

/-- **Jordan automorphisms between frames** (Lemma 2.7(i)): in an allowed model, two Jordan
frames are related by a linear automorphism of `Herm n d` preserving the Jordan product and the
trace; it also preserves the pairing, the trace-one idempotents, the positive cone and the
trace-one section. -/
theorem jordanAutomorphism (h : Allowed n d) {P Q : Fin n → Mat n} (hP : IsFrame n d P)
    (hQ : IsFrame n d Q) :
    ∃ g : hermSub n d ≃ₗ[ℝ] hermSub n d, IsJordanAut g ∧
      (∀ i (A : hermSub n d), (A : Mat n) = P i → (g A : Mat n) = Q i) ∧
      (∀ A B : hermSub n d, hinner (g A : Mat n) (g B) = hinner (A : Mat n) B) ∧
      (∀ A : hermSub n d, (g A : Mat n) ∈ Idem n d ↔ (A : Mat n) ∈ Idem n d) ∧
      (∀ A : hermSub n d, (g A : Mat n) ∈ PosCone n d ↔ (A : Mat n) ∈ PosCone n d) ∧
      (∀ A : hermSub n d, (g A : Mat n) ∈ St n d ↔ (A : Mat n) ∈ St n d) := by
  have pkg := allowedPackage h
  obtain ⟨g, hg, hPQ⟩ : ∃ g : hermSub n d ≃ₗ[ℝ] hermSub n d, IsJordanAut g ∧
      ∀ i (A : hermSub n d), (A : Mat n) = P i → (g A : Mat n) = Q i := by
    rcases h with ⟨-, h | h | h⟩ | ⟨rfl, rfl⟩
    · subst h; exact assoc_frame_trans matReal (by omega) hP hQ
    · subst h; exact assoc_frame_trans matComplex (by omega) hP hQ
    · subst h; exact assoc_frame_trans matQuat (by omega) hP hQ
    · exact oct_frame_trans hP hQ
  exact ⟨g, hg, hPQ, hg.hinner_eq pkg, hg.mem_idem_iff pkg, hg.mem_posCone_iff pkg,
    hg.mem_st_iff pkg⟩

/-- **Diagonalization by a Jordan automorphism** (Lemma 2.7(i) as stated): every `T ∈ Herm n d`
of an allowed model is `g(diag(t))` for real `t` and a Jordan automorphism `g`, with every
`g(Eᵢᵢ)` a trace-one idempotent; moreover `T` is positive iff all `tᵢ ≥ 0`. -/
theorem spectralAut (h : Allowed n d) {T : Mat n} (hT : T ∈ Herm n d) :
    ∃ (g : hermSub n d ≃ₗ[ℝ] hermSub n d) (t : Fin n → ℝ) (P : Fin n → Mat n),
      IsJordanAut g ∧ IsFrame n d P ∧
      (∀ i (A : hermSub n d), (A : Mat n) = diagUnit n i → (g A : Mat n) = P i) ∧
      T = ∑ i, t i • P i ∧ (T ∈ PosCone n d ↔ ∀ i, 0 ≤ t i) := by
  have pkg := allowedPackage h
  have hd : 1 ≤ d := by rcases h with ⟨-, h | h | h⟩ | ⟨-, h⟩ <;> omega
  obtain ⟨t, P, hP, rfl⟩ := pkg.spectral T hT
  obtain ⟨g, hg, hPQ, -⟩ := jordanAutomorphism h (diagFrame hd) hP
  exact ⟨g, t, P, hg, hP, hPQ, rfl, pkg.mem_posCone_iff_frame hP rfl⟩

end ProjectiveFaces.Spectral
