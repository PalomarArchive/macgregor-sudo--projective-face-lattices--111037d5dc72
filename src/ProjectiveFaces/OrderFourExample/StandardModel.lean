module

public import ProjectiveFaces.OrderFourExample.Projective
public import ProjectiveFaces.Reverse.Main

/-!
# Examples 8.7 and 8.8 for the paper's `S₄(ℝ)` and `S₄(ℂ)`

Every affine copy `K ⊆ ℝ^N` of `S₄(ℝ)` or `S₄(ℂ)` with full affine hull carries density-matrix
coordinates (`Coords`), so all statements of `OrderFour` and `Projective` apply to it. Such copies
exist. The affine dimension is `9` over `ℝ` and `15` over `ℂ`, and the extreme points form a
compact connected embedded smooth submanifold of dimension `3` resp. `6`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets ProjectiveFaces.Herm Set

/-- Density-matrix coordinates on an affine copy of `S₄(ℝ)` with full affine hull. -/
def coordsReal {N : ℕ} {K : Set (U N)} (hfull : affineSpan ℝ K = ⊤) (hK : AffIsoOn K (St 4 1)) :
    Coords ℝ 1 N K :=
  ⟨(nonempty_modelIso hK).some, matReal, Or.inl rfl, re_real, hfull⟩

/-- Density-matrix coordinates on an affine copy of `S₄(ℂ)` with full affine hull. -/
def coordsComplex {N : ℕ} {K : Set (U N)} (hfull : affineSpan ℝ K = ⊤)
    (hK : AffIsoOn K (St 4 2)) : Coords ℂ 2 N K :=
  ⟨(nonempty_modelIso hK).some, matComplex, Or.inr rfl, re_complex, hfull⟩

/-- Affine copies of `S₄(D)` with full affine hull exist, for `d = 1, 2`. -/
theorem copy_exists {d : ℕ} (hd : d = 1 ∨ d = 2) :
    ∃ (N : ℕ) (K : Set (U N)), affineSpan ℝ K = ⊤ ∧ AffIsoOn K (St 4 d) := by
  have h : Allowed 4 d := Or.inl ⟨by norm_num, by rcases hd with h | h <;> simp [h]⟩
  obtain ⟨N, K, -, -, hfull, hiso⟩ :=
    Reverse.exists_fullHull ((idem_nonempty h).mono (idem_subset_st h))
  exact ⟨N, K, hfull, hiso⟩

/-- **Dimensions**: an affine copy of `S₄(ℝ)` has affine dimension `9`, one of `S₄(ℂ)` has `15`. -/
theorem adim_real {N : ℕ} {K : Set (U N)} (hK : AffIsoOn K (St 4 1)) : adim K = 9 :=
  (nonempty_modelIso hK).some.adim_four rfl (Or.inl rfl)

theorem adim_complex {N : ℕ} {K : Set (U N)} (hK : AffIsoOn K (St 4 2)) : adim K = 15 :=
  (nonempty_modelIso hK).some.adim_four rfl (Or.inr rfl)

/-- **The manifold `M`**: the extreme points of an affine copy of `S₄(D)` form a compact connected
embedded smooth submanifold of dimension `3d`. -/
theorem ext_manifold {d N : ℕ} {K : Set (U N)} (hd : d = 1 ∨ d = 2) (hK : AffIsoOn K (St 4 d)) :
    IsCompact (extremePoints ℝ K) ∧ IsConnected (extremePoints ℝ K) ∧
      Embedded ⊤ (extremePoints ℝ K) (3 * d) := by
  have h : Allowed 4 d := Or.inl ⟨by norm_num, by rcases hd with h | h <;> simp [h]⟩
  have I := (nonempty_modelIso hK).some
  obtain ⟨h1, h2⟩ := I.ext_compact_connected h
  exact ⟨h1, h2, by simpa using I.embedded_ext h ⊤ le_top⟩

end ProjectiveFaces.OrderFourExample
