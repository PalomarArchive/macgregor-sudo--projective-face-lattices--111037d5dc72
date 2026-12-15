module

public import ProjectiveFaces.Rigidity.Patch

/-!
# Rigidity of the second fundamental form (Theorem 7.1)

The statement is identical to that of `ProjectiveFacesTargets.secondForm`. Proof: the
reduction lemma (Lemma 7.4) gives `N = 3d + 2`, smoothness and the spanning property; the moving
quadrics of `Rigidity.patchCover`, built from the chord lemma (Lemma 7.6), cover the extreme
points by patches; the two-centre lemma (Lemma 6.5) then gives the projective equivalence with
the trace-one idempotents of `Herm₃(D)` and the affine isomorphism with `S₃(D)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Rigidity

open ProjectiveFacesTargets ProjectiveFaces.Scalar

/-- **Theorem 7.1.** Let `M` be compact, connected and `C²`. Fix `D` complex, quaternionic or
octonionic (`d = 2, 4, 8`). If at each `p` there are real linear coordinates identifying the
tangent space with `D²` and the first normal space with `Herm₂(D)` so that `II(s, s) = J(s)`
(`SecondFormType`), then `N = 3d + 2`, `M` is projectively equivalent to the trace-one
idempotents of `Herm₃(D)`, and `K` is affinely isomorphic to `S₃(D)`. -/
theorem secondForm {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 8)
    (m : ℕ) (hMc : IsCompact (Set.extremePoints ℝ K))
    (hMconn : IsConnected (Set.extremePoints ℝ K)) (hM : Embedded 2 (Set.extremePoints ℝ K) m)
    (htype : ∀ p ∈ Set.extremePoints ℝ K, SecondFormType (Set.extremePoints ℝ K) p d) :
    N = 3 * d + 2 ∧ ProjEquiv (Set.extremePoints ℝ K) (Idem 3 d) ∧ AffIsoOn K (St 3 d) := by
  rcases hd with rfl | rfl | rfl
  · exact secondForm_of_emb embComplex (by norm_num) K hne hK hcv hfull m hMc hMconn hM htype
  · exact secondForm_of_emb embQuat (by norm_num) K hne hK hcv hfull m hMc hMconn hM htype
  · exact secondForm_of_emb embOct (by norm_num) K hne hK hcv hfull m hMc hMconn hM htype

end ProjectiveFaces.Rigidity
