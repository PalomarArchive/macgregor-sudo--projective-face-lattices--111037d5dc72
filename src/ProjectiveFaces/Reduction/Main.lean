module

public import ProjectiveFaces.Canonical
public import ProjectiveFaces.Reduction.Local
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Topology.Connected.Basic

/-!
# The reduction lemma for the second fundamental form (Lemma 7.4)

Under the hypotheses of Theorem 7.1 (`ProjectiveFacesTargets.secondForm`): the extreme points of
a compact convex body `K` with full affine span in `ℝ^N` form a compact connected embedded `C²`
submanifold `M` of dimension `m` whose second fundamental form has type `D` (`d = 2, 4, 8`) on the
first normal space at every point. Then `N = 3d + 2`, `M` is smooth, and every nonempty relatively
open part of `M` affinely spans `ℝ^N`.

The global part is proved here from the local statements of `Reduction.Local`: the local affine
spaces agree where their neighbourhoods meet, hence along the connected set `M`; so `M` lies in
one affine subspace `L` of dimension `3d + 2`. By the Krein–Milman theorem (M. Krein and
D. Milman, *On extreme points of regular convex sets*, Studia Math. 9 (1940); Mathlib's
`closure_convexHull_extremePoints`) `K` is the closed convex hull of `M`, so `K ⊆ L` and
`L = ℝ^N`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Reduction

open ProjectiveFacesTargets _root_.Topology
open scoped ContDiff

/-- Two local affine data at points of `M` agree when the second point lies in the
neighbourhood of the first. -/
theorem localAffine_eq {N : ℕ} {M : Set (U N)} {d : ℕ} {Op Oq : Set (U N)}
    {Lp Lq : AffineSubspace ℝ (U N)} (hOp : IsOpen Op) (hOq : IsOpen Oq)
    (hLp : Module.finrank ℝ Lp.direction = 3 * d + 2)
    (hLq : Module.finrank ℝ Lq.direction = 3 * d + 2)
    (hMLq : M ∩ Oq ⊆ Lq)
    (hsp : ∀ O' : Set (U N), IsOpen O' → (O' ∩ (M ∩ Op)).Nonempty → Lp ≤ affineSpan ℝ (O' ∩ M))
    {q : U N} (hqM : q ∈ M) (hqp : q ∈ Op) (hqq : q ∈ Oq) : Lp = Lq := by
  have hle : Lp ≤ Lq := by
    refine (hsp (Op ∩ Oq) (hOp.inter hOq) ⟨q, ⟨hqp, hqq⟩, hqM, hqp⟩).trans ?_
    refine affineSpan_le.mpr ?_
    rintro x ⟨⟨_, hxq⟩, hxM⟩
    exact hMLq ⟨hxM, hxq⟩
  have hdir : Lp.direction = Lq.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by rw [hLp, hLq])
  have hne : (Lp : Set (U N)).Nonempty := by
    rw [AffineSubspace.nonempty_iff_ne_bot]
    rintro rfl
    rw [AffineSubspace.direction_bot, finrank_bot] at hLp
    omega
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir hne hle

/-- **Lemma 7.4.** Under the hypotheses of Theorem 7.1, `N = 3d + 2`, the extreme set is a smooth
embedded submanifold, and each of its nonempty relatively open subsets affinely spans `ℝ^N`. -/
theorem smoothReduction {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 8)
    (m : ℕ) (hMc : IsCompact (Set.extremePoints ℝ K))
    (hMconn : IsConnected (Set.extremePoints ℝ K)) (hM : Embedded 2 (Set.extremePoints ℝ K) m)
    (htype : ∀ p ∈ Set.extremePoints ℝ K, SecondFormType (Set.extremePoints ℝ K) p d) :
    N = 3 * d + 2 ∧ Embedded ∞ (Set.extremePoints ℝ K) m ∧
      ∀ O : Set (U N), IsOpen O → (O ∩ Set.extremePoints ℝ K).Nonempty →
        affineSpan ℝ (O ∩ Set.extremePoints ℝ K) = ⊤ := by
  set M := Set.extremePoints ℝ K with hMdef
  have hloc : ∀ p ∈ M, LocalAffine M p d := fun p hp => localAffine d hd m hM htype hp
  choose! O hO hpO L hLd hML hsp using hloc
  -- the local affine spaces agree near each point
  have hkey : ∀ p ∈ M, ∀ q ∈ M, q ∈ O p → L p = L q := fun p hp q hq hqp =>
    localAffine_eq (hO p hp) (hO q hq) (hLd p hp) (hLd q hq) (hML q hq) (hsp p hp) hq hqp
      (hpO q hq)
  -- hence along the connected set `M`
  obtain ⟨p₀, hp₀⟩ := hMconn.nonempty
  have hconst : ∀ q ∈ M, L p₀ = L q := by
    intro q hq
    refine hMconn.isPreconnected.induction₂' (fun x y => L x = L y) ?_ ?_ hp₀ hq
    · intro x hx
      have h1 : ∀ᶠ y in nhdsWithin x M, y ∈ O x :=
        mem_nhdsWithin_of_mem_nhds ((hO x hx).mem_nhds (hpO x hx))
      have h2 : ∀ᶠ y in nhdsWithin x M, y ∈ M := self_mem_nhdsWithin
      filter_upwards [h1, h2] with y hy1 hy2
      exact ⟨hkey x hx y hy2 hy1, (hkey x hx y hy2 hy1).symm⟩
    · intro x y z _ _ _ hxy hyz
      exact hxy.trans hyz
  have hML0 : M ⊆ L p₀ := by
    intro q hq
    rw [hconst q hq]
    exact hML q hq ⟨hq, hpO q hq⟩
  -- `K` is the closed convex hull of `M` (Krein–Milman)
  have hKL : K ⊆ L p₀ := by
    rw [← closure_convexHull_extremePoints hK hcv]
    exact closure_minimal (convexHull_min hML0 (L p₀).convex)
      (AffineSubspace.isClosed_of_finiteDimensional _)
  have htop : L p₀ = ⊤ := top_le_iff.mp (hfull ▸ affineSpan_le.mpr hKL)
  have htop' : ∀ q ∈ M, L q = ⊤ := fun q hq => (hconst q hq) ▸ htop
  refine ⟨?_, fun p hp => localSmooth d hd m hM htype hp, ?_⟩
  · have h := hLd p₀ hp₀
    rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun] at h
    exact h
  · rintro W hW ⟨q, hqW, hqM⟩
    have h := hsp q hqM W hW ⟨q, hqW, hqM, hpO q hqM⟩
    rw [htop' q hqM] at h
    exact top_le_iff.mp h

end ProjectiveFaces.Reduction
