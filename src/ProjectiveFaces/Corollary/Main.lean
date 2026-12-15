module

public import ProjectiveFaces.Rigidity.Main
public import ProjectiveFaces.Pencil.Point
public import ProjectiveFaces.Jet.Pencil

/-!
# Kernel conditions at every point (Corollary 7.2)

Let the extreme points `M` of a compact convex body form a compact connected embedded `C²`
manifold of dimension `m > 2`, and suppose conditions (i) and (ii) of Proposition 6.3 hold at each
point in some local graph, with the kernel dimension `k` allowed to vary. Proposition 6.3
(`Pencil.pencilAtPoint`) gives `m = 2k` at each point, so `k = m/2` is constant and lies in
`{2, 4, 8}`, together with coordinates in which `½ D²f(0)(s, s) = J(s)`. Doubling the normal
coordinate map gives the type hypothesis of Theorem 7.1 (`Rigidity.secondForm`), which yields
`N = 3d + 2`; by Proposition 6.3 again this is condition (iii) in the given graph, and condition
(iii) does not depend on the graph (`Jet.chartIndependent`).

The statement of `pencilEverywhere` is identical to that of
`ProjectiveFacesTargets.pencilEverywhere`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Corollary

open ProjectiveFacesTargets

/-- Proposition 6.3 with normal coordinates doubled: under (i) and (ii) in a `C²` local graph at
`p`, the tangent dimension is `2k`, `k ∈ {1, 2, 4, 8}`, the second fundamental form at `p` has
type `D` with `d = k`, and `N = 3k + 2` exactly when (iii) holds in that graph. -/
theorem typeOfPencil {N m b : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (p : U N)
    (hp : p ∈ Set.extremePoints ℝ K) (f : U m → U b)
    (hf : GraphAt 2 (Set.extremePoints ℝ K) p m b f) (hm : 1 ≤ m) (k : ℕ)
    (hi : CondI f k) (hii : CondII f) :
    m = 2 * k ∧ (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) ∧
      SecondFormType (Set.extremePoints ℝ K) p k ∧ (N = 3 * k + 2 ↔ CondIII f) := by
  obtain ⟨⟨hmk, hk, -, -⟩, ⟨-, hiff⟩, σ, χ, hσ, hσr, hχ, hχr, hJ, -⟩ :=
    Pencil.pencilAtPoint K hne hK hcv hfull p hp f hf hm k hi hii
  refine ⟨hmk, hk, ⟨m, b, f, hf, σ, (2 : ℝ) • χ, hσ, hσr, ?_, ?_, ?_⟩, hiff⟩
  · intro X hX Y hY hXY
    apply hχ hX hY
    simp only [LinearMap.smul_apply] at hXY
    exact smul_right_injective (U b) (two_ne_zero) hXY
  · ext y
    constructor
    · rintro ⟨X, hX, rfl⟩
      have hX' : χ X ∈ (firstNormal f : Set (U b)) := hχr ▸ ⟨X, hX, rfl⟩
      rw [LinearMap.smul_apply]
      exact (firstNormal f).smul_mem 2 hX'
    · intro hy
      have hy' : (1 / 2 : ℝ) • y ∈ (firstNormal f : Set (U b)) := (firstNormal f).smul_mem _ hy
      rw [← hχr] at hy'
      obtain ⟨X, hX, hXy⟩ := hy'
      refine ⟨X, hX, ?_⟩
      rw [LinearMap.smul_apply, hXy, smul_smul]
      norm_num
  · intro s
    rw [LinearMap.smul_apply, hJ, smul_smul]
    norm_num

/-- **Corollary 7.2.** Let `M` be compact, connected and `C²` of dimension `m` greater than two.
Suppose the two kernel conditions (i) and (ii) of Proposition 6.3 hold at each point, in some
local graph and with `k` allowed to vary. Then the map `e ↦ e ∘ B` from the full dual of `H` to
`L` is injective at each point, in every local graph, and there is a single `D` as in Theorem 7.1
with `d = m/2` for which all three conclusions of that theorem hold. -/
theorem pencilEverywhere {N : ℕ} (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (m : ℕ) (hm : 2 < m)
    (hMc : IsCompact (Set.extremePoints ℝ K)) (hMconn : IsConnected (Set.extremePoints ℝ K))
    (hM : Embedded 2 (Set.extremePoints ℝ K) m)
    (hpencil : ∀ p ∈ Set.extremePoints ℝ K, ∃ (b : ℕ) (f : U m → U b),
      GraphAt 2 (Set.extremePoints ℝ K) p m b f ∧ ∃ k : ℕ, CondI f k ∧ CondII f) :
    (∀ p ∈ Set.extremePoints ℝ K, ∀ (m' b : ℕ) (f : U m' → U b),
      GraphAt 2 (Set.extremePoints ℝ K) p m' b f → CondIII f) ∧
    ∃ d : ℕ, (d = 2 ∨ d = 4 ∨ d = 8) ∧ m = 2 * d ∧ N = 3 * d + 2 ∧
      ProjEquiv (Set.extremePoints ℝ K) (Idem 3 d) ∧ AffIsoOn K (St 3 d) := by
  have hm1 : 1 ≤ m := by omega
  -- at every point the kernel dimension is `m / 2` and the type hypothesis holds
  have hpt : ∀ p ∈ Set.extremePoints ℝ K, ∃ (b : ℕ) (f : U m → U b),
      GraphAt 2 (Set.extremePoints ℝ K) p m b f ∧ m = 2 * (m / 2) ∧
      (m / 2 = 1 ∨ m / 2 = 2 ∨ m / 2 = 4 ∨ m / 2 = 8) ∧
      SecondFormType (Set.extremePoints ℝ K) p (m / 2) ∧
      (N = 3 * (m / 2) + 2 ↔ CondIII f) := by
    intro p hp
    obtain ⟨b, f, hf, k, hi, hii⟩ := hpencil p hp
    obtain ⟨hmk, hk, htk, hiff⟩ := typeOfPencil K hne hK hcv hfull p hp f hf hm1 k hi hii
    have hk2 : m / 2 = k := by omega
    rw [hk2]
    exact ⟨b, f, hf, hmk, hk, htk, hiff⟩
  obtain ⟨p₀, hp₀⟩ := hMconn.nonempty
  obtain ⟨-, -, -, hmd, hk₀, -, -⟩ := hpt p₀ hp₀
  have hd : m / 2 = 2 ∨ m / 2 = 4 ∨ m / 2 = 8 := by omega
  have htype : ∀ p ∈ Set.extremePoints ℝ K, SecondFormType (Set.extremePoints ℝ K) p (m / 2) :=
    fun p hp => (hpt p hp).choose_spec.choose_spec.2.2.2.1
  obtain ⟨hN, hPE, hAff⟩ :=
    Rigidity.secondForm K hne hK hcv hfull (m / 2) hd m hMc hMconn hM htype
  refine ⟨?_, m / 2, hd, hmd, hN, hPE, hAff⟩
  intro p hp m' b' f' hf'
  obtain ⟨b, f, hf, -, -, -, hiff⟩ := hpt p hp
  have h3 : CondIII f := hiff.mp hN
  exact (Jet.chartIndependent le_rfl hf hf').2.2.2.2.1.mp h3

end ProjectiveFaces.Corollary
