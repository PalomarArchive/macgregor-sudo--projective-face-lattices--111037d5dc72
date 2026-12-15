module

public import ProjectiveFaces.Variation.Coalesce

/-!
# Dimension bounds for the family of supports

* `dim_add_three_le`: under hypothesis (a), compactness of `E` and `Embedded 1 E e`, at an exposed
  point with `m > 0`, `e + 3 ≤ N`: the tangent space of `E` at a limit of supports with coalescing
  zeros is annihilated by four independent functionals (evaluation at `c`, at `p`, at a second zero,
  and the derivative along the direction of approach).
* `le_dim_add_two`: if every functional vanishing at `c` and at two distinct zeros `p`, `q` of a
  member `g` of `E` is the velocity of a curve in `E`, then `N ≤ e + 2`.
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter Asymptotics ProjectiveFacesTargets ProjectiveFaces.SupportBase
  ProjectiveFaces.SupportData ProjectiveFaces.Graph ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

/-- The constant function one. -/
def oneFun (N : ℕ) : ℝ × U N := (1, 0)

@[simp] theorem affEval_oneFun (x : U N) : affEval (oneFun N) x = 1 := by
  simp [oneFun, affEval]

@[simp] theorem linEval_oneFun (v : U N) : linEval (oneFun N) v = 0 := by
  simp [oneFun, linEval]

theorem linEval_self_pos {v : U N} (hv : v ≠ 0) : 0 < linEval ((0 : ℝ), v) v := by
  simp only [linEval]
  have h : ∑ i, v i * v i ≠ 0 := by
    intro h0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))] at h0
    exact hv (funext fun i => by simpa using h0 i (Finset.mem_univ i))
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (Ne.symm h)

/-- Three functionals with triangular test values are jointly surjective. -/
theorem surj_three {V : Type*} [AddCommGroup V] [Module ℝ V] (L : Fin 3 → V →ₗ[ℝ] ℝ)
    (x₀ x₁ x₂ : V) (h00 : L 0 x₀ = 1) (h10 : L 1 x₀ = 1) (h20 : L 2 x₀ = 1)
    (h01 : L 0 x₁ = 1) (h11 : L 1 x₁ = 0) (h21 : L 2 x₁ = 0)
    (h02 : L 0 x₂ = 1) (h12 : L 1 x₂ = 0) (h22 : L 2 x₂ ≠ 0) :
    Function.Surjective (LinearMap.pi L) := by
  intro y
  obtain ⟨c', hc'⟩ : ∃ c', c' = (y 2 - y 1) / L 2 x₂ := ⟨_, rfl⟩
  refine ⟨(y 0 - y 1 - c') • x₁ + y 1 • x₀ + c' • x₂, funext fun i => ?_⟩
  fin_cases i <;> simp [h00, h10, h20, h01, h11, h21, h02, h12]
  · ring
  · rw [hc']; field_simp; ring

/-- Four functionals with triangular test values are jointly surjective. -/
theorem surj_four {V : Type*} [AddCommGroup V] [Module ℝ V] (L : Fin 4 → V →ₗ[ℝ] ℝ)
    (x₀ x₁ x₂ x₃ : V) (h00 : L 0 x₀ = 1) (h10 : L 1 x₀ = 1) (h20 : L 2 x₀ = 1)
    (h30 : L 3 x₀ = 0) (h01 : L 0 x₁ = 1) (h11 : L 1 x₁ = 0) (h21 : L 2 x₁ = 0)
    (h31 : L 3 x₁ = 0) (h02 : L 0 x₂ = 1) (h12 : L 1 x₂ = 0) (h22 : L 2 x₂ ≠ 0)
    (h32 : L 3 x₂ = 0) (h33 : L 3 x₃ ≠ 0) :
    Function.Surjective (LinearMap.pi L) := by
  intro y
  obtain ⟨d, hd⟩ : ∃ d, d = y 3 / L 3 x₃ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = y 1 - d * L 1 x₃ := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = (y 2 - b - d * L 2 x₃) / L 2 x₂ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = y 0 - b - c' - d * L 0 x₃ := ⟨_, rfl⟩
  refine ⟨a • x₁ + b • x₀ + c' • x₂ + d • x₃, funext fun i => ?_⟩
  fin_cases i <;> simp [h00, h10, h20, h30, h01, h11, h21, h31, h02, h12, h32]
  · rw [ha]; ring
  · rw [hb]; ring
  · rw [hc']; field_simp; ring
  · rw [hd]; field_simp

/-- A positive value at every zero other than `p` of the exposing support. -/
theorem exposing_pos {K : Set (U N)} {c p : U N} {h : ℝ × U N} (hh : IsSupport K c h)
    (hz : zeros K h = {p}) {q : U N} (hq : q ∈ K.extremePoints ℝ) (hqp : q ≠ p) :
    0 < affEval h q := by
  refine lt_of_le_of_ne (hh.1 q (extremePoints_subset hq)) fun h0 => hqp ?_
  have : q ∈ zeros K h := ⟨hq, h0.symm⟩
  rwa [hz] at this

/-- A member of `E` has a zero different from any given point. -/
theorem exists_other_zero {K : Set (U N)} {c : U N} {F : ℝ × U N}
    (hF : F ∈ supportFamily K c) (p : U N) :
    ∃ q ∈ K.extremePoints ℝ, q ≠ p ∧ affEval F q = 0 := by
  obtain ⟨-, -, p₁, hp₁, q₁, hq₁, hne, h1, h2⟩ := hF
  by_cases h : p₁ = p
  · exact ⟨q₁, hq₁, fun h' => hne (h.trans h'.symm), h2⟩
  · exact ⟨p₁, hp₁, h, h1⟩

/-- **Upper bound for the dimension of `E`** (paper, proof of Lemma 6.6: `dim E ≤ N - 3`). -/
theorem dim_add_three_le {m e : ℕ} {K : Set (U N)} {c : U N} (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) {b : ℕ} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)}
    {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W)
    (hm : 0 < m) : e + 3 ≤ N := by
  obtain ⟨hpM, h, hh, hz, -⟩ := hp
  set v : U m := Pi.single ⟨0, hm⟩ 1
  have hv : v ≠ 0 := fun h0 => by
    have := congrFun h0 ⟨0, hm⟩; simp [v] at this
  obtain ⟨F, hF, hFp, τ, x, hτ, hτ0, hx, hP⟩ := coalesce ha hEc hpM hg hv
  obtain ⟨q, hqM, hqp, hFq⟩ := exists_other_zero hF p
  obtain ⟨b', γ, AE, ΩE, WE, hgE⟩ := hE F hF
  set v' : U N := A.symm (v, 0)
  have hv' : v' ≠ 0 := fun h0 => hv (by
    have := congrArg (fun y => (A y).1) h0; simpa [v'] using this)
  set L : Fin 4 → (ℝ × U N) →ₗ[ℝ] ℝ :=
    ![(evalAt c : (ℝ × U N) →ₗ[ℝ] ℝ), (evalAt p : (ℝ × U N) →ₗ[ℝ] ℝ),
      (evalAt q : (ℝ × U N) →ₗ[ℝ] ℝ), (linAt v' : (ℝ × U N) →ₗ[ℝ] ℝ)] with hL
  -- the tangent space at `F` lies in the common kernel
  have hpK : p ∈ K := extremePoints_subset hpM
  have hT : graphTangent AE ≤ LinearMap.ker (LinearMap.pi L) := by
    rintro w hw
    obtain ⟨u, rfl⟩ := (mem_graphTangent AE w).1 hw
    rw [LinearMap.mem_ker]
    funext i
    fin_cases i
    · exact tangent_zero_of_min hgE (evalAt c) (fun y hy => by
        simp [hF.2.1, hy.2.1]) u
    · exact tangent_zero_of_min hgE (evalAt p) (fun y hy => by
        simpa [hFp] using hy.1 p hpK) u
    · exact tangent_zero_of_min hgE (evalAt q) (fun y hy => by
        simpa [hFq] using hy.1 q (extremePoints_subset hqM)) u
    · exact coalesce_tangent hg hpK hτ hτ0 hx hP hgE u
  -- the four functionals are independent
  have hFcrit : linEval F v' = 0 := by
    have hnn : ∀ y ∈ K.extremePoints ℝ, 0 ≤ affEval F y :=
      fun y hy => hF.1 y (extremePoints_subset hy)
    exact (crit_of_support hnn hFp).2 m b A Ω f W hg v
  have hhp : affEval h p = 0 := by
    have : p ∈ zeros K h := by rw [hz]; rfl
    exact this.2
  have hhcrit : linEval h v' = 0 := by
    have hnn : ∀ y ∈ K.extremePoints ℝ, 0 ≤ affEval h y :=
      fun y hy => hh.1 y (extremePoints_subset hy)
    exact (crit_of_support hnn hhp).2 m b A Ω f W hg v
  have hhq := exposing_pos hh hz hqM hqp
  have hsurj : Function.Surjective (LinearMap.pi L) :=
    surj_four L (oneFun N) F h ((0 : ℝ), v') (by simp [hL]) (by simp [hL]) (by simp [hL])
      (by simp [hL]) (by simp [hL, hF.2.1]) (by simp [hL, hFp]) (by simp [hL, hFq])
      (by simp [hL, hFcrit]) (by simp [hL, hh.2.1]) (by simp [hL, hhp])
      (by simp [hL]; exact ne_of_gt hhq) (by simp [hL, hhcrit])
      (by simp [hL]; exact ne_of_gt (linEval_self_pos hv'))
  have h1 := Submodule.finrank_mono hT
  have h2 := finrank_ker_add _ hsurj
  rw [finrank_graphTangent, finrank_coeff] at *
  omega

/-- **Lower bound for the dimension of `E`.** If every functional vanishing at `c` and at two
distinct zeros `p`, `q` of `g ∈ E` is the velocity of a curve in `E` starting at `g`, and some
support `h` vanishes at `p` but not at `q`, then `N ≤ e + 2`. -/
theorem le_dim_add_two {e : ℕ} {K : Set (U N)} {c : U N}
    (hE : Embedded 1 (supportFamily K c) e) {g : ℝ × U N} (hgE : g ∈ supportFamily K c)
    {p q : U N} (hgp : affEval g p = 0) (hgq : affEval g q = 0) {h : ℝ × U N}
    (hhc : affEval h c = 1) (hhp : affEval h p = 0) (hhq : affEval h q ≠ 0)
    (hcurve : ∀ φ : ℝ × U N, affEval φ c = 0 → affEval φ p = 0 → affEval φ q = 0 →
      ∃ ε : ℝ → ℝ × U N, (∀ᶠ t in 𝓝[>] (0 : ℝ), ε t ∈ supportFamily K c) ∧
        Tendsto (fun t => t⁻¹ • (ε t - g)) (𝓝[>] 0) (𝓝 φ)) :
    N ≤ e + 2 := by
  obtain ⟨b', γ, AE, ΩE, WE, hgch⟩ := hE g hgE
  set L : Fin 3 → (ℝ × U N) →ₗ[ℝ] ℝ :=
    ![(evalAt c : (ℝ × U N) →ₗ[ℝ] ℝ), (evalAt p : (ℝ × U N) →ₗ[ℝ] ℝ),
      (evalAt q : (ℝ × U N) →ₗ[ℝ] ℝ)] with hL
  have hT : LinearMap.ker (LinearMap.pi L) ≤ graphTangent AE := by
    intro φ hφ
    have hφ' := congrFun (LinearMap.mem_ker.1 hφ)
    have h0 : affEval φ c = 0 := by simpa [hL] using hφ' 0
    have h1 : affEval φ p = 0 := by simpa [hL] using hφ' 1
    have h2 : affEval φ q = 0 := by simpa [hL] using hφ' 2
    obtain ⟨ε, hε, hlim⟩ := hcurve φ h0 h1 h2
    have h3 := tangent_of_curve hgch hε hlim
    refine (mem_graphTangent AE φ).2 ⟨(AE φ).1, ?_⟩
    rw [← h3]; simp
  have hsurj : Function.Surjective (LinearMap.pi L) :=
    surj_three L (oneFun N) g h (by simp [hL]) (by simp [hL]) (by simp [hL])
      (by simp [hL, hgE.2.1]) (by simp [hL, hgp]) (by simp [hL, hgq])
      (by simp [hL, hhc]) (by simp [hL, hhp]) (by simpa [hL] using hhq)
  have h1 := Submodule.finrank_mono hT
  have h2 := finrank_ker_add _ hsurj
  rw [finrank_graphTangent, finrank_coeff] at *
  omega

end ProjectiveFaces.Variation
