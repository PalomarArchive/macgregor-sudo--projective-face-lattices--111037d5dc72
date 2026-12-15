module

public import ProjectiveFaces.PerturbedVeronese.Poly

/-!
# Example 8.4: disjoint tangent spans and no common support

For `a = (1,0,0)` and `b = (1,t,t)`, `t ≠ 0`, the tangent spaces `T̂_a`, `T̂_b` of the lifted cone
`Ψ` meet only in `0` and together span the six-dimensional space. A nonnegative affine function
vanishing at `Y(a)` and `Y(b/|b|)` gives a nonnegative quartic `G` with minima at `a` and `b`, so
its first directional coefficients vanish there, and `alg_support` makes it zero.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace ProjectiveFaces.PerturbedVeronese

open ProjectiveFacesTargets ProjectiveFaces.PointwiseExamples

theorem rr_ptA : rr ptA = 1 := by simp [rr, ptA]

theorem ptA_ne : ptA ≠ 0 := fun h => by have := congrFun h 0; simp [ptA] at this

theorem yhat_ptA (ε : ℝ) : yhat ε ptA = ymap ε ptA := yhat_unit ε rr_ptA

/-- **No common support.** For `ε ≠ 0`, `t ≠ 0`, an affine function nonnegative on `M_ε` and
vanishing at `Y(a)` and at `Y(b/|b|) = Ŷ(b)` is zero. -/
theorem no_common_support {ε : ℝ} (hε0 : ε ≠ 0) {t : ℝ} (ht : t ≠ 0) (e : ℝ × U 5)
    (hpos : ∀ x ∈ surf ε, 0 ≤ affEval e x) (ha : affEval e (ymap ε ptA) = 0)
    (hb : affEval e (yhat ε (ptB t)) = 0) : e = 0 := by
  obtain ⟨a0, μ⟩ := e
  have hG : ∀ u, 0 ≤ gpoly ε a0 μ u := fun u => by
    rw [gpoly_eq]; exact mul_nonneg (by positivity) (hpos _ (yhat_mem ε u))
  have crit : ∀ w, gpoly ε a0 μ w = 0 → ∀ v, g1 ε a0 μ w v = 0 := by
    intro w hw v
    refine quartic_min (c2 := g2 ε a0 μ w v) (c3 := g3 ε a0 μ w v) (c4 := g4 ε a0 μ v) ?_
    intro τ
    have := hG (w + τ • v)
    rw [gpoly_line, hw] at this
    linarith
  have hA : gpoly ε a0 μ ptA = 0 := by rw [gpoly_eq, yhat_ptA, ha, mul_zero]
  have hB : gpoly ε a0 μ (ptB t) = 0 := by rw [gpoly_eq, hb, mul_zero]
  obtain ⟨h1, h2⟩ := alg_support hε0 ht (crit _ hA) (crit _ hB)
  rw [h1, h2]; rfl

theorem yhat_ptB_ne (ε : ℝ) {t : ℝ} (ht : t ≠ 0) : yhat ε (ptB t) ≠ ymap ε ptA := by
  intro h
  have := congrFun h 0
  simp [yhat, ymap, ptA, ptB, rr] at this
  have hpos : (0 : ℝ) < 1 + t ^ 2 + t ^ 2 := by positivity
  field_simp at this
  have : t ^ 2 = 0 := by linarith
  exact ht (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)

theorem tendsto_ptB (ε : ℝ) : Tendsto (fun t => yhat ε (ptB t)) (𝓝 0) (𝓝 (ymap ε ptA)) := by
  have h0 : ptB 0 = ptA := by funext i; fin_cases i <;> simp [ptB, ptA]
  have hc : Continuous ptB := by
    unfold ptB; refine continuous_pi fun i => ?_; fin_cases i <;> simp <;> fun_prop
  have := ((contDiffAt_yhat ε (n := 0) ptA_ne).continuousAt).tendsto.comp (h0 ▸ hc.tendsto 0)
  rw [yhat_ptA] at this
  exact this

/-! ### The tangent spaces of the lifted cone -/

theorem dpsiL_injective (ε : ℝ) {u : U 3} (hu : u ≠ 0) : Function.Injective (dpsiL ε u) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hr := (rr_pos hu).ne'
  have e0 := congrArg Prod.fst hv
  have e1 := congrFun (congrArg Prod.snd hv) 0
  have e2 := congrFun (congrArg Prod.snd hv) 1
  have e3 := congrFun (congrArg Prod.snd hv) 2
  have e4 := congrFun (congrArg Prod.snd hv) 3
  have e5 := congrFun (congrArg Prod.snd hv) 4
  simp [dpsiL, dot3] at e0 e1 e2 e3 e4 e5
  -- `e1 : u₀v₀ = 0`, `e2 : u₁v₁ = 0`, the trace gives `u₂v₂ = 0`
  have h00 : u 0 * v 0 = 0 := by rcases e1 with h | h <;> simp [h]
  have h11 : u 1 * v 1 = 0 := by rcases e2 with h | h <;> simp [h]
  have h22 : u 2 * v 2 = 0 := by linarith
  have h03 : 4 * u 0 ^ 3 * v 0 = 0 := by
    rw [show 4 * u 0 ^ 3 * v 0 = 4 * u 0 ^ 2 * (u 0 * v 0) by ring, h00, mul_zero]
  have hd : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by linarith
  rw [h03, hd] at e5
  simp at e5
  -- now `uvᵀ + vuᵀ = 0`
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra h; simp only [not_or, not_not] at h
    exact hu (by funext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2])
  have hv0 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    rcases hne with h | h | h
    · have a0 : v 0 = 0 := (mul_eq_zero.mp h00).resolve_left h
      have a1 : v 1 = 0 := by
        have : u 0 * v 1 = 0 := by rw [a0, mul_zero] at e3; linarith
        exact (mul_eq_zero.mp this).resolve_left h
      have a2 : v 2 = 0 := by
        have : u 0 * v 2 = 0 := by rw [a0, mul_zero] at e4; linarith
        exact (mul_eq_zero.mp this).resolve_left h
      exact ⟨a0, a1, a2⟩
    · have a1 : v 1 = 0 := (mul_eq_zero.mp h11).resolve_left h
      have a0 : v 0 = 0 := by
        have : u 1 * v 0 = 0 := by rw [a1, mul_zero] at e3; linarith
        exact (mul_eq_zero.mp this).resolve_left h
      have a2 : v 2 = 0 := by
        have : u 1 * v 2 = 0 := by rw [a1, mul_zero] at e5; linarith
        exact (mul_eq_zero.mp this).resolve_left h
      exact ⟨a0, a1, a2⟩
    · have a2 : v 2 = 0 := (mul_eq_zero.mp h22).resolve_left h
      have a0 : v 0 = 0 := by
        have : u 2 * v 0 = 0 := by rw [a2, mul_zero] at e4; linarith
        exact (mul_eq_zero.mp this).resolve_left h
      have a1 : v 1 = 0 := by
        have : u 2 * v 1 = 0 := by rw [a2, mul_zero] at e5; linarith
        exact (mul_eq_zero.mp this).resolve_left h
      exact ⟨a0, a1, a2⟩
  funext i; fin_cases i <;> simp [hv0.1, hv0.2.1, hv0.2.2]

theorem finrank_range_dpsiL (ε : ℝ) {u : U 3} (hu : u ≠ 0) :
    Module.finrank ℝ (LinearMap.range (dpsiL ε u)) = 3 := by
  rw [LinearMap.finrank_range_of_inj (dpsiL_injective ε hu), Module.finrank_fin_fun]

/-- `T̂_a ∩ T̂_b = 0` (the paper's computation of the entries `22, 33, 11, 12, 13, 23`). -/
theorem tangent_inf (ε : ℝ) (hε0 : ε ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    LinearMap.range (dpsiL ε ptA) ⊓ LinearMap.range (dpsiL ε (ptB t)) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨v, rfl⟩, ⟨v', hv'⟩⟩
  have hb : (0 : ℝ) < 1 + t ^ 2 + t ^ 2 := by positivity
  have e0 := congrArg Prod.fst hv'
  have e1 := congrFun (congrArg Prod.snd hv') 0
  have e2 := congrFun (congrArg Prod.snd hv') 1
  have e3 := congrFun (congrArg Prod.snd hv') 2
  have e4 := congrFun (congrArg Prod.snd hv') 3
  have e5 := congrFun (congrArg Prod.snd hv') 4
  simp [dpsiL, dot3, ptA, ptB, rr] at e0 e1 e2 e3 e4 e5
  have a1 : v' 1 = 0 := by
    rcases e2 with h | h
    · exact absurd h ht
    · exact h
  rw [a1] at e0 e3 e5
  have a0 : v' 0 = v 0 := by linarith
  have a2 : v' 2 = 0 := by
    have : t * v' 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ht
  rw [a0, a2] at e5
  have hv0 : v 0 = 0 := by
    field_simp at e5
    have key : ε * v 0 * (2 * (t ^ 2 + t ^ 2) ^ 2) = 0 := by linear_combination -e5
    have : (2 * (t ^ 2 + t ^ 2) ^ 2) ≠ 0 := by positivity
    rcases mul_eq_zero.mp key with h | h
    · exact (mul_eq_zero.mp h).resolve_left hε0
    · exact absurd h this
  have hv1 : v 1 = 0 := by rw [a0, hv0] at e3; linarith
  have hv2 : v 2 = 0 := by rw [a0, hv0, a2] at e4; linarith
  have : v = 0 := by funext i; fin_cases i <;> simp [hv0, hv1, hv2]
  simp [this]

/-- `T̂_a + T̂_b` is the whole six-dimensional space. -/
theorem tangent_sup (ε : ℝ) (hε0 : ε ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    LinearMap.range (dpsiL ε ptA) ⊔ LinearMap.range (dpsiL ε (ptB t)) = ⊤ := by
  have hB : ptB t ≠ 0 := fun h => by have := congrFun h 0; simp [ptB] at this
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (dpsiL ε ptA))
    (LinearMap.range (dpsiL ε (ptB t)))
  rw [tangent_inf ε hε0 ht, finrank_bot, finrank_range_dpsiL ε ptA_ne,
    finrank_range_dpsiL ε hB] at h
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  omega

end ProjectiveFaces.PerturbedVeronese
