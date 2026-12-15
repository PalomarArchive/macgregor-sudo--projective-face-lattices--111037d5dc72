module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrete log-convexity

A sequence `b` with `2 b (k+1) ≤ b k + b (k+2)` lies below its chords: `j b i ≤ (j - i) b 0 + i b j`.
Consequently a nonnegative sequence with `M (k+1) ^ 2 ≤ C M k M (k+2)` (`C ≥ 1`) satisfies
`M i ≤ C ^ (i (j - i) / 2) M 0 ^ (1 - i/j) M j ^ (i/j)`, including when some terms vanish.
-/

@[expose] public section

namespace ProjectiveFaces.Interpolation

/-- A discretely convex finite sequence lies below its chord: if `2 b (k+1) ≤ b k + b (k+2)` whenever
`k + 2 ≤ j`, then `j b i ≤ (j - i) b 0 + i b j` for `i ≤ j`. -/
theorem discrete_convex_chord {b : ℕ → ℝ} {j : ℕ}
    (hb : ∀ k, k + 2 ≤ j → 2 * b (k + 1) ≤ b k + b (k + 2)) {i : ℕ} (hij : i ≤ j) :
    (j : ℝ) * b i ≤ ((j : ℝ) - i) * b 0 + i * b j := by
  -- forward: b i - b 0 ≤ i (b (i+1) - b i)
  have hA : ∀ i, i + 1 ≤ j → b i - b 0 ≤ i * (b (i + 1) - b i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hb n (by omega)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      push_cast
      have h3 : ((n : ℝ) + 1) * (b (n + 1) - b n) ≤ ((n : ℝ) + 1) * (b (n + 1 + 1) - b (n + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hn0
      nlinarith
  -- backward: (k+1) (b (m+1) - b m) ≤ b j - b m when m + k + 1 = j
  have hB : ∀ k m, m + k + 1 = j → ((k : ℝ) + 1) * (b (m + 1) - b m) ≤ b j - b m := by
    intro k
    induction k with
    | zero => intro m hm; subst hm; simp
    | succ k ih =>
      intro m hm
      have h1 := ih (m + 1) (by omega)
      have h2 := hb m (by omega)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have h3 : ((k : ℝ) + 1) * (b (m + 1) - b m) ≤ ((k : ℝ) + 1) * (b (m + 1 + 1) - b (m + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hk0
      push_cast
      nlinarith
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0; simp
  rcases eq_or_lt_of_le hij with hij' | hij'
  · subst hij'; simp
  have hA' := hA i (by omega)
  have hB' := hB (j - i - 1) i (by omega)
  have hcast : ((j - i - 1 : ℕ) : ℝ) + 1 = (j : ℝ) - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hB'
  have hji : (0 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hi : (0 : ℝ) ≤ i := by positivity
  have e1 : ((j : ℝ) - i) * (b i - b 0) ≤ ((j : ℝ) - i) * (i * (b (i + 1) - b i)) :=
    mul_le_mul_of_nonneg_left hA' hji
  have e2 : (i : ℝ) * (((j : ℝ) - i) * (b (i + 1) - b i)) ≤ i * (b j - b i) :=
    mul_le_mul_of_nonneg_left hB' hi
  nlinarith

/-- A vanishing interior term of a sequence with `M (k+1) ^ 2 ≤ C M k M (k+2)` forces every interior
term to vanish. -/
theorem interior_zero {M : ℕ → ℝ} {C : ℝ} {j : ℕ} (hM : ∀ k, 0 ≤ M k)
    (hstep : ∀ k, k + 2 ≤ j → M (k + 1) ^ 2 ≤ C * M k * M (k + 2))
    {k₀ : ℕ} (hk₀1 : 1 ≤ k₀) (hk₀j : k₀ + 1 ≤ j) (hz : M k₀ = 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hij : i + 1 ≤ j) : M i = 0 := by
  have sq0 : ∀ k, M k ^ 2 ≤ 0 → M k = 0 := fun k hk => by nlinarith [hM k, sq_nonneg (M k)]
  -- upward
  have up : ∀ n, k₀ + n + 1 ≤ j → M (k₀ + n) = 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using hz
    | succ n ih =>
      intro hn
      have h0 := ih (by omega)
      have := hstep (k₀ + n - 1 + 1 - 1) (by omega)
      apply sq0
      have e1 : k₀ + n - 1 + 1 - 1 + 1 = k₀ + n := by omega
      have e2 : k₀ + n - 1 + 1 - 1 + 2 = k₀ + (n + 1) := by omega
      have h := hstep (k₀ + n) (by omega)
      rw [show k₀ + n + 1 = k₀ + (n + 1) by omega, h0] at h
      simpa using h
  -- downward
  have down : ∀ n, n + 1 ≤ k₀ → M (k₀ - n) = 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using hz
    | succ n ih =>
      intro hn
      have h0 := ih (by omega)
      apply sq0
      have h := hstep (k₀ - (n + 1) - 1) (by omega)
      rw [show k₀ - (n + 1) - 1 + 1 = k₀ - (n + 1) by omega,
        show k₀ - (n + 1) - 1 + 2 = k₀ - n by omega, h0] at h
      simpa using h
  rcases le_total k₀ i with h | h
  · have := up (i - k₀) (by omega)
    rwa [show k₀ + (i - k₀) = i by omega] at this
  · have := down (k₀ - i) (by omega)
    rwa [show k₀ - (k₀ - i) = i by omega] at this

/-- Discrete log-convexity with a constant. If `M ≥ 0`, `C ≥ 1` and `M (k+1) ^ 2 ≤ C M k M (k+2)` for
`k + 2 ≤ j`, then `M i ≤ C ^ (i (j - i) / 2) M 0 ^ (1 - i/j) M j ^ (i/j)` for every `i ≤ j`. Zero terms
are allowed. -/
theorem logConvex_of_step {M : ℕ → ℝ} {C : ℝ} {j : ℕ} (hC : 1 ≤ C) (hM : ∀ k, 0 ≤ M k)
    (hstep : ∀ k, k + 2 ≤ j → M (k + 1) ^ 2 ≤ C * M k * M (k + 2)) {i : ℕ} (hij : i ≤ j) :
    M i ≤ C ^ ((i : ℝ) * ((j : ℝ) - i) / 2) * M 0 ^ (1 - (i : ℝ) / j) * M j ^ ((i : ℝ) / j) := by
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0; simp
  rcases eq_or_lt_of_le hij with hij' | hij'
  · subst hij'
    have hj : (i : ℝ) ≠ 0 := by positivity
    simp [div_self hj]
  have hC0 : 0 < C := by linarith
  have hRHS : 0 ≤ C ^ ((i : ℝ) * ((j : ℝ) - i) / 2) * M 0 ^ (1 - (i : ℝ) / j) *
      M j ^ ((i : ℝ) / j) := by
    have := hM 0; have := hM j; positivity
  by_cases hpos : ∀ k, 1 ≤ k → k + 1 ≤ j → 0 < M k
  swap
  · push Not at hpos
    obtain ⟨k₀, hk1, hkj, hk⟩ := hpos
    have hz : M k₀ = 0 := le_antisymm hk (hM k₀)
    rw [interior_zero hM hstep hk1 hkj hz (by omega) (by omega)]
    exact hRHS
  -- all interior terms positive; so are the endpoints
  have hM0 : 0 < M 0 := by
    have h := hstep 0 (by omega)
    have h1 := hpos 1 le_rfl (by omega)
    rcases (hM 0).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at h; nlinarith [pow_pos h1 2]
  have hMj : 0 < M j := by
    have h := hstep (j - 2) (by omega)
    rw [show j - 2 + 1 = j - 1 by omega, show j - 2 + 2 = j by omega] at h
    have h1 := hpos (j - 1) (by omega) (by omega)
    rcases (hM j).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at h; nlinarith [pow_pos h1 2]
  have hall : ∀ k, k ≤ j → 0 < M k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; exact hM0
    rcases eq_or_lt_of_le hk with h1 | h1
    · subst h1; exact hMj
    exact hpos k h0 (by omega)
  -- logarithms
  set c := Real.log C with hc
  let b : ℕ → ℝ := fun k => Real.log (M k) + c / 2 * (k : ℝ) ^ 2
  have hb : ∀ k, k + 2 ≤ j → 2 * b (k + 1) ≤ b k + b (k + 2) := by
    intro k hk
    have h := hstep k hk
    have p0 := hall k (by omega)
    have p1 := hall (k + 1) (by omega)
    have p2 := hall (k + 2) hk
    have hl : Real.log (M (k + 1) ^ 2) ≤ Real.log (C * M k * M (k + 2)) :=
      Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (by positivity) p2.ne', Real.log_mul hC0.ne' p0.ne'] at hl
    push_cast at hl
    rw [← hc] at hl
    simp only [b]; push_cast
    nlinarith
  have hch := discrete_convex_chord hb hij
  simp only [b] at hch
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hlog : Real.log (M i) ≤ c * ((i : ℝ) * ((j : ℝ) - i) / 2) +
      Real.log (M 0) * (1 - (i : ℝ) / j) + Real.log (M j) * ((i : ℝ) / j) := by
    have key : (j : ℝ) * Real.log (M i) ≤ (j : ℝ) * (c * ((i : ℝ) * ((j : ℝ) - i) / 2) +
        Real.log (M 0) * (1 - (i : ℝ) / j) + Real.log (M j) * ((i : ℝ) / j)) := by
      have e : (j : ℝ) * (c * ((i : ℝ) * ((j : ℝ) - i) / 2) +
          Real.log (M 0) * (1 - (i : ℝ) / j) + Real.log (M j) * ((i : ℝ) / j)) =
          c * (j * ((i : ℝ) * ((j : ℝ) - i) / 2)) + ((j : ℝ) - i) * Real.log (M 0) +
            i * Real.log (M j) := by field_simp
      rw [e]; push_cast at hch; nlinarith
    exact le_of_mul_le_mul_left key hjpos
  have hMi := hall i hij
  calc M i = Real.exp (Real.log (M i)) := (Real.exp_log hMi).symm
    _ ≤ Real.exp (c * ((i : ℝ) * ((j : ℝ) - i) / 2) +
      Real.log (M 0) * (1 - (i : ℝ) / j) + Real.log (M j) * ((i : ℝ) / j)) := Real.exp_le_exp.2 hlog
    _ = _ := by
      rw [Real.rpow_def_of_pos hC0, Real.rpow_def_of_pos hM0, Real.rpow_def_of_pos hMj,
        ← Real.exp_add, ← Real.exp_add]

end ProjectiveFaces.Interpolation
