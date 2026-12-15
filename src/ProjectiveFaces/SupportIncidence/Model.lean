module

public import ProjectiveFaces.SupportIncidence.Forward
public import ProjectiveFaces.Reverse

/-!
# The order-three models satisfy both conditions

Let `K ⊆ ℝ^N` (full affine hull) be an affine copy of `S₃(D)` and `c` an interior point. The
members of `E` are the functions `x ↦ ⟨f x, R⟩ / ⟨f c, R⟩` for trace-one idempotents `R`, whose
zeros in `M` are the images of the idempotents orthogonal to `R`. Two distinct idempotents have
exactly one trace-one idempotent orthogonal to both (`ModelFaces.join`), which gives condition (ii);
condition (i) is `Reverse.Pres.shared`. Moreover `M` has no isolated points, since it is connected
and has two distinct points.

This is the third paragraph of the proof of the paper's proposition on pairwise intersections of
zero sets, made explicit for the models.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.SupportIncidence

open Set ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.ModelFaces ProjectiveFaces.SupportBase

variable {N d : ℕ}

/-- `M` has no isolated points: every point of `M` is a limit of other points of `M`. -/
def NoIsolatedPoints (M : Set (U N)) : Prop :=
  ∀ p ∈ M, ∀ ε > 0, ∃ q ∈ M, q ≠ p ∧ dist q p < ε

/-- Condition (i) for an affine copy of `S₃(D)`. -/
theorem model_shared (h : Allowed 3 d) {K : Set (U N)} (hfull : affineSpan ℝ K = ⊤)
    (hK : AffIsoOn K (St 3 d)) {c : U N} (hc : c ∈ interior K) : SharedZeros K c := by
  obtain ⟨Pf⟩ := Reverse.nonempty_pres hK
  exact fun p hp q hq hpq => Pf.shared h hfull hc hp hq hpq

/-- Condition (ii) for an affine copy of `S₃(D)`. -/
theorem model_oneCommonZero (h : Allowed 3 d) {K : Set (U N)} (hfull : affineSpan ℝ K = ⊤)
    (hK : AffIsoOn K (St 3 d)) {c : U N} (hc : c ∈ interior K) : OneCommonZero K c := by
  obtain ⟨Pf⟩ := Reverse.nonempty_pres hK
  have pkg := allowedPackage h
  have hext := Pf.ext_eq h hfull
  have hz : ∀ R ∈ Idem 3 d, ∀ x, x ∈ zeros K (Pf.Ψ c R) ↔
      ∃ P ∈ Idem 3 d, x = Pf.g P ∧ hinner P R = 0 := by
    intro R hR x
    have hden := Pf.den_pos h hc hR
    rw [mem_zeros, hext]
    constructor
    · rintro ⟨⟨P, hP, rfl⟩, h0⟩
      refine ⟨P, hP, rfl, ?_⟩
      rw [Pf.affEval_Ψ, Pf.hfg P (pkg.idem_subset_st hP)] at h0
      rcases div_eq_zero_iff.1 h0 with h0 | h0
      · exact h0
      · exact absurd h0 hden.ne'
    · rintro ⟨P, hP, rfl, h0⟩
      refine ⟨⟨P, hP, rfl⟩, ?_⟩
      rw [Pf.affEval_Ψ, Pf.hfg P (pkg.idem_subset_st hP), h0, zero_div]
  intro e he f hf hef
  rw [Pf.family_eq h hfull hc] at he hf
  obtain ⟨R, hR, rfl⟩ := he
  obtain ⟨R', hR', rfl⟩ := hf
  have hRR : R ≠ R' := fun hh => hef (hh ▸ rfl)
  obtain ⟨S, hS, hSR, hSR', huniq⟩ := join h hR hR' hRR
  refine ⟨Pf.g S, ⟨(hz R hR _).2 ⟨S, hS, rfl, hSR⟩, (hz R' hR' _).2 ⟨S, hS, rfl, hSR'⟩⟩, ?_⟩
  rintro x ⟨hx1, hx2⟩
  obtain ⟨P, hP, rfl, hP0⟩ := (hz R hR x).1 hx1
  obtain ⟨P', hP', hPP', hP'0⟩ := (hz R' hR' _).1 hx2
  have hPe : P = P' := by
    have := congrArg Pf.f hPP'
    rwa [Pf.hfg P (pkg.idem_subset_st hP), Pf.hfg P' (pkg.idem_subset_st hP')] at this
  subst hPe
  rw [huniq P hP hP0 hP'0]

/-- A preconnected set with two distinct points has no isolated points. -/
theorem noIsolated_of_preconnected {M : Set (U N)} (hM : IsPreconnected M)
    (h2 : ∃ p ∈ M, ∃ q ∈ M, p ≠ q) : NoIsolatedPoints M := by
  intro p hp ε hε
  by_contra hcon
  push Not at hcon
  -- `ball p ε` and the complement of `closedBall p (ε / 2)` separate `M`
  have hcov : M ⊆ Metric.ball p ε ∪ (Metric.closedBall p (ε / 2))ᶜ := by
    intro x hx
    by_cases hxp : x = p
    · left; rw [hxp]; exact Metric.mem_ball_self hε
    · right
      have := hcon x hx hxp
      rw [mem_compl_iff, Metric.mem_closedBall, not_le]
      linarith
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ M, q ≠ p := by
    by_cases hap : a = p
    · exact ⟨b, hb, fun e => hab (hap.trans e.symm)⟩
    · exact ⟨a, ha, hap⟩
  obtain ⟨x, hxM, hx1, hx2⟩ := hM _ _ Metric.isOpen_ball
    Metric.isClosed_closedBall.isOpen_compl hcov ⟨p, hp, Metric.mem_ball_self hε⟩
    ⟨q, hq, by
      have := hcon q hq hqp
      rw [mem_compl_iff, Metric.mem_closedBall, not_le]
      linarith⟩
  by_cases hxp : x = p
  · apply hx2
    rw [hxp]
    exact Metric.mem_closedBall_self (by linarith)
  · have := hcon x hxM hxp
    rw [Metric.mem_ball] at hx1
    linarith

/-- The extreme points of an affine copy of `S₃(D)` have no isolated points. -/
theorem model_noIsolated (h : Allowed 3 d) {K : Set (U N)} (hfull : affineSpan ℝ K = ⊤)
    (hK : AffIsoOn K (St 3 d)) : NoIsolatedPoints (K.extremePoints ℝ) := by
  obtain ⟨Pf⟩ := Reverse.nonempty_pres hK
  have pkg := allowedPackage h
  refine noIsolated_of_preconnected (Pf.ext_compact_connected h hfull).2.isPreconnected ?_
  have hE : diagUnit 3 0 ∈ Idem 3 d := (diagFrame (ProjectiveFaces.Minors.one_le_of_allowed h)).1 0
  obtain ⟨P, hP, Q, hQ, hPQ, -, -⟩ := Reverse.two_zeros h hE
  rw [Pf.ext_eq h hfull]
  refine ⟨Pf.g P, ⟨P, hP, rfl⟩, Pf.g Q, ⟨Q, hQ, rfl⟩, fun hgg => hPQ ?_⟩
  have := congrArg Pf.f hgg
  rwa [Pf.hfg P (pkg.idem_subset_st hP), Pf.hfg Q (pkg.idem_subset_st hQ)] at this

end ProjectiveFaces.SupportIncidence
