module

public import ProjectiveFaces.Variation.Conditions
public import ProjectiveFaces.Variation.Perturb

/-!
# Kernels of the Hessians on the boundary of `D_p` (proof of Lemma 6.6, "Let `0 ≠ u ∈ ker A_e`")

Fix an exposed point `p` with an exposing support `h` and a `C²` local graph of `M = ext K` at `p`.
Let `G ∈ E` vanish at `p` and at a second extreme point `q`, and let `u ∈ ker A_G`.

* `quad_crit_zero`: `A_φ(u, u) = 0` for every `φ` critical at `p` vanishing at `c` and `q`
  (vary `G` along `±φ` with the contact point fixed).
* `kappa`: `h(q) A_β(u, u) = β(q) A_h(u, u)` for every `β` critical at `p`.
* `ker_of_zero`: a support vanishing at `p` and `q` has `u` in the kernel of its Hessian.
* `eq_of_common`: two members of `E` vanishing at `p` and `q` coincide (the line through them would
  continue beyond the boundary of `D_p`).
* `tangent_kernel`: every tangent vector of `E` at `G` vanishes on `A⁻¹(u, 0)` (the limit of
  supports with zeros `p` and `p + A⁻¹(tu, f(tu))` is `G` itself).
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Set Filter Matrix ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.SupportData
  ProjectiveFaces.Graph ProjectiveFaces.Jet
open scoped _root_.Topology

variable {N : ℕ}

/-- The bilinear form of the Hessian matrix is `(w, u) ↦ ν(D²f(0)(w, u))`. -/
theorem dot_pencilMat₂ {m b : ℕ} (f : U m → U b) (ν : Module.Dual ℝ (U b)) (w u : U m) :
    w ⬝ᵥ (pencilMat f ν).mulVec u = ν (secondDeriv f w u) := by
  have hw : w = ∑ i, w i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hu : u = ∑ i, u i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw, hu]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    pencilMat, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A linear functional on `ℝ^m` is a dot product. -/
theorem dual_eq_dot {m : ℕ} (ψ : Module.Dual ℝ (U m)) (y : U m) :
    ψ y = (fun i => ψ (Pi.single i 1)) ⬝ᵥ y := by
  have hy : y = ∑ i, y i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem pencilMat_add {m b : ℕ} (f : U m → U b) (ν ν' : Module.Dual ℝ (U b)) :
    pencilMat f (ν + ν') = pencilMat f ν + pencilMat f ν' := by
  ext i j; simp [pencilMat]

theorem pencilMat_smul {m b : ℕ} (f : U m → U b) (t : ℝ) (ν : Module.Dual ℝ (U b)) :
    pencilMat f (t • ν) = t • pencilMat f ν := by
  ext i j; simp [pencilMat]

theorem normalDual_add' {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (e e' : ℝ × U N) :
    normalDual A (e + e') = normalDual A e + normalDual A e' :=
  LinearMap.ext fun k => normalDual_add A e e' k

theorem normalDual_smul' {m b : ℕ} (A : U N ≃L[ℝ] U m × U b) (t : ℝ) (e : ℝ × U N) :
    normalDual A (t • e) = t • normalDual A e :=
  LinearMap.ext fun k => normalDual_smul A t e k

section Kernel

variable {m e : ℕ} {K : Set (U N)} {c : U N} (hne : K.Nonempty)
    (hKc : IsCompact K) (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤) (hc : c ∈ interior K)
    (hM : Embedded 2 (K.extremePoints ℝ) m) (hm : 0 < m) (ha : NearPairs K c)
    (hEc : IsCompact (supportFamily K c)) (hE : Embedded 1 (supportFamily K c) e)
    {p : U N} (hp : p ∈ exposedSet K c) {b : ℕ} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)}
    {f : U m → U b} {W : Set (U N)} (hg : IsGraphAt 2 (K.extremePoints ℝ) p A Ω f W)
    {G : ℝ × U N} (hGE : G ∈ supportFamily K c) (hGp : affEval G p = 0) {q : U N}
    (hqM : q ∈ K.extremePoints ℝ) (hqp : q ≠ p) (hGq : affEval G q = 0)

include hne hKc hcv hfull hc hM hEc hE hp hg hGE hGp hqM hqp hGq in
/-- **Critical functionals vanishing at `c` and `q` have `A_φ(u, u) = 0` on `ker A_G`.** -/
theorem quad_crit_zero {u : U m} (hu : (pencilMat f (normalDual A G)).mulVec u = 0)
    {φ : ℝ × U N} (hφ : Crit (K.extremePoints ℝ) p φ) (hφc : affEval φ c = 0)
    (hφq : affEval φ q = 0) : normalDual A φ (secondDeriv f u u) = 0 := by
  have hg1 : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W := IsGraphAt.mono hg (by norm_num)
  set k := secondDeriv f u u with hk
  have hLz : ∀ z, linAt (A.symm (0, k)) z = normalDual A z k := fun z => by
    rw [linAt_apply, normalDual_apply]
  have hG0 : normalDual A G k = 0 := by
    rw [hk, ← dot_pencilMat₂, hu, dotProduct_zero]
  have key : ∀ ψ : ℝ × U N, Crit (K.extremePoints ℝ) p ψ → affEval ψ c = 0 →
      affEval ψ q = 0 → 0 ≤ normalDual A ψ k := by
    intro ψ hψ hψc hψq
    have hψT : ∀ u', linEval ψ (A.symm (u', 0)) = -normalDual A G (secondDeriv f 0 u') := by
      intro u'; simp only [map_zero, zero_apply, neg_zero]
      exact hψ.2 m b A Ω f W hg1 u'
    obtain ⟨ε, hev, hlim⟩ := variation hne hKc hcv hfull hc hM hEc hE hp hg hGE hGp hqM hqp
      hGq hψc hψ.1 hψq hψT
    set L := linAt (A.symm (0, k)) with hL
    have h1 := ((L.continuous.tendsto 0).comp hlim).add_const (L ψ)
    rw [map_zero, zero_add] at h1
    have h2 : Tendsto (fun t => t⁻¹ * L (ε t)) (𝓝[>] 0) (𝓝 (L ψ)) := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ne_of_gt (show (0 : ℝ) < t from ht)
      simp only [Function.comp_apply, map_smul, map_sub, smul_eq_mul]
      simp only [hLz, hG0]
      field_simp
      ring
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * L (ε t) := by
      filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
      have hε0 : affEval (ε t) p = 0 := by
        have := ht.2; rwa [smul_zero, graphParam_zero p A hg.2.2.2.1] at this
      have hnn := (isSupport_of_mem ht.1).1
      have hpsd := psd_of_nonneg hg (fun x hx => hnn x (extremePoints_subset hx)) hε0
      have := ((psd_iff_quad hg _).1 hpsd) u
      rw [hLz]
      exact mul_nonneg (inv_nonneg.2 (le_of_lt (show (0 : ℝ) < t from htpos))) this
    rw [← hLz]
    exact ge_of_tendsto h2 h3
  refine le_antisymm ?_ (key φ hφ hφc hφq)
  have := key ((-1 : ℝ) • φ) (crit_smul hφ _) (by rw [affEval_smul_left, hφc, mul_zero])
    (by rw [affEval_smul_left, hφq, mul_zero])
  rw [normalDual_smul] at this
  linarith

include hne hKc hcv hfull hc hM hEc hE hp hg hGE hGp hqM hqp hGq in
/-- **The Hessians on `ker A_G` are proportional to the value at `q`.** -/
theorem kappa {h : ℝ × U N} (hh : IsSupport K c h) (hz : zeros K h = {p}) {u : U m}
    (hu : (pencilMat f (normalDual A G)).mulVec u = 0) {β : ℝ × U N}
    (hβ : Crit (K.extremePoints ℝ) p β) :
    affEval h q * normalDual A β (secondDeriv f u u) =
      affEval β q * normalDual A h (secondDeriv f u u) := by
  have hhp : affEval h p = 0 := by
    have : p ∈ zeros K h := by rw [hz]; rfl
    exact this.2
  have hhq := exposing_pos hh hz hqM hqp
  have hGcrit : Crit (K.extremePoints ℝ) p G :=
    crit_of_support (fun x hx => (isSupport_of_mem hGE).1 x (extremePoints_subset hx)) hGp
  have hhcrit : Crit (K.extremePoints ℝ) p h :=
    crit_of_support (fun x hx => hh.1 x (extremePoints_subset hx)) hhp
  have hGc : affEval G c = 1 := (isSupport_of_mem hGE).2.1
  have hhc : affEval h c = 1 := hh.2.1
  set r := affEval β q / affEval h q with hr
  set φ := β + (-affEval β c) • G + (-r) • h + r • G with hφ
  have hφcrit : Crit (K.extremePoints ℝ) p φ :=
    crit_add (crit_add (crit_add hβ (crit_smul hGcrit _)) (crit_smul hhcrit _))
      (crit_smul hGcrit _)
  have hφc : affEval φ c = 0 := by
    simp only [hφ, affEval_add_left, affEval_smul_left, hGc, hhc]; ring
  have hφq : affEval φ q = 0 := by
    simp only [hφ, affEval_add_left, affEval_smul_left, hGq, hr]
    field_simp
    ring
  have h0 := quad_crit_zero hne hKc hcv hfull hc hM hEc hE hp hg hGE hGp hqM hqp hGq hu
    hφcrit hφc hφq
  have hG0 : normalDual A G (secondDeriv f u u) = 0 := by
    rw [← dot_pencilMat₂, hu, dotProduct_zero]
  simp only [hφ, normalDual_add, normalDual_smul, hG0, mul_zero, add_zero] at h0
  have : normalDual A β (secondDeriv f u u) = r * normalDual A h (secondDeriv f u u) := by
    linarith
  rw [this, hr]
  field_simp

include hne hKc hcv hfull hc hM hEc hE hp hg hGE hGp hqM hqp hGq in
/-- **A support vanishing at `p` and `q` is degenerate along `ker A_G`.** -/
theorem ker_of_zero {u : U m} (hu : (pencilMat f (normalDual A G)).mulVec u = 0)
    {β : ℝ × U N} (hβnn : ∀ x ∈ K, 0 ≤ affEval β x) (hβp : affEval β p = 0)
    (hβq : affEval β q = 0) : (pencilMat f (normalDual A β)).mulVec u = 0 := by
  obtain ⟨-, h, hh, hz, -⟩ := id hp
  have hβcrit : Crit (K.extremePoints ℝ) p β :=
    crit_of_support (fun x hx => hβnn x (extremePoints_subset hx)) hβp
  have hk := kappa hne hKc hcv hfull hc hM hEc hE hp hg hGE hGp hqM hqp hGq hh hz hu hβcrit
  rw [hβq, zero_mul] at hk
  have hhq := exposing_pos hh hz hqM hqp
  have hq0 : normalDual A β (secondDeriv f u u) = 0 :=
    (mul_eq_zero.1 hk).resolve_left (ne_of_gt hhq)
  have hpsd := psd_of_nonneg hg (fun x hx => hβnn x (extremePoints_subset hx)) hβp
  rw [← hpsd.dotProduct_mulVec_zero_iff, dot_pencilMat]
  exact hq0

include hne hKc hcv hfull hc hM hm ha hEc hE hp hg hGE hGp hqM hqp hGq in
/-- **Two members of `E` vanishing at `p` and `q` coincide.** If not, the line through them leaves
`D_p` at a member of `E` vanishing at `p` and `q`, whose Hessian is definite modulo the common
kernel, so the line continues inside `D_p` beyond it. -/
theorem eq_of_common {F : ℝ × U N} (hFE : F ∈ supportFamily K c) (hFp : affEval F p = 0)
    (hFq : affEval F q = 0) : F = G := by
  classical
  by_contra hne'
  have hFnn := (isSupport_of_mem hFE).1
  have hGnn := (isSupport_of_mem hGE).1
  have hFc : affEval F c = 1 := (isSupport_of_mem hFE).2.1
  have hGc : affEval G c = 1 := (isSupport_of_mem hGE).2.1
  have hpM := hp.1
  have hpK := extremePoints_subset hpM
  have hqK := extremePoints_subset hqM
  -- some point of `K` where `F < G`
  obtain ⟨x₀, hx₀K, hx₀⟩ : ∃ x ∈ K, affEval F x < affEval G x := by
    by_contra hcon
    push_neg at hcon
    have hδnn : ∀ x ∈ K, 0 ≤ affEval (F + (-1 : ℝ) • G) x := fun x hx => by
      rw [affEval_add_left, affEval_smul_left]; linarith [hcon x hx]
    have hδ0 : ∀ x ∈ K, affEval (F + (-1 : ℝ) • G) x = 0 := by
      intro x hx
      by_contra hx0
      have := pos_of_interior hδnn hc ⟨x, hx, hx0⟩
      rw [affEval_add_left, affEval_smul_left, hFc, hGc] at this
      norm_num at this
    have := eq_zero_of_full hfull hδ0
    apply hne'
    have h2 : F = (F + (-1 : ℝ) • G) + G := by
      rw [add_assoc, neg_one_smul, neg_add_cancel, add_zero]
    rw [h2, this, zero_add]
  -- the parameters `s ≥ 0` at which `(1 - s) G + s F` is nonnegative on `K`
  set ℓ : ℝ → ℝ × U N := fun s => (1 - s) • G + s • F with hℓ
  have hℓev : ∀ s x, affEval (ℓ s) x = (1 - s) * affEval G x + s * affEval F x := by
    intro s x; simp only [hℓ, affEval_add_left, affEval_smul_left]
  set T : Set ℝ := {s | 0 ≤ s ∧ ∀ x ∈ K, 0 ≤ affEval (ℓ s) x} with hT
  have hTcl : IsClosed T := by
    have : T = Ici 0 ∩ ⋂ x ∈ K, {s : ℝ | 0 ≤ affEval (ℓ s) x} := by
      ext s; simp [hT]
    rw [this]
    refine isClosed_Ici.inter (isClosed_biInter fun x _ => isClosed_le continuous_const ?_)
    simp only [hℓev]
    fun_prop
  have h1T : (1 : ℝ) ∈ T := ⟨zero_le_one, fun x hx => by rw [hℓev]; simpa using hFnn x hx⟩
  have hTbdd : BddAbove T := by
    refine ⟨affEval G x₀ / (affEval G x₀ - affEval F x₀), fun s hs => ?_⟩
    have := hs.2 x₀ hx₀K
    rw [hℓev] at this
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  set s₀ := sSup T with hs₀
  have hs₀T : s₀ ∈ T := hTcl.csSup_mem ⟨1, h1T⟩ hTbdd
  -- the point `ℓ s₀` lies in `E`
  have hℓc : ∀ s, affEval (ℓ s) c = 1 := fun s => by rw [hℓev, hFc, hGc]; ring
  have hℓp : ∀ s, affEval (ℓ s) p = 0 := fun s => by rw [hℓev, hFp, hGp]; ring
  have hℓq : ∀ s, affEval (ℓ s) q = 0 := fun s => by rw [hℓev, hFq, hGq]; ring
  have hℓE : ℓ s₀ ∈ supportFamily K c :=
    ⟨hs₀T.2, hℓc s₀, p, hpM, q, hqM, hqp.symm, hℓp s₀, hℓq s₀⟩
  -- its Hessian has the kernel of both `A_G` and `A_F`
  set Q := pencilMat f (normalDual A (ℓ s₀)) with hQ
  set R := pencilMat f (normalDual A F) - pencilMat f (normalDual A G) with hR
  have hQpsd : Q.PosSemidef :=
    psd_of_nonneg hg (fun x hx => hs₀T.2 x (extremePoints_subset hx)) (hℓp s₀)
  have hRker : ∀ w, Q.mulVec w = 0 → R.mulVec w = 0 := by
    intro w hw
    have hwF := ker_of_zero hne hKc hcv hfull hc hM hEc hE hp hg hℓE (hℓp s₀) hqM hqp
      (hℓq s₀) hw hFnn hFp hFq
    have hwG := ker_of_zero hne hKc hcv hfull hc hM hEc hE hp hg hℓE (hℓp s₀) hqM hqp
      (hℓq s₀) hw hGnn hGp hGq
    rw [hR, sub_mulVec, hwF, hwG, sub_zero]
  have hRh : R.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hR, conjTranspose_sub, (pencil_herm hg _).eq, (pencil_herm hg _).eq]
  obtain ⟨δ, hδ, hpsd⟩ := psd_perturb hQpsd hRh hRker
  -- so the line continues beyond `ℓ s₀`
  have hQδ : pencilMat f (normalDual A (ℓ (s₀ + δ))) = Q + δ • R := by
    simp only [hQ, hR, hℓ, normalDual_add', normalDual_smul', pencilMat_add, pencilMat_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hGcrit : Crit (K.extremePoints ℝ) p G :=
    crit_of_support (fun x hx => hGnn x (extremePoints_subset hx)) hGp
  have hFcrit : Crit (K.extremePoints ℝ) p F :=
    crit_of_support (fun x hx => hFnn x (extremePoints_subset hx)) hFp
  have hcrit : Crit (K.extremePoints ℝ) p (ℓ (s₀ + δ)) :=
    crit_add (crit_smul hGcrit _) (crit_smul hFcrit _)
  have hnn := nonneg_of_psd hne hKc hcv hfull hc hM hm ha hEc hE hp hg hcrit (hQδ ▸ hpsd)
  have hmem : s₀ + δ ∈ T := ⟨by linarith [hs₀T.1], hnn⟩
  have := le_csSup hTbdd hmem
  linarith

include hne hKc hcv hfull hc hM hm ha hEc hE hp hg hGE hGp hqM hqp hGq in
/-- **Tangent vectors of `E` at `G` vanish on `A⁻¹(u, 0)` for `u ∈ ker A_G`.** -/
theorem tangent_kernel {u : U m} (hu : (pencilMat f (normalDual A G)).mulVec u = 0)
    {e' b' : ℕ} {AE : (ℝ × U N) ≃L[ℝ] U e' × U b'} {ΩE : Set (U e')} {γ : U e' → U b'}
    {WE : Set (ℝ × U N)} (hgE : IsGraphAt 1 (supportFamily K c) G AE ΩE γ WE) (s : U e') :
    linEval (AE.symm (s, 0)) (A.symm (u, 0)) = 0 := by
  by_cases hu0 : u = 0
  · rw [hu0, Prod.mk_zero_zero, map_zero]; simp [linEval]
  obtain ⟨-, h, hh, hz, hPH⟩ := id hp
  have hg1 : IsGraphAt 1 (K.extremePoints ℝ) p A Ω f W := IsGraphAt.mono hg (by norm_num)
  obtain ⟨F, hF, hFp, τ, x, hτ, hτ0, hx, hP⟩ := coalesce ha hEc hp.1 hg1 hu0
  have hFcrit : Crit (K.extremePoints ℝ) p F :=
    crit_of_support (fun y hy => (isSupport_of_mem hF).1 y (extremePoints_subset hy)) hFp
  have hk := kappa hne hKc hcv hfull hc hM hEc hE hp hg hGE hGp hqM hqp hGq hh hz hu hFcrit
  have hF0 := coalesce_hess hg hτ hτ0 hx hP
  have hhpos : 0 < normalDual A h (secondDeriv f u u) :=
    (posDef_iff_quad hg _).1 (hPH m b A Ω f W hg) u hu0
  rw [hF0, mul_zero] at hk
  have hFq : affEval F q = 0 := (mul_eq_zero.1 hk.symm).resolve_right (ne_of_gt hhpos)
  have hFG := eq_of_common hne hKc hcv hfull hc hM hm ha hEc hE hp hg hGE hGp hqM hqp hGq hF hFp
    hFq
  subst hFG
  exact coalesce_tangent hg1 (extremePoints_subset hp.1) hτ hτ0 hx hP hgE s

end Kernel

end ProjectiveFaces.Variation
