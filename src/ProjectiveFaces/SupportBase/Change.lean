module

public import ProjectiveFaces.SupportBase.Basic

/-!
# Change of normalizing point and of affine presentation

* `E_change_c`: for two interior points `c, c'` of `K`, rescaling `e ↦ e / e(c')` is a
  homeomorphism of the family `E` normalized at `c` onto the family normalized at `c'`, and it
  keeps the zero sets on the extreme points. Shared supports and the condition on pairs near the
  diagonal therefore do not depend on the normalizing point (`sharedSupport_change`,
  `nearPairs_change`).
* `affPullEquiv F`: for an affine isomorphism `F : ℝ^N → ℝ^{N'}`, composition `e ↦ e ∘ F` on
  coefficients, a continuous linear isomorphism. It carries the family of `F(K)` normalized at
  `F(c)` onto the family of `K` normalized at `c` (`supportFamily_affine`), with zero sets moved
  by `F⁻¹` (`zeros_affine`), and preserves compactness, connectedness and embeddedness of the
  family (`familyTransport`).
* `affIsoOn_full`: two convex bodies with full affine hulls that are affinely isomorphic on the
  bodies are images of one another under an affine isomorphism of the ambient spaces.
* `embedded_map`: embedded submanifolds are carried to embedded submanifolds of the same dimension
  by continuous linear isomorphisms.
-/

@[expose] public section

namespace ProjectiveFaces.SupportBase

open Set ProjectiveFacesTargets

variable {N N' : ℕ}

/-! ### Change of normalizing point -/

/-- Rescale `e` to take the value one at `c'`. -/
noncomputable def renormAt (c' : U N) (e : ℝ × U N) : ℝ × U N := (affEval e c')⁻¹ • e

theorem affEval_renormAt (c' : U N) (e : ℝ × U N) (x : U N) :
    affEval (renormAt c' e) x = (affEval e c')⁻¹ * affEval e x := affEval_smul_left _ _ _

theorem zeros_smul {K : Set (U N)} {e : ℝ × U N} {t : ℝ} (ht : t ≠ 0) :
    zeros K (t • e) = zeros K e := by
  ext x; simp [mem_zeros, affEval_smul_left, ht]

/-- A normalized support at `c` is positive at every interior point `c'` (when `c ∈ K`), and its
rescaling at `c'` is a normalized support at `c'`. -/
theorem isSupport_renorm {K : Set (U N)} {c c' : U N} (hc : c ∈ K) (hc' : c' ∈ interior K)
    {e : ℝ × U N} (he : IsSupport K c e) :
    0 < affEval e c' ∧ IsSupport K c' (renormAt c' e) := by
  obtain ⟨h0, h1, x, hxK, hx⟩ := he
  have hpos : 0 < affEval e c' := pos_of_interior h0 hc' ⟨c, hc, by rw [h1]; norm_num⟩
  refine ⟨hpos, fun y hy => ?_, ?_, x, hxK, ?_⟩
  · rw [affEval_renormAt]; exact mul_nonneg (inv_nonneg.2 hpos.le) (h0 y hy)
  · rw [affEval_renormAt]; exact inv_mul_cancel₀ hpos.ne'
  · rw [affEval_renormAt, hx, mul_zero]

theorem renormAt_mem {K : Set (U N)} {c c' : U N} (hc : c ∈ K) (hc' : c' ∈ interior K)
    {e : ℝ × U N} (he : e ∈ supportFamily K c) : renormAt c' e ∈ supportFamily K c' := by
  rw [fullFamily] at he ⊢
  obtain ⟨hpos, hs⟩ := isSupport_renorm hc hc' he.1
  exact ⟨hs, by rw [renormAt, zeros_smul (inv_ne_zero hpos.ne')]; exact he.2⟩

theorem renormAt_renormAt {c c' : U N} {e : ℝ × U N} (h1 : affEval e c = 1)
    (hpos : affEval e c' ≠ 0) : renormAt c (renormAt c' e) = e := by
  rw [renormAt, affEval_renormAt, h1, mul_one, renormAt, smul_smul, inv_inv,
    mul_inv_cancel₀ hpos, one_smul]

/-- **Change of normalizing point.** For interior points `c, c'` of `K`, the rescaling
`e ↦ e / e(c')` is a homeomorphism from the family `E` normalized at `c` onto the family normalized
at `c'`, preserving zero sets. -/
theorem E_change_c {K : Set (U N)} {c c' : U N} (hc : c ∈ interior K) (hc' : c' ∈ interior K) :
    ∃ Φ : supportFamily K c ≃ₜ supportFamily K c',
      (∀ e, (Φ e : ℝ × U N) = renormAt c' e) ∧ ∀ e, zeros K (Φ e) = zeros K e := by
  have hcK := interior_subset hc
  have hc'K := interior_subset hc'
  have pos : ∀ {a b : U N}, a ∈ K → b ∈ interior K → ∀ e : supportFamily K a,
      affEval (e : ℝ × U N) b ≠ 0 := fun ha hb e =>
    (isSupport_renorm ha hb (isSupport_of_mem e.2)).1.ne'
  let Φ : supportFamily K c ≃ₜ supportFamily K c' :=
    { toFun := fun e => ⟨renormAt c' e, renormAt_mem hcK hc' e.2⟩
      invFun := fun e => ⟨renormAt c e, renormAt_mem hc'K hc e.2⟩
      left_inv := fun e => Subtype.ext (renormAt_renormAt
        (isSupport_of_mem e.2).2.1 (pos hcK hc' e))
      right_inv := fun e => Subtype.ext (renormAt_renormAt
        (isSupport_of_mem e.2).2.1 (pos hc'K hc e))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        unfold renormAt
        refine Continuous.smul (Continuous.inv₀ ?_ (pos hcK hc')) continuous_subtype_val
        exact (evalAt c').continuous.comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        unfold renormAt
        refine Continuous.smul (Continuous.inv₀ ?_ (pos hc'K hc)) continuous_subtype_val
        exact (evalAt c).continuous.comp continuous_subtype_val }
  refine ⟨Φ, fun e => rfl, fun e => ?_⟩
  show zeros K (renormAt c' e) = zeros K e
  exact zeros_smul (inv_ne_zero (pos hcK hc' e))

theorem sharedSupport_change {K : Set (U N)} {c c' : U N} (hc : c ∈ interior K)
    (hc' : c' ∈ interior K) {p q : U N} : SharedSupport K c p q ↔ SharedSupport K c' p q := by
  have key : ∀ {a b : U N}, a ∈ interior K → b ∈ interior K →
      SharedSupport K a p q → SharedSupport K b p q := by
    rintro a b ha hb ⟨e, he, hp, hq⟩
    refine ⟨renormAt b e, renormAt_mem (interior_subset ha) hb he, ?_, ?_⟩ <;>
      simp [affEval_renormAt, hp, hq]
  exact ⟨key hc hc', key hc' hc⟩

theorem nearPairs_change {K : Set (U N)} {c c' : U N} (hc : c ∈ interior K)
    (hc' : c' ∈ interior K) : NearPairs K c ↔ NearPairs K c' := by
  have key : ∀ {a b : U N}, a ∈ interior K → b ∈ interior K → NearPairs K a → NearPairs K b := by
    rintro a b ha hb ⟨O, hO, hd, h⟩
    exact ⟨O, hO, hd, fun p hp q hq hpq hne =>
      (sharedSupport_change ha hb).1 (h p hp q hq hpq hne)⟩
  exact ⟨key hc hc', key hc' hc⟩

/-! ### Affine change of presentation -/

/-- The linear part as a linear form. -/
noncomputable def linForm (e : ℝ × U N) : U N →ₗ[ℝ] ℝ where
  toFun := linEval e
  map_add' := linEval_add e
  map_smul' := fun t v => by simp [linEval_smul]

@[simp] theorem linForm_apply (e : ℝ × U N) (v : U N) : linForm e v = linEval e v := rfl

/-- Coefficients of `x ↦ affEval e (F x)` for an affine map `F`. -/
noncomputable def affPull (F : U N →ᵃ[ℝ] U N') (e : ℝ × U N') : ℝ × U N :=
  (affEval e (F 0), fun j => linEval e (F.linear (Pi.single j 1)))

theorem affEval_affPull (F : U N →ᵃ[ℝ] U N') (e : ℝ × U N') (x : U N) :
    affEval (affPull F e) x = affEval e (F x) := by
  have hF : F x = F 0 + F.linear x := by
    rw [congrFun F.decomp x]; simp [add_comm]
  have hsum := LinearMap.pi_apply_eq_sum_univ ((linForm e).comp F.linear) x
  have hs : ∀ i : Fin N, (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    intro i; funext j; simp [Pi.single_apply, eq_comm]
  simp only [LinearMap.comp_apply, linForm_apply, smul_eq_mul, hs] at hsum
  rw [hF, affEval_add_vec, hsum]
  simp only [affEval, affPull]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Composition with an affine isomorphism, as a continuous linear isomorphism of coefficient
spaces. -/
noncomputable def affPullEquiv (F : U N ≃ᵃ[ℝ] U N') : (ℝ × U N') ≃L[ℝ] (ℝ × U N) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := affPull (F : U N →ᵃ[ℝ] U N')
      map_add' := fun e e' => affEval_ext fun x => by
        simp only [affEval_affPull, affEval_add_left]
      map_smul' := fun t e => affEval_ext fun x => by
        simp only [affEval_affPull, affEval_smul_left, RingHom.id_apply]
      invFun := affPull (F.symm : U N' →ᵃ[ℝ] U N)
      left_inv := fun e => affEval_ext fun y => by
        simp only [affEval_affPull, AffineEquiv.coe_toAffineMap, AffineEquiv.apply_symm_apply]
      right_inv := fun e => affEval_ext fun x => by
        simp only [affEval_affPull, AffineEquiv.coe_toAffineMap, AffineEquiv.symm_apply_apply] }

@[simp] theorem affEval_affPullEquiv (F : U N ≃ᵃ[ℝ] U N') (e : ℝ × U N') (x : U N) :
    affEval (affPullEquiv F e) x = affEval e (F x) := affEval_affPull _ e x

theorem mem_extremePoints_affine (F : U N ≃ᵃ[ℝ] U N') {K : Set (U N)} {x : U N}
    (hx : x ∈ K.extremePoints ℝ) : F x ∈ (F '' K).extremePoints ℝ := by
  rw [mem_extremePoints] at hx ⊢
  refine ⟨mem_image_of_mem F hx.1, ?_⟩
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hseg
  have : x ∈ openSegment ℝ y₁ y₂ := by
    have h := image_openSegment ℝ (F.symm : U N' →ᵃ[ℝ] U N) (F y₁) (F y₂)
    simp only [AffineEquiv.coe_toAffineMap, AffineEquiv.symm_apply_apply] at h
    rw [← h]; exact ⟨F x, hseg, by simp⟩
  obtain ⟨h1, h2⟩ := hx.2 y₁ hy₁ y₂ hy₂ this
  exact ⟨by rw [h1], by rw [h2]⟩

theorem extremePoints_affine (F : U N ≃ᵃ[ℝ] U N') (K : Set (U N)) :
    F '' K.extremePoints ℝ = (F '' K).extremePoints ℝ := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => mem_extremePoints_affine F hx)
    fun y hy => ⟨F.symm y, ?_, by simp⟩
  have := mem_extremePoints_affine F.symm hy
  rwa [← image_comp, show (F.symm ∘ F : U N → U N) = id from funext fun x => by simp,
    image_id] at this

/-- Zero sets move by `F⁻¹` under pullback. -/
theorem zeros_affine (F : U N ≃ᵃ[ℝ] U N') (K : Set (U N)) (e : ℝ × U N') :
    zeros K (affPullEquiv F e) = F.symm '' zeros (F '' K) e := by
  ext x
  simp only [mem_zeros, affEval_affPullEquiv]
  constructor
  · rintro ⟨hx, h0⟩; exact ⟨F x, ⟨mem_extremePoints_affine F hx, h0⟩, by simp⟩
  · rintro ⟨y, ⟨hy, h0⟩, rfl⟩
    rw [← extremePoints_affine F K] at hy
    obtain ⟨x', hx', rfl⟩ := hy
    simp only [AffineEquiv.symm_apply_apply]; exact ⟨hx', h0⟩

/-- **Affine change of presentation.** Pullback by `F` carries the family of `F(K)` normalized at
`F(c)` onto the family of `K` normalized at `c`. -/
theorem supportFamily_affine (F : U N ≃ᵃ[ℝ] U N') (K : Set (U N)) (c : U N) :
    affPullEquiv F '' supportFamily (F '' K) (F c) = supportFamily K c := by
  have key : ∀ e : ℝ × U N', affPullEquiv F e ∈ supportFamily K c ↔
      e ∈ supportFamily (F '' K) (F c) := by
    intro e
    rw [fullFamily, fullFamily]
    simp only [mem_ofPred_eq, IsSupport, zeros_affine, affEval_affPullEquiv, forall_mem_image,
      exists_mem_image]
    have : (F.symm '' zeros (F '' K) e).Nontrivial ↔ (zeros (F '' K) e).Nontrivial :=
      ⟨fun ⟨_, ⟨x, hx, hxe⟩, _, ⟨y, hy, hye⟩, hne⟩ => ⟨x, hx, y, hy, fun h => hne (by rw [← hxe, ← hye, h])⟩,
        fun h => Set.Nontrivial.image h F.symm.injective⟩
    rw [this]
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩; exact (key e).2 he
  · intro hx
    refine ⟨(affPullEquiv F).symm x, (key _).1 ?_, by simp⟩
    simpa using hx

/-- Two sets with full affine hulls that are affinely isomorphic on the sets are images of one
another under an affine isomorphism of the ambient spaces. -/
theorem affIsoOn_full {K : Set (U N)} {L : Set (U N')} (hK : affineSpan ℝ K = ⊤)
    (hL : affineSpan ℝ L = ⊤) (h : AffIsoOn K L) : ∃ F : U N ≃ᵃ[ℝ] U N', F '' K = L := by
  obtain ⟨f, g, hfK, hgL, hgf, hfg⟩ := h
  have e1 : g.comp f = AffineMap.id ℝ (U N) := AffineMap.ext_on hK fun x hx => by simp [hgf x hx]
  have e2 : f.comp g = AffineMap.id ℝ (U N') := AffineMap.ext_on hL fun y hy => by simp [hfg y hy]
  have l1 : ∀ x, g (f x) = x := fun x => by simpa using congrArg (fun φ => φ x) e1
  have l2 : ∀ y, f (g y) = y := fun y => by simpa using congrArg (fun φ => φ y) e2
  refine ⟨AffineEquiv.ofBijective (φ := f)
    ⟨Function.LeftInverse.injective l1, Function.RightInverse.surjective l2⟩, ?_⟩
  refine Subset.antisymm ?_ fun y hy => ⟨g y, hgL hy, l2 y⟩
  rintro _ ⟨x, hx, rfl⟩; exact hfK hx

/-- A continuous linear isomorphism carries a local graph to a local graph with the same data. -/
theorem isGraphAt_map {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X ≃L[ℝ] Y) {j : WithTop ℕ∞} {M : Set X}
    {p : X} {m b : ℕ} {A : X ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set X}
    (h : IsGraphAt j M p A Ω f W) :
    IsGraphAt j (L '' M) (L p) (L.symm.trans A) Ω f (L '' W) := by
  obtain ⟨hΩ, h0, hf, hf0, hDf, hW, hpW, hMW⟩ := h
  refine ⟨hΩ, h0, hf, hf0, hDf, L.isOpenMap W hW, mem_image_of_mem L hpW, ?_⟩
  rw [← image_inter L.injective, hMW, image_image]
  apply image_congr
  intro s _
  simp

/-- **Embeddedness is linear-invariant.** -/
theorem embedded_map {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X ≃L[ℝ] Y) {j : WithTop ℕ∞} {M : Set X}
    {m : ℕ} (h : Embedded j M m) : Embedded j (L '' M) m := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨b, f, A, Ω, W, hg⟩ := h p hp
  exact ⟨b, f, L.symm.trans A, Ω, L '' W, isGraphAt_map L hg⟩

/-- Compactness, connectedness and embeddedness of the family `E` are independent of the affine
presentation. -/
theorem familyTransport (F : U N ≃ᵃ[ℝ] U N') (K : Set (U N)) (c : U N) (j : WithTop ℕ∞)
    (m : ℕ) :
    (IsCompact (supportFamily K c) ↔ IsCompact (supportFamily (F '' K) (F c))) ∧
    (IsConnected (supportFamily K c) ↔ IsConnected (supportFamily (F '' K) (F c))) ∧
    (Embedded j (supportFamily K c) m ↔ Embedded j (supportFamily (F '' K) (F c)) m) := by
  rw [← supportFamily_affine F K c]
  set L := affPullEquiv F
  set S := supportFamily (F '' K) (F c)
  have hback : L.symm '' (L '' S) = S := by rw [image_image]; simp
  refine ⟨⟨fun h => ?_, fun h => h.image L.continuous⟩,
    ⟨fun h => ?_, fun h => h.image L (L.continuous.continuousOn)⟩,
    ⟨fun h => ?_, fun h => embedded_map L h⟩⟩
  · simpa [hback] using h.image L.symm.continuous
  · simpa [hback] using h.image L.symm (L.symm.continuous.continuousOn)
  · simpa [hback] using embedded_map L.symm h

end ProjectiveFaces.SupportBase
