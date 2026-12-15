module

public import ProjectiveFaces.FreeJoin.Lattice
public import ProjectiveFaces.Split

/-!
# Complementary products of a modular face lattice have independent lifted spans

Let `K` be a compact convex set in a finite-dimensional real normed space `V`, placed at height
one in `ℝ × V` (`liftPt x = (1, x)`), with lifted cone `C(K)`. For a face `F` write
`E_F = span (liftPt '' F)`.

* `exists_exit_face`: if `u ∈ C(F)` and `w ∈ E_F \ C(F)`, the segment from `u` to `w` leaves
  `C(F)` at a point `(1 - t) u + t w`, `0 ≤ t < 1`, of the cone over a proper face of `F`.
* `span_inf_span_eq_bot`: if `F ⊓ G = ∅` in a modular face lattice and every maximal proper face
  `D` of `F` extends to the maximal proper face `D ∨ G` of `K`, then `E_F ∩ E_G = 0`. The
  exposing functional of `D ∨ G` (Lemma 2.1) vanishes on `E_G` and cuts `C(D)` out of `C(F)`, and
  these inequalities cut `C(F)` out of `E_F`; a vector of `E_F ∩ E_G` and its negative satisfy
  all of them, so both lie in the pointed cone `C(F)`.
* `span_classSup_inf_span_classSup_compl`: the case `F = classSup A`, `G = classSup Aᶜ` of a set
  `A` of atom classes of a modular face lattice. This is the directness step of the free-join
  decomposition (Corollary 5.4 of the paper; compare G. P. Barker, *Theory of cones*, Linear
  Algebra Appl. 39 (1981), Theorem 2.A.23, and D. Labardini-Fragoso, M. Neumann-Coto and
  M. Takane, Lemma 1).
-/

@[expose] public section

namespace ProjectiveFaces.FreeJoin

open Set Module ProjectiveFaces.Faces ProjectiveFaces.Homogeneous ProjectiveFaces.Hull

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A linear span of a set containing `0` lies in the affine span of the set. -/
theorem span_subset_affineSpan {W : Type*} [AddCommGroup W] [Module ℝ W] {S : Set W}
    (h0 : (0 : W) ∈ S) : (Submodule.span ℝ S : Set W) ⊆ affineSpan ℝ S := by
  intro v hv
  have hvs : v ∈ vectorSpan ℝ S := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ h0]
    simpa [vsub_eq_sub] using hv
  rw [← direction_affineSpan] at hvs
  simpa using AffineSubspace.vadd_mem_of_mem_direction hvs (mem_affineSpan ℝ h0)

omit [FiniteDimensional ℝ V] in
theorem liftPt_eq_add (x : V) : liftPt x = ((1 : ℝ), (0 : V)) + LinearMap.inr ℝ ℝ V x := by
  ext <;> simp

/-- **The exit face.** Let `F` be compact and convex, `u ∈ C(F)` and `w` a vector of the lifted
span of `F` outside `C(F)`. Then the segment from `u` to `w` leaves `C(F)` at a point
`(1 - t) • u + t • w` with `0 ≤ t < 1` lying in the cone over a proper face of `F` (the empty
face when the point is `0`). -/
theorem exists_exit_face {F : Set V} (hF : Convex ℝ F) (hFc : IsCompact F) {u w : ℝ × V}
    (hu : u ∈ liftCone F) (hw : w ∈ Submodule.span ℝ (liftPt '' F)) (hwF : w ∉ liftCone F) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∃ Φ : Set V, Convex ℝ Φ ∧ IsExtreme ℝ F Φ ∧ Φ ≠ F ∧
      (1 - t) • u + t • w ∈ liftCone F ∧ (1 - t) • u + t • w ∈ liftCone Φ := by
  have hCc : Convex ℝ (liftCone F : Set (ℝ × V)) := liftCone_convex F
  have hCcl : IsClosed (liftCone F : Set (ℝ × V)) := liftCone_isClosed hFc hF
  set r : ℝ → ℝ × V := fun t => (1 - t) • u + t • w with hr
  have hrc : Continuous r := by fun_prop
  set T : Set ℝ := Icc 0 1 ∩ r ⁻¹' (liftCone F : Set (ℝ × V)) with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (hCcl.preimage hrc)
  have hT0 : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [hr] using hu⟩
  have hTb : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  set s := sSup T with hs
  have hsT : s ∈ T := hTc.sSup_mem ⟨0, hT0⟩
  have hs0 : 0 ≤ s := le_csSup hTb hT0
  have hs1 : s < 1 := by
    refine lt_of_le_of_ne hsT.1.2 fun h => hwF ?_
    have := hsT.2
    rw [h] at this
    simpa [hr] using this
  set q := r s with hq
  have hqC : q ∈ liftCone F := hsT.2
  -- the exit point is not in the relative interior of the cone
  have hqi : q ∉ intrinsicInterior ℝ (liftCone F : Set (ℝ × V)) := by
    intro hqi
    have hspan : (Submodule.span ℝ (liftPt '' F) : Set (ℝ × V)) ⊆
        affineSpan ℝ (liftCone F : Set (ℝ × V)) := by
      rw [← span_liftCone]
      exact span_subset_affineSpan (liftCone F).zero_mem
    have huS : u ∈ Submodule.span ℝ (liftPt '' F) := by
      rw [← span_liftCone]; exact Submodule.subset_span hu
    have hqS : q - (w - u) ∈ Submodule.span ℝ (liftPt '' F) := by
      simp only [hq, hr]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ huS)
        (Submodule.smul_mem _ _ hw)) (Submodule.sub_mem _ hw huS)
    obtain ⟨ε, hε, hεC⟩ := extend_past_intrinsicInterior hqi (hspan hqS)
    have hεC' : q + ε • (w - u) ∈ liftCone F := by simpa using hεC
    set δ := min ε (1 - s) with hδ
    have hδ0 : 0 < δ := lt_min hε (by linarith)
    have hδε : δ ≤ ε := min_le_left _ _
    have hδ1 : δ ≤ 1 - s := min_le_right _ _
    have hmem : s + δ ∈ T := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have := hCc hqC hεC' (a := 1 - δ / ε) (b := δ / ε)
        (by rw [sub_nonneg, div_le_one hε]; exact hδε) (div_nonneg hδ0.le hε.le) (by ring)
      show r (s + δ) ∈ (liftCone F : Set (ℝ × V))
      convert this using 1
      have hδa : δ = (δ / ε) * ε := (div_mul_cancel₀ _ hε.ne').symm
      generalize δ / ε = a at hδa ⊢
      simp only [hq, hr]
      rw [hδa]
      module
    have := le_csSup hTb hmem
    linarith
  obtain ⟨f, hfq, p, hpC, hfp⟩ :=
    exists_support_of_not_mem_intrinsicInterior hCc hqC hqi
  have hfq0 : f q = 0 := by
    have h1 := hfq 0 (liftCone F).zero_mem
    have h2 := hfq (q + q) ((liftCone F).add_mem hqC hqC)
    rw [map_zero] at h1
    rw [show f (q + q) = f q + f q from map_add f q q] at h2
    linarith
  set g : V →ₗ[ℝ] ℝ := f.comp (LinearMap.inr ℝ ℝ V) with hg
  set c : ℝ := f ((1 : ℝ), (0 : V)) with hc
  have hfl : ∀ x, f (liftPt x) = c + g x := by
    intro x
    rw [liftPt_eq_add, map_add]
    rfl
  have hge : ∀ y ∈ F, -c ≤ g y := by
    intro y hy
    have := hfq (liftPt y) (liftPt_mem_liftCone hy)
    rw [hfq0, hfl] at this
    linarith
  refine ⟨s, hs0, hs1, {y ∈ F | g y = -c}, convex_level hF g (-c), isExtreme_level g hge, ?_,
    hqC, ?_⟩
  · intro hΦ
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [map_zero, hfq0] at hfp
      exact lt_irrefl _ hfp
    obtain ⟨hp1, hpx, hpe⟩ := ray_norm hF hpC hp0
    have hx : p.1⁻¹ • p.2 ∈ {y ∈ F | g y = -c} := by rw [hΦ]; exact hpx
    have : f p = 0 := by
      rw [hpe, map_smul, hfl, hx.2]
      simp
    rw [this, hfq0] at hfp
    exact lt_irrefl _ hfp
  · by_cases hq0 : q = 0
    · rw [show (1 - s) • u + s • w = q from rfl, hq0]
      exact (liftCone _).zero_mem
    obtain ⟨hq1, hqx, hqe⟩ := ray_norm hF hqC hq0
    have hfx : f (liftPt (q.1⁻¹ • q.2)) = 0 := by
      have := hfq0
      rw [hqe, map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hq1.ne'
    rw [show (1 - s) • u + s • w = q from rfl, hqe]
    refine smul_liftPt_mem hq1.le ⟨hqx, ?_⟩
    rw [hfl] at hfx
    linarith

variable {K : Set V} [hK : Fact (Convex ℝ K)]

/-- **Directness of a complementary pair.** Let `K` be compact convex with modular face lattice,
and let `F`, `G` be faces with `F ∩ G = ∅` such that for every coatom `D` of the interval below
`F` the join `D ∨ G` is a maximal proper face of `K`. Then the lifted spans of `F` and `G` meet
only in `0`. -/
theorem span_inf_span_eq_bot (hKc : IsCompact K) [IsModularLattice (Face K)] {F G : Face K}
    (hFG : F ⊓ G = ⊥)
    (hcoat : ∀ D : Set.Iic F, IsCoatom D → IsCoatom ((D : Face K) ⊔ G)) :
    Submodule.span ℝ (liftPt '' (F : Set V)) ⊓ Submodule.span ℝ (liftPt '' (G : Set V)) = ⊥ := by
  rcases (G : Set V).eq_empty_or_nonempty with hG | hG
  · rw [hG, image_empty, Submodule.span_empty, inf_bot_eq]
  rcases (F : Set V).eq_empty_or_nonempty with hF | hF
  · rw [hF, image_empty, Submodule.span_empty, bot_inf_eq]
  have hFc : IsCompact (F : Set V) :=
    hKc.of_isClosed_subset (isClosed_face hKc.isClosed F.2.2 F.2.1) F.2.2.1
  obtain ⟨y, hy⟩ := hF.intrinsicInterior F.2.1
  have hyF : y ∈ (F : Set V) := intrinsicInterior_subset hy
  -- every vector of `E_F ∩ E_G` lies in `C(F)`
  have key : ∀ v, v ∈ Submodule.span ℝ (liftPt '' (F : Set V)) →
      v ∈ Submodule.span ℝ (liftPt '' (G : Set V)) → v ∈ liftCone (F : Set V) := by
    intro v hvF hvG
    by_contra hv
    obtain ⟨t, -, ht1, Φ, hΦc, hΦe, hΦF, -, hqΦ⟩ :=
      exists_exit_face F.2.1 hFc (liftPt_mem_liftCone hyF) hvF hv
    let Φf : Set.Iic F := ⟨⟨Φ, hΦc, face_trans F.2.2 hΦe⟩, hΦe.1⟩
    have hΦtop : Φf ≠ ⊤ := by
      intro h
      exact hΦF (congrArg (fun x : Set.Iic F => ((x : Face K) : Set V)) h)
    obtain ⟨D, hD, hΦD⟩ := (eq_top_or_exists_le_coatom Φf).resolve_left hΦtop
    have hL := hcoat D hD
    set L : Face K := (D : Face K) ⊔ G with hLdef
    have hGL : (G : Set V) ⊆ L := (le_sup_right : G ≤ L)
    have hDL : ((D : Face K) : Set V) ⊆ L := (le_sup_left : (D : Face K) ≤ L)
    obtain ⟨hLK, hLmax⟩ := isCoatom_iff.1 hL
    obtain ⟨h, -, hpos, hker⟩ :=
      exposeCoatom hK.out L.2.1 L.2.2 (hG.mono hGL) hLK hLmax
    have hzero : ∀ p ∈ liftCone (L : Set V), h p = 0 := fun p hp => ((hker p).2 hp).2
    -- `h` vanishes on `E_G`
    have hvz : h v = 0 := by
      have : Submodule.span ℝ (liftPt '' (G : Set V)) ≤ LinearMap.ker h := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        exact hzero _ (liftPt_mem_liftCone (hGL hx))
      exact this hvG
    -- `h` vanishes at the exit point
    have hqz : h ((1 - t) • liftPt y + t • v) = 0 :=
      hzero _ (liftCone_mono ((show (Φf : Face K) ≤ D from hΦD).trans hDL) hqΦ)
    -- `h` is positive at the lifted relative interior point
    have hyK : y ∈ K := F.2.2.1 hyF
    have hupos : 0 < h (liftPt y) := by
      refine lt_of_le_of_ne (hpos _ (liftPt_mem_liftCone hyK)) fun h0 => ?_
      have hyL : y ∈ (L : Set V) := by
        have := (hker (liftPt y)).1 ⟨liftPt_mem_liftCone hyK, h0.symm⟩
        exact mem_of_smul_liftPt_mem L.2.1 one_pos (by simpa using this)
      have hDF : (D : Face K) ≤ F := D.2
      have hmod : L ⊓ F = D := by
        rw [hLdef, sup_inf_assoc_of_le G hDF, inf_comm, hFG, sup_bot_eq]
      have hyD : y ∈ ((D : Face K) : Set V) := by
        have : y ∈ ((L ⊓ F : Face K) : Set V) := ⟨hyL, hyF⟩
        rwa [hmod] at this
      have hDe : IsExtreme ℝ (F : Set V) (D : Face K) :=
        (subfaceInterval F.2.2 hDF).1 (D : Face K).2.2
      have hDeq := face_eq_of_mem_intrinsicInterior hDe hyD hy
      exact hD.1 (Subtype.ext (Subtype.ext hDeq))
    rw [map_add, map_smul, map_smul, hvz, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hqz
    have : 0 < 1 - t := by linarith
    exact absurd hqz (mul_pos this hupos).ne'
  rw [eq_bot_iff]
  intro v ⟨hvF, hvG⟩
  have h1 := key v hvF hvG
  have h2 := key (-v) (Submodule.neg_mem _ hvF) (Submodule.neg_mem _ hvG)
  exact (Submodule.mem_bot ℝ).2 (liftCone_salient F.2.1 h1 h2)

/-- **The lifted spans of complementary atom-class products meet only in `0`.** Let `K` be a
nonempty compact convex set with modular face lattice, `A` a set of atom classes,
`F = classSup A` and `G = classSup Aᶜ`. Then `span C(F) ∩ span C(G) = 0` in `ℝ × V`. Every
coatom `D` of the interval below `F` extends to the coatom `D ∨ G` of the face lattice, whose
exposing functional vanishes on the span of `C(G)` and cuts out `C(D)` in `C(F)`. The cases where
`F` is a single point, and where there is only one class (`G = ∅`), are included. -/
theorem span_classSup_inf_span_classSup_compl (hKc : IsCompact K) [IsModularLattice (Face K)]
    (A : Set (Split.atomClasses (Face K))) :
    Submodule.span ℝ (liftPt '' ((Split.classSup A : Face K) : Set V)) ⊓
      Submodule.span ℝ (liftPt '' ((Split.classSup Aᶜ : Face K) : Set V)) = ⊥ := by
  have := isAtomistic (K := K) hKc
  exact span_inf_span_eq_bot hKc (Split.classSup_inf_classSup_compl A)
    fun D hD => Split.isCoatom_sup_classSup_compl_of_isCoatom_Iic hD

end ProjectiveFaces.FreeJoin
