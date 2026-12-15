module

public import ProjectiveFaces.MomentCurve.Mobius

/-!
# Checks for the Möbius band parametrization

The glide relation identifies `(s, u)` with `(s + 1, -u)`, and two points of the strip with
different second coordinates and equal first coordinates are not identified.
-/

@[expose] public section

namespace ProjectiveFaces.MomentCurve

open Set ProjectiveFacesTargets

/-- The glide identifies `(0, 1/2)` with `(1, -1/2)`. -/
example : mobRel ⟨(0, 1 / 2), by norm_num⟩ ⟨(1, -(1 / 2)), by norm_num⟩ :=
  ⟨1, by norm_num, by norm_num⟩

/-- Junk check: the parametrization is not constant on the strip. -/
example : mobMap ⟨(0, 0), by norm_num⟩ ≠ mobMap ⟨(0, 1 / 2), by norm_num⟩ := by
  rw [Ne, mobMap_eq_iff]
  rintro ⟨k, h1, h2⟩
  have hk : k = 0 := by exact_mod_cast (by simpa using h1 : (0 : ℝ) = k).symm
  subst hk
  norm_num at h2

/-- Non-vacuity: the homeomorphism exists. -/
example : Nonempty (Mobius ≃ₜ supportFamily curveHull 0) :=
  ⟨supportFamily_mobius.choose⟩

end ProjectiveFaces.MomentCurve
