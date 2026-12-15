/-
Adapted from Robert R. MacGregor's tight-39-code, https://github.com/macgregor-sudo/tight-39-code,
commit 46f01c135aacea9003435e7f1dc99b4a69568e83, file `Proofs/FixedPointTheorems/brouwer.lean`.
The author's contributions to that package are licensed under Apache-2.0.
Changes: Lean module-system syntax kept; imports renamed to the `ProjectiveFaces.Topology`
modules; declarations placed in namespace `ProjectiveFaces.Topology`; compatibility edits for
Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The licence notices below are those of the original files.
-/
/-
Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
/-
Copyright (c) 2026 harfe. Licensed under MIT; see LICENSES/harfe-MIT.txt.
Source: https://github.com/harfe/fixed-point-theorems-lean4
Revision: 770940ddf9878cf61952ed53d910b92bca841838
Original file: FixedPointTheorems/brouwer.lean; copied scope: complete file.
Compatibility ancestry: https://github.com/openai/math at
1581d4cbdd69a0faf34b2089614fe2a814316a6a,
lean/patches/fixed-point-theorems-lean4341.patch (Apache-2.0).
Modifications: the Lean 4.34.1 compatibility changes of the patch above, and the changes
listed in the note at the top of this file.
Thank you to harfe and the Lean, Mathlib, and OpenAI math contributors.
“If I have seen further it is by standing on the sholders of Giants.”
— Isaac Newton, letter to Robert Hooke, 1676.
-/

module

public import Mathlib.Dynamics.FixedPoints.Basic
public import ProjectiveFaces.Topology.FixedPoint.ApplyCubicalSperner
public import ProjectiveFaces.Topology.FixedPoint.ConvexHomeos

@[expose] public section

namespace ProjectiveFaces.Topology


/-!
# Brouwer's fixed-point theorem

The unit-cube fixed-point theorem is transported along a homeomorphism of a
nonempty compact convex set. The resulting theorem is also expressed using
`Function.IsFixedPt` and the set of fixed points.
-/


theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

theorem brouwer_fixed_point_isFixedPt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using! brouwer_fixed_point s hcvx hcmpct hne f

theorem brouwer_fixedPoints_nonempty {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    (Function.fixedPoints f).Nonempty := by
  exact brouwer_fixed_point_isFixedPt s hcvx hcmpct hne f

end ProjectiveFaces.Topology
