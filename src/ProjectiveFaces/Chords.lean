module

public import ProjectiveFaces.Chords.Chords
public import ProjectiveFaces.Chords.Examples

/-!
# Chords along a joining geodesic (Lemma 7.6)

Exports:

* `Chords.geodesicChords`: around each point of the reduced smooth graph, any two nearby points are
  joined by a geodesic of the connection `∇ₓY = ∂ₓY − G B(x, Y)` whose chord modulo the initial
  tangent space lies on the line `ℝ B(x, x)`, `x` the initial velocity.
* `Chords.chords`: the same with `G` supplied by Lemma 7.5, keeping only the chord equation.
-/
