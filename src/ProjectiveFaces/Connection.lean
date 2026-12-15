module

public import ProjectiveFaces.Connection.LinearODE
public import ProjectiveFaces.Connection.Gauss
public import ProjectiveFaces.Connection.Curve
public import ProjectiveFaces.Connection.Span
public import ProjectiveFaces.Connection.Examples

/-!
# Gauss equations, curvature and the transported chord span

Exports for the chord lemma (Lemma 7.6 of the paper):

* `Connection.gauss`, `Connection.gauss_plane`: the curvature identity. For the correction `G`
  with `D³f + Λ_B(G) = 0`, the shape operator `Sₙ x` of the sheared normal complement satisfies
  `B(y, Sₙ x) ∈ B(x, V)` for `n = B(x, x)`; in model coordinates `Sₙ x ∈ Σₙ`.
* `Connection.gauss_tangent`, `Connection.gauss_normal`: the Gauss and Weingarten formulas
  (the paper's display after Lemma 7.5).
* `Connection.stableSpan`: along a geodesic of the sheared connection, the chord of the graph modulo
  the initial tangent space lies on the line `ℝ B(x, x)`, `x` the initial velocity.
* `Connection.linear_exists`, `Connection.linear_unique`: linear differential systems with
  continuous coefficients on a compact interval.
-/
