# On Hurwitz's theorem and the faces of a convex body

A disc and the region $`x^4+y^4\le 1`$ have isomorphic face lattices. Apart from the empty face and the whole body, their faces are the boundary points. No affine map takes one body onto the other. When the faces of a compact convex body form the lattice of subspaces of a projective plane with at least three points on each line, the dimension alone determines the body up to affine isomorphism. The four models, of dimensions 5, 8, 14 and 26, consist of trace-one positive Hermitian matrices of order three over the real numbers, complex numbers, quaternions and octonions. In projective dimension $`r\ge3`$ the matrices have order $`r+1`$ and only the first three algebras occur. Projections from the vertices of a projective triangle give a bilinear map that multiplies lengths, and Hurwitz's theorem limits its dimension to 1, 2, 4 or 8.

This repository formalizes Robert R. MacGregor's paper *On Hurwitz's theorem and the faces of a convex body*, [Hexagon 2612.02236](https://hexagonmath.org/abs/2612.02236v1), in Lean 4. The [v1.0.0 release](https://github.com/macgregor-sudo/projective-face-lattices/releases/tag/v1.0.0) includes the PDF and TeX source, `macgregor-faces-of-a-convex-body.pdf` and `macgregor-faces-of-a-convex-body.tex`. The numbering below follows the paper.

[comparator.json](comparator.json) selects seven theorems for one comparison. The [statement file](src/ProjectiveFacesTargets/Challenge.lean) imports only Mathlib and includes the definitions used in the statements. The [solution file](src/ProjectiveFacesTargets/Solution.lean) proves the same statements by applying the [library](src/ProjectiveFaces) declarations in the last column below. The [coverage table](docs/PAPER-COVERAGE.tsv) gives the full declaration names and scope for all 51 numbered items, including the definitions and examples. Theorems C and D of the introduction restate Theorems 6.1 and 7.1.

| Paper | Compared declaration | Library declaration |
| --- | --- | --- |
| Theorem A | `ProjectiveFacesTargets.projectiveFaces` | `ProjectiveFaces.Global.projectiveFaces` |
| Theorem B | `ProjectiveFacesTargets.modularIffFreeJoin` | `ProjectiveFaces.Global.modularIffFreeJoin` |
| Proposition 9.1 | `ProjectiveFacesTargets.closedProjective` | `ProjectiveFaces.Global.closedProjective` |
| Theorem 6.1 | `ProjectiveFacesTargets.nearbySupports` | `ProjectiveFaces.Supports.nearbySupports` |
| Proposition 6.3 | `ProjectiveFacesTargets.pencilAtPoint` | `ProjectiveFaces.Pencil.pencilAtPoint` |
| Theorem 7.1 | `ProjectiveFacesTargets.secondForm` | `ProjectiveFaces.Rigidity.secondForm` |
| Corollary 7.2 | `ProjectiveFacesTargets.pencilEverywhere` | `ProjectiveFaces.Corollary.pencilEverywhere` |

## Conventions

A convex set lies in a finite-dimensional real affine space. In Lean the space is $`\mathbb R^N`$ for some $`N`$. Dimensions, interiors and boundaries are relative to the affine hull. A face of $`K`$ is a convex subset $`F\subseteq K`$ that contains both endpoints of every segment of $`K`$ whose open segment meets $`F`$. Faces are ordered by inclusion. The empty face and $`K`$ itself are faces. Exposure by a hyperplane is not required. Two sets are affinely isomorphic when there are affine maps $`f,g`$ of the ambient spaces with $`f(K)\subseteq L`$, $`g(L)\subseteq K`$, and $`g\circ f`$ and $`f\circ g`$ the identity on $`K`$ and on $`L`$.

A projective space is given by points and lines such that two distinct points lie on exactly one line, every line has at least three points, and Veblen's axiom holds. For distinct points $`a,b,c,e`$, if the line $`ab`$ meets the line $`ce`$ then the line $`ac`$ meets the line $`be`$. A flat is a set of points containing the line through any two of its distinct points. The flats, including the empty flat, form a lattice under inclusion. Projective dimension $`r`$ means that the longest strictly increasing chain of flats has $`r+1`$ strict steps.

The four normed division algebras are realized inside pairs of real quaternions with the Cayley–Dickson product $`(a,b)(c,d)=(ac-\bar d b,\ da+b\bar c)`$ and conjugation $`(a,b)^*=(\bar a,-b)`$. The algebra $`D`$ of real dimension $`d\in\{1,2,4,8\}`$ consists of the pairs whose real coordinates after the first $`d`$ vanish. Conjugating the second quaternion carries the convention in the octonion example in the proof of Theorem 5.2 to this one.

$`\mathrm{Herm}_n(D)`$ is the set of matrices of order $`n`$ with entries in $`D`$ and $`A_{ji}=A_{ij}^*`$, with Jordan product $`A\circ B=\frac12(AB+BA)`$ and trace the sum of the real parts of the diagonal entries. The pair $`(n,d)`$ is allowed when $`d\in\{1,2,4\}`$ and $`n\ge1`$, or $`n=3`$ and $`d=8`$. The model body $`S_n(D)`$ is the set of positive elements of trace one. A Hermitian matrix $`P`$ is idempotent if $`P\circ P=P`$. For $`d\le4`$ positive means positive semidefinite, that is, $`\mathrm{Re}\sum_{i,j}\xi_i^*A_{ij}\xi_j\ge0`$ for every column $`\xi`$ over $`D`$. For the octonions it means membership in the closed convex cone generated by the squares $`X\circ X`$ of Hermitian matrices.

## Theorem A · `projectiveFaces`

Let $`K\subseteq\mathbb R^N`$ be nonempty, compact and convex. Suppose there is an order isomorphism $`h`$ from the lattice of flats of a projective space of projective dimension $`r\ge2`$ onto the lattice of all faces of $`K`$. No coordinate algebra is assumed. Then there is $`d`$ with $`(r+1,d)`$ allowed for which the following hold.

1. $`K`$ is affinely isomorphic to $`S_{r+1}(D)`$.
2. $`\dim K=r+d\,r(r+1)/2`$, written in Lean as $`2\dim K=2r+d\,r(r+1)`$.
3. For every line $`L`$ of the projective space, the relative boundary of the face $`h(L)`$ is homeomorphic to the unit sphere $`S^d`$ in $`\mathbb R^{d+1}`$.

The theorem asserts the existence of an affine isomorphism and does not prescribe its action on faces.

## Theorem B · `modularIffFreeJoin`

In the face lattice of $`K`$ the meet of two faces is their intersection and the join is the least face containing both. The lattice is modular when $`F\vee(G\wedge H)=(F\vee G)\wedge H`$ for all faces with $`F\subseteq H`$. Lift points by $`x\mapsto(1,x)`$. The set $`K`$ is the free join of $`F_0,\dots,F_{m-1}`$ when $`K`$ is the convex hull of their union, the linear spans of the lifted $`F_i`$ are independent, and their sum is the span of the lifted $`K`$.

Let $`K\subseteq\mathbb R^N`$ be nonempty, compact and convex. Its face lattice is modular if and only if $`K`$ is the free join of a nonempty finite family of nonempty faces, each of which is one of the following.

- A point.
- A compact convex set of dimension at least two whose relative boundary consists of extreme points.
- An affine copy of $`S_n(D)`$ with $`n\ge3`$ and $`(n,d)`$ allowed.

The kinds, orders and algebras may differ between factors. The restriction to all faces matters. The library constructs a compact convex body in $`\mathbb R^3`$ whose exposed faces form a modular lattice of length two while the full face lattice fails the modular law (`ProjectiveFaces.ExposedFacesExample.exposedOnly`).

## Proposition 9.1 · `closedProjective`

Let $`K\subseteq\mathbb R^N`$ be nonempty, closed and convex, with the incidence hypothesis of Theorem A for some $`r\ge2`$. Let $`\ell`$ be the dimension of the span of the lineality set, the vectors $`v`$ with $`x+tv\in K`$ for every $`x\in K`$ and every real $`t`$. Then for some $`d`$ with $`(r+1,d)`$ allowed, $`K`$ is affinely isomorphic to $`S_{r+1}(D)\times\mathbb R^{\ell}`$.

## Recognition from extreme points

In Theorem 6.1, Proposition 6.3, Theorem 7.1 and Corollary 7.2 the body $`K\subseteq\mathbb R^N`$ is nonempty, compact and convex, and its affine hull is all of $`\mathbb R^N`$, so that $`N=\dim K`$. Write $`M`$ for its set of extreme points. All submanifolds here have no boundary.

A $`C^j`$ local graph of $`M`$ at $`p`$ is a continuous linear isomorphism $`A`$ of $`\mathbb R^N`$ onto $`\mathbb R^m\times\mathbb R^b`$, an open set $`\Omega\ni0`$ in $`\mathbb R^m`$, a function $`f\colon\mathbb R^m\to\mathbb R^b`$ of class $`C^j`$ on $`\Omega`$ with $`f(0)=0`$ and $`Df(0)=0`$, and an open set $`W\ni p`$ with

$`M\cap W=\{p+A^{-1}(s,f(s)):s\in\Omega\}`$.

The set $`M`$ is an embedded $`C^j`$ submanifold of dimension $`m`$ when it has such a graph over $`\mathbb R^m`$ at each of its points.

For a $`C^2`$ graph, write $`B=D^2f(0)`$. The **first normal space** $`W_f`$ is the span of all values $`B(u,v)`$. The **pencil** $`L`$ consists of the symmetric forms $`e\circ B`$ as $`e`$ ranges over the full real dual of $`\mathbb R^b`$. These are the Hessians of the affine functions critical at $`p`$ on $`M`$. No supporting functional condition is imposed.

- **(i)** Every nonzero singular positive semidefinite form in $`L`$ has kernel of dimension $`k`$.
- **(ii)** The kernels of those forms cover $`\mathbb R^m`$.
- **(iii)** The map $`e\mapsto e\circ B`$ on the full dual is injective.

For a column $`s\in D^2`$ write $`J(s)=ss^*`$.

### Theorem 6.1 · `nearbySupports`

Fix an interior point $`c`$ of $`K`$. A normalized supporting functional is an affine function nonnegative on $`K`$, equal to one at $`c`$ and vanishing somewhere on $`K`$. Let $`\mathcal E`$ be the family of **all** normalized supporting functionals that vanish at two or more distinct points of $`M`$.

Suppose $`M`$ is a compact connected embedded $`C^2`$ submanifold of dimension $`m>0`$. Suppose some open set in $`\mathbb R^N\times\mathbb R^N`$ contains the diagonal of $`M\times M`$, and every pair of distinct points of $`M`$ in that set is a pair of zeros of some member of $`\mathcal E`$. Suppose $`\mathcal E`$ is a compact embedded $`C^1`$ submanifold of dimension $`e`$ in the space of affine functions, with the same dimension on all components. Then there is $`d`$ with $`(3,d)`$ allowed such that $`K`$ is affinely isomorphic to $`S_3(D)`$ and $`m=e=2d`$.

Conversely, take any allowed $`(3,d)`$, any affine copy $`K`$ of $`S_3(D)`$ with full affine hull, and any interior point $`c`$. Both $`M`$ and $`\mathcal E`$ are compact, connected, embedded $`C^\infty`$ submanifolds of dimension $`2d`$. Every pair of distinct points of $`M`$ is a pair of zeros of some member of $`\mathcal E`$.

### Proposition 6.3 · `pencilAtPoint`

Let $`p`$ be an extreme point of $`K`$ and $`f\colon\mathbb R^m\to\mathbb R^b`$ the map of some $`C^2`$ local graph of $`M`$ at $`p`$, with $`m\ge1`$. Suppose condition (i) holds with index $`k`$ and condition (ii) holds. The conclusions are as follows.

1. The dimensions satisfy $`m=2k`$ and $`\dim W_f=\dim\mathrm{span}\,L=k+2`$, with $`k\in\{1,2,4,8\}`$.
2. $`N\ge3k+2`$, with equality if and only if condition (iii) holds.
3. With $`d=k`$ there are a linear isomorphism $`\sigma`$ of $`\mathbb R^m`$ onto $`D^2`$ and a linear map $`\chi`$, injective on $`\mathrm{Herm}_2(D)`$ with image $`W_f`$, such that $`\chi(J(\sigma s))=\frac12B(s,s)`$ for every $`s`$.
4. If condition (iii) holds, then $`W_f=\mathbb R^b`$ and $`f(s)-\chi(J(\sigma s))=o(|s|^2)`$ as $`s\to0`$.

No part of $`M`$ beyond a neighbourhood of $`p`$ enters the conclusion.

### Theorem 7.1 · `secondForm`

Fix $`d\in\{2,4,8\}`$. Suppose $`M`$ is a compact connected embedded $`C^2`$ submanifold of dimension $`m`$. Suppose that at every point $`p`$ of $`M`$ some $`C^2`$ local graph $`f`$ has second fundamental form of type $`D`$. This means there are a linear isomorphism $`\sigma`$ of $`\mathbb R^m`$ onto $`D^2`$ and a linear map $`\chi`$, injective on $`\mathrm{Herm}_2(D)`$ with image the first normal space, such that $`D^2f(0)(s,s)=\chi(J(\sigma s))`$ for every $`s`$. The first normal space is not assumed to be the whole normal space. Then $`N=3d+2`$, $`M`$ is projectively equivalent to the set of trace-one idempotents in $`\mathrm{Herm}_3(D)`$, and $`K`$ is affinely isomorphic to $`S_3(D)`$.

Projective equivalence means a linear map, injective on the span of the lifted points $`(1,x)`$ of $`M`$ and carrying it onto the span of the idempotents, that sends each lifted point of $`M`$ to a nonzero multiple of an idempotent and reaches a nonzero multiple of every idempotent. To pass from Proposition 6.3 to this convention, double $`\chi`$, the map from Hermitian matrices to the first normal space.

### Corollary 7.2 · `pencilEverywhere`

Suppose $`M`$ is a compact connected embedded $`C^2`$ submanifold of dimension $`m>2`$. Suppose that at every point of $`M`$ some $`C^2`$ local graph satisfies conditions (i) and (ii), with the index $`k`$ allowed to depend on the point. Then condition (iii) holds in every $`C^2`$ local graph at every point, and there is $`d\in\{2,4,8\}`$ with $`m=2d`$, $`N=3d+2`$, $`M`$ projectively equivalent to the trace-one idempotents of $`\mathrm{Herm}_3(D)`$ and $`K`$ affinely isomorphic to $`S_3(D)`$.

## Scope of the formalization

Theorem A spells out nonemptiness, which follows from the incidence hypothesis. In Theorem B the free join condition records that the lifted spans add up to the whole lifted span, a consequence of the convex hull identity. In Proposition 9.1 the lineality set is already a subspace.

Choosing coordinates on the affine hull lets Proposition 5.5 and Sections 6 and 7 use ordinary interiors. The converse of Theorem 6.1 covers every full-dimensional affine copy of the model. The proof of Proposition 6.3 uses the local graph and the two kernel conditions. It needs no further information about the convex body, extremality of the point or positivity of the tangent dimension. Theorem 7.1 and Corollary 7.2 use the coordinates of local graphs. The first normal space may initially be a proper subspace of the normal space.

The [coverage table](docs/PAPER-COVERAGE.tsv) records further results and differences of scope. In this section and the proof sketches, library names omit the prefix `ProjectiveFaces`.

- Proposition 2.3 (`Pyramid.midpointMeetIff`) characterizes projective planes of faces and pyramids over strictly convex bases by two incidence conditions. Proposition 5.5 (`SupportIncidence.commonZeroIff`) characterizes the order-three models and certain pyramids by intersections of zero sets, with a unique supporting hyperplane at each boundary point of the pyramid base. The pyramid alternative disappears when the extreme points have no isolated points.
- Proposition 3.6 proves the axioms listed in the paper. Their agreement with the definition of Krauss, Schillewaert and Van Maldeghem is a comparison made in the paper. Proposition 4.8 normalizes the section of any cone linearly isomorphic to the model cone, for any linear functional strictly positive away from the vertex on that cone. A separate lemma gives the affine isomorphism of the two bodies in all allowed orders.
- Lemma 6.4 treats an abstract composition algebra. Lemma 6.5 allows an embedded manifold of class $`C^j`$ with a $`C^2`$ chart at each centre and $`C^1`$ graphs carrying the quadratic forms nearby. Lemma 7.3 uses finite-dimensional real inner product spaces. Lemmas 7.5 and 7.6 apply to smooth graphs whose Hessian has the stated type throughout an open set.

### Examples

Examples 8.2 and 8.3 give the pointwise claims at the base point. In 8.3 a different local chart gives the same Hessians there. Lean identifies the coordinate body with the trace-one positive semidefinite matrices of order four in nine real coordinates. The library does not identify that body or the unperturbed body of Example 8.4 with its definitions of $`S_4(\mathbb R)`$ and $`S_3(\mathbb R)`$, respectively. For the perturbation in 8.4 Lean rules out projective equivalence of the extreme sets and affine isomorphism of the bodies. The further exclusion of projective equivalence of the whole bodies is in the paper.

In Example 8.6 Lean gives smooth local left inverses in angle coordinates and a homeomorphism from the open Möbius band onto the family $`\mathcal E`$, an embedded smooth surface. Example 8.7 treats full-dimensional affine copies of the real and complex models of order four. Compactness of the family $`\mathcal E`$, a common supporting functional for every distinct pair and failure of $`C^1`$ embeddedness hold at every interior normalization point (`OrderFourExample.Coords.any_centre`).

In Example 8.8 the rank-one subfamily in the real case is a compact smooth embedded submanifold homeomorphic to real projective three-space. The library gives the dimensions for the product of discs, the moment-curve hull and both order-four models. It also proves the smooth change of normalization for any two interior points (`OrderFourExample.renorm_diffeo`).

## Sketch of proof

### Theorem A

`Higher.higherState` chooses $`n=r+1`$ projectively independent points. For each vertex $`e_i`$, let $`a_i`$ expose the opposite hyperplane face, normalized to one at $`e_i`$. For the lift $`x\mapsto(1,x)`$ write $`\eta(t,x)=t`$ for height. The lifted span of $`K`$ is the direct sum of the vertex lines and spaces $`X_{ij}`$ for $`i<j`$, where $`X_{ij}`$ is the common kernel of $`a_i,a_j`$ in the lifted span of the corresponding line face (`Frame.frameDecomp`). In each plane face, perspectivities from regular centres transport smoothness to every extreme point of each line face (`AllCentres.smoothOnAllLines`). Here smoothness means uniqueness of the supporting hyperplane in the affine hull of the line face. This gives linear projections from the three vertices of a triangle onto the lifted spans of the opposite sides.

On a triangle, normalize the third vertex coordinate to one. Two side coordinates $`x,y`$ determine a point by intersecting the two lines with these projections. Injectivity of each projection on the corresponding transverse line span makes the remaining side coordinate $`\mu(x,y)`$ linear in each variable (`Charts.bilinearChart`). Changing the vertex used to normalize gives positive definite quadratic forms with $`q_Z(\mu(x,y))=q_X(x)q_Y(y)`$ (`Norm.chartComposition`). Two unit vectors identify the input spaces with the output and give a unital product. Hurwitz's theorem identifies the algebra. Covering the plane by the chart and the omitted side gives all the rays through trace-one idempotents, so the cone is the positive Hermitian cone of order three (`PlaneMap.triangleConeEquiv`, used by `Glue.Ctx.tripleGlued`). The separate Theorem 4.5 (`PlaneAlgebra.triangleAlgebra`) records the product for every choice of unit vectors.

The induction (`Glue.glued_all`) starts with the first three points. Each step (`Glue.extendFrame`) adds one vertex $`e_\omega`$ at a time. Write $`x_{s\omega}`$ for the side coordinates in the new column. On extreme rays with $`a_\omega>0`$, the coordinates $`u_s=x_{s\omega}/a_\omega`$ range independently by intersecting the hyperplanes specified by the side charts (`Glue.Ctx.lastColumnFree`). After this normalization, the old block has diagonal entries $`Q_s(u_s)`$ and upper entries $`B_{st}(u_s,u_t)`$ by the triangle projections. Deletion gives the minor identities of Lemma 2.7 even when the block is zero (`Glue.Ctx.bmat_minors`). Using different pivots, `Glue.overlap` factors the entries as $`y_s(u_s)\overline{y_t(u_t)}`$ with linear isometries $`y_s`$ onto $`D`$. With three old indices, the pivot identity gives $`|\alpha|^2(\beta\gamma)=(\beta\bar\alpha)(\alpha\gamma)`$ for arbitrary elements of $`D`$. The explicit counterexample `Scalar.octWitness`, transported from `Hurwitz.octWitness`, excludes the octonions. The library also proves separately that the identity implies associativity (`Hurwitz.forceAssoc`).

For $`a_\omega>0`$ the enlarged matrix is thus a positive multiple of $`\xi\xi^*`$ with last coordinate of $`\xi`$ equal to one, and every such ray occurs. For $`a_\omega=0`$, the old block acquires a zero row and column. The two cases give all trace-one idempotents up to scale. The finite-dimensional convex hull theorem (`Hull.exactExt`) and generation of the positive cone by these idempotents give equality of cones (`Higher.coneEquiv_of_glued`). Write the matrix representing height as $`T=g(\mathrm{diag}(t_i))`$ for a Jordan automorphism $`g`$. Evaluation on $`g(E_{ii})`$ gives $`t_i>0`$. Applying $`g^{-1}`$ and then scaling each row and corresponding column by $`\sqrt{t_i}`$ converts height to trace (`Normalize.normalizeSection`). The two sections are therefore affinely isomorphic (`Higher.affIsoOn_of_coneN`). This argument includes $`r=2`$. The separate proof `Plane.planeState` uses a triangle chosen by maximization, on which height already equals the sum of the vertex coordinates.

The decomposition gives $`\dim K=n-1+d\binom{n}{2}`$ because each side space maps isomorphically onto $`D`$. Every line face lies in a plane face. Applied in this plane, the paper's Theorem 2.4 (`PlaneTopology.planeTopology`) identifies the relative boundary of the line face with its set of extreme points and gives a sphere. Its dimension is $`d`$ since the line face has dimension $`d+1`$. The proof of the plane dimension formula compares dimensions using continuous injections between open sets in both directions.

### Theorem B

Two distinct extreme points belong to the same class if their least common face contains a third extreme point. Modularity makes this an equivalence relation after adjoining equality. Finite length gives finitely many classes. The least faces containing the individual classes are the factors. The convex hull of their union is $`K`$ (`FreeJoin.modular_freeJoin`). The proof constructs this decomposition directly. The paper cites Birkhoff's decomposition and Barker's splitting theorem.

For one such factor $`F`$, let $`G`$ be the join of all the others. If $`G`$ is empty its lifted span is zero. Otherwise each maximal proper face $`D`$ of $`F`$ extends to a maximal proper face $`D\vee G`$ of $`K`$. Its exposing functional vanishes on the lifted span of $`G`$ and is positive at a lifted relative interior point of $`F`$ because modularity gives $`(D\vee G)\cap F=D`$. If a vector in both spans lay outside the cone over $`F`$, the segment to it from that interior point would leave the cone at a point in the cone over some $`D`$, where the functional would still be positive. Thus both signs of the vector lie in the pointed cone and the vector is zero (`FreeJoin.span_inf_span_eq_bot`).

A factor with one extreme point is a point. In each remaining factor the join of any two distinct extreme points contains a third, so the dimension is at least two. At lattice length two every relative boundary point is extreme. At greater length the atoms and their joins give a projective space (`Modular.projective_of_irreducible`), and Theorem A applies. Conversely, intersection with each factor identifies the face lattice of a free join with the product of the factor lattices (`FreeJoin.freeJoin_faces`). Point and strictly convex factors have length at most two. The order-three models have projective planes of faces, including the octonionic case (`ModelFaces.modelFlats`). For larger orders, the faces correspond to left subspaces of row vectors, equivalent by conjugate transpose to right subspaces of columns (`ModelFacesN.faceIsoSt`, `ModelFacesN.modelHyp4`). All factor lattices are therefore modular, hence so is their product.

### Proposition 9.1

Every point of a face is the midpoint of its two opposite translates along a lineality direction, so the face contains both translates. A complementary section $`K_0`$ is closed, convex and contains no line. It has the same face lattice, and the original set is its product with the lineality space (`Closed.linealitySplit`). If the section were unbounded, choose an unbounded face $`F`$ of least dimension. It contains distinct extreme points $`a,b`$ because the atoms are singletons and every projective flat is the join of its points. Lines parallel to $`b-a`$ cut bounded chords since either recession direction would contradict extremality. Their endpoints lie in compact proper faces, hence are convex combinations of extreme points of $`F`$. Thus a bound on the extreme points of $`F`$ would bound the chords and all of $`F`$.

Choose extreme points $`x_j`$ of $`F`$ escaping to infinity. Pass to a subsequence with $`x_j/|x_j|\to u`$. Limits of segments from any point of $`F`$ to $`x_j`$ give a ray in direction $`u`$ from that point. Take an extreme point $`q`$ outside $`F`$ if possible, and $`q=a`$ if $`F=K_0`$. The join $`G=F\vee q`$ has projective dimension at least two, so after discarding any $`x_j=q`$ the segments $`[q,x_j]`$ lie in proper line faces. Taking limits gives the ray $`q+[0,\infty)u`$ in $`G`$ and puts $`q+u`$ on its relative boundary. A maximal proper face $`B`$ of $`G`$ through $`q+u`$ contains the whole ray, since $`q+u`$ lies strictly between $`q`$ and $`q+tu`$ for every $`t>1`$. Thus $`u`$ is also a recession direction of $`B`$. The flat of $`B`$ is a hyperplane in that of $`G`$, so it meets the line through $`a,b`$. Thus $`F\cap B`$ contains a ray but is proper in $`F`$, since otherwise $`B`$ would contain $`F\vee q=G`$. This contradicts minimality (`Closed.isCompact_of_flatIso`). Theorem A applies to the compact section.

### Theorem 6.1

Compactness of $`M`$ gives a common distance bound for sharing a supporting functional, say $`\delta>0`$ (`SupportBase.nearPairs`). The points $`p\in M`$ admitting a normalized supporting functional with sole zero $`p`$ on $`M`$ and positive definite Hessian there form a relatively open dense set $`U\subseteq M`$ (`Variation.supportBoundary`). These supporting functionals lie outside $`\mathcal E`$. Separation with a small quadratic perturbation gives density. Closedness of $`\mathcal E`$ makes the supporting functionals with one zero relatively open among all normalized supporting functionals. Sending each such supporting functional to the pair consisting of its zero and itself is open in the space of normalized critical pairs by invariance of domain. Positive definiteness persists as the zero varies, giving openness of $`U`$.

At $`p\in U`$, variations of contacts and limits as two zeros coalesce show that supporting functionals in $`\mathcal E`$ through $`p`$ have singular Hessians. Among affine functions vanishing and critical there, positive semidefiniteness of the Hessian is equivalent to nonnegativity on $`K`$ (`Variation.psdCriterion`). Applying this to both signs gives (iii). Compactness of $`\mathcal E`$ gives limiting supporting functionals as the contacts coalesce in each tangent direction, yielding (ii), and counting the tangent dimension of $`\mathcal E`$ gives (i) with $`k=N-e-2`$. Proposition 6.3 now gives $`m=e=2d`$ and $`N=3d+2`$. The linear functional induced by a shared supporting functional vanishes on the normal coordinate of the other point. Duality for the cone generated by $`J(s)`$ puts that coordinate on $`\det H=0`$ (`Variation.sharedNull`).

The patches of radius $`\delta/2`$ centred in $`U`$ cover $`M`$. Every nonempty relatively open part spans the ambient affine space by density and (iii), and at each nearby centre in $`U`$ the determinant vanishes on the projection of the whole patch (`Forward.patchCover`). In Lemma 6.5, write $`H`$ for the Hermitian normal coordinate. Differentiating the moving quadrics gives a shear after which $`H^\sharp s=0`$, with $`H^\sharp`$ the adjugate of $`H`$. With $`s=(x,y)`$, a second centre supplies a linear coordinate $`w'`$ satisfying $`H_{22}w'=|y|^2`$. The block matrix with diagonal blocks $`H,w'`$ and upper-right block $`s`$ is a signed multiple of a trace-one idempotent where $`H_{22}\ne0`$. Spanning on every relatively open part makes the nonzero pivot locus dense, so closedness of the set of real multiples extends the conclusion to the whole patch (`SecondCentre.localRayEquiv`).

Trace normalization is open by invariance of domain. On overlaps the minors continue from an open set of idempotents to the whole rank-one cone (`TwoCentre.transfer`). Connectedness propagates one linear map across $`M`$, and its normalized image is open and compact in the connected idempotent manifold, hence onto (`TwoCentre.propagateRayCharts`). A common sign, the exact convex hull theorem and the trace adjustment of Proposition 4.8 give the affine isomorphism (`TwoCentre.twoCentre`).

Conversely, let $`f`$ carry an affine copy onto $`S_3(D)`$. Its extreme points correspond to trace-one idempotents. Every member of $`\mathcal E`$ is $`x\mapsto\langle f(x),R\rangle/\langle f(c),R\rangle`$ for such an idempotent $`R`$ (`ModelFaces.support_eq`). The denominator is positive by interiority, and a spectral frame gives two zeros for each $`R`$ (`Reverse.Pres.family_eq`). For any prescribed distinct pair, `ModelFaces.join` gives an idempotent orthogonal to both. The idempotent charts yield both smooth embedded manifolds, with compactness and connectedness inherited by continuous image. For $`\mathcal E`$ a linear left inverse to the unnormalized pairing followed by the scale-invariant pivot inverse recovers the chart parameters (`Reverse.modelSupports`).

### Proposition 6.3

Restricting the normal dual to the first normal space leaves the pencil unchanged (`Pencil.firstNormalForm`). Condition (ii) supplies two nonzero singular positive semidefinite members with different kernels. Their sum is positive definite, since its kernel is the intersection and would otherwise have dimension $`k`$ by (i). A congruence takes the sum to the identity. For nonzero $`v`$, the members killing $`v`$ form a line (`Kernels.kernelLine`).

Take a nonzero singular positive semidefinite member killing this vector. A small perturbation by any other member killing $`v`$ stays positive definite on the orthogonal complement of the original kernel. A negative minimum eigenvalue would have multiplicity $`k`$ by (i) after shifting by a scalar matrix. Its eigenspace together with $`v`$ would then meet that positive subspace nontrivially. Thus the perturbation remains positive semidefinite, and two such members sharing $`v`$ are proportional by `Kernels.proportional_of_common_kernel`. Hence if $`Q`$ is singular positive semidefinite and nonzero, $`Q-\lambda I`$ at an eigenvalue must be semidefinite. Only the eigenvalues $`0`$ and the maximum $`q`$ occur. The complementary kernels of $`Q`$ and $`qI-Q`$ both have dimension $`k`$, giving $`m=2k`$ (`Halving.complementaryKernels`).

The traceless members square to scalars and satisfy Clifford relations. For a traceless involution, evaluation at a unit vector in its positive eigenspace identifies the off-diagonal part of the pencil with the negative eigenspace. Surjectivity uses (ii). The resulting bilinear map between $`k`$-dimensional spaces multiplies lengths (`Clifford.pencilCore`). Hurwitz's theorem and the trace pairing give $`k\in\{1,2,4,8\}`$ and the coordinates on the first normal space (`Clifford.firstNormalType`, `Pencil.caseBridge`). Both the pencil and first normal space have dimension $`k+2`$. Since $`N=m+b`$ and (iii) means the first normal space fills $`\mathbb R^b`$, the dimension bound and equality criterion follow. Taylor's theorem gives the expansion (`Jet.graphTaylor`).

### Theorem 7.1

Split off the first normal space at one point. Nearby, the remaining Hessian components factor through the first as $`C=\alpha B`$. The two components satisfy a smooth system with injective linearized symbol (`Symbol.tensorSystem`). Local $`L^2`$ bounds on iterated differences on nested balls, Plancherel and Fourier inversion give smoothness (`Regularity.injectiveEllipticSmooth`). Symmetry of third derivatives forces $`D\alpha=0`$ since $`d\ge2`$. Thus every nonempty open part of a small patch spans the same $`(3d+2)`$-dimensional affine space. The spaces agree on overlaps, and connectedness and Krein–Milman give $`N=3d+2`$ (`Reduction.smoothReduction`).

In a reduced graph, differentiating the determinant identity gives the unique smooth field $`G`$ satisfying $`D^3 f+\Lambda_B(G)=0`$ (`Parallel.uniqueShear`). It makes $`B`$ parallel. Picard–Lindelöf and a contraction for the endpoint map join distinct nearby $`a,b`$ by a geodesic with initial velocity $`x`$ (`JoinODE.smallEndpoints`). A curvature identity and parallel transport give a linear differential inequality for the components of the transported vectors transverse to the initial tangent space and the normal $`B(a)(x,x)`$. These components start at zero and remain zero by Grönwall's inequality (`Connection.stableSpan`). Thus the chord modulo the initial tangent space satisfies $`f(b)-f(a)-Df(a)(b-a)\in\mathbb R\,B(a)(x,x)`$ (`Chords.chords`). The determinant in the model coordinates at $`a`$ vanishes on this projection since $`\det J(s)=0`$. The resulting patches satisfy Lemma 6.5 (`Rigidity.patchCover`), giving both equivalences.

### Corollary 7.2

Proposition 6.3 gives $`m=2k`$ at each point, so $`k=m/2`$ is constant and belongs to $`\{2,4,8\}`$ because $`m>2`$. Doubling $`\chi`$ gives the type hypothesis of Theorem 7.1 (`Corollary.typeOfPencil`). Its conclusion $`N=3d+2`$ gives (iii) in the chosen graph by Proposition 6.3, and `Jet.chartIndependent` transfers (iii) to every local graph (`Corollary.pencilEverywhere`).

## Mathematical sources and code attribution

Labardini-Fragoso, Neumann-Coto and Takane ([Cones and convex bodies with modular face lattices](https://doi.org/10.1090/S0002-9939-2012-11278-X)) transferred Barker's splitting of cones to convex bodies, proved that the lines of a body whose faces form a projective plane are spheres of a common dimension (the result quoted as Theorem 2.4), found the dimensions and a face-preserving homeomorphism in the real, complex and quaternionic plane cases (Theorem 1), and proved projective equivalence with the real model in dimension five (Theorem 2). Their §6 asks whether bodies of the same dimension can give different planes and whether classical incidence determines a Hermitian section.

Barker's [Theory of cones](https://doi.org/10.1016/0024-3795(81)90310-4) asks which cones have modular face lattices, and Birkhoff's *Lattice Theory* decomposes complemented modular lattices of finite length. Krauss, Schillewaert and Van Maldeghem ([Michigan Math. J. 64 (2015)](https://doi.org/10.1307/mmj/1447878033)) and De Schepper, Krauss, Schillewaert and Van Maldeghem ([J. Algebra 521 (2019)](https://doi.org/10.1016/j.jalgebra.2018.10.039)) classify Veronesean representations of projective planes and spaces under additional tangent axioms.

[Kuiper](https://doi.org/10.1007/BF01403250) constructed tight embeddings of the four planes in dimension $`3d+2`$. The block decomposition in Proposition 6.3 follows his Lemma 5B. Niebergall and Thorbergsson identified all four in the equality case of tight immersions ([arXiv:dg-ga/9702007](https://arxiv.org/abs/dg-ga/9702007)), and Landsberg proved projective rigidity of the Cayley model and related models in the analytic category ([Compositio Math. 118 (1999)](https://doi.org/10.1023/A:1017161326705)).

Hurwitz's 1898 theorem on composition of quadratic forms, Albert's [Quadratic forms permitting composition](https://doi.org/10.2307/1968887), Baez's [The octonions](https://arxiv.org/abs/math/0105155v4), Alfsen and Shultz's [State spaces of Jordan algebras](https://doi.org/10.1007/BF02392307) and [Van Schaftingen's estimate](https://arxiv.org/abs/2302.01201v3) for injectively elliptic operators are cited in the paper at the corresponding steps. The proof of Lemma 7.3 in Lean uses an $`L^2`$ estimate proved with Plancherel's theorem.

The Lean code imports [albert-sequential-measurements](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/4bdf2176b66678627869e7e2af8654bfb4d18685) v3.0.1 ([PALOMAR-2026-11-27-000005](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000005-v2.json), version 2) as a Lake dependency. [Version 1 of the same entry](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000005-v1.json) records the earlier v2.0.0. Version 3.0.1 supplies `CompositionAlgebra.hurwitz_classification`, adapted from composition-algebras ([PALOMAR-2026-08-29-000018](https://data.palomar-registry.org/entries/PALOMAR-2026-08-29-000018-v1.json)). It also supplies the coordinate Albert algebra, octonionic diagonalization and frame transitivity, which descend from [compact-albert-recognition](https://github.com/macgregor-sudo/compact-albert-recognition/tree/40d3b344180d9ddb78aaa2876873377c1e631515) ([PALOMAR-2026-10-16-000013](https://data.palomar-registry.org/entries/PALOMAR-2026-10-16-000013-v1.json)). The proofs of two linearity lemmas in `src/ProjectiveFaces/Albert/Coordinates.lean` repeat those of `AlbertSequential.HorizonFive.albertMatrix_add` and `albertMatrix_smul` from `albert-sequential-measurements`.

The topology files `src/ProjectiveFaces/Topology/FixedPoint/*.lean`, `InvarianceOfDomain.lean`, `DimensionInvariance.lean`, `BrouwerAdapter.lean` and `LocalTopology.lean` are copied, with compatibility changes, from the author's [tight-39-code](https://github.com/macgregor-sudo/tight-39-code/tree/46f01c135aacea9003435e7f1dc99b4a69568e83) ([PALOMAR-2026-10-29-000034](https://data.palomar-registry.org/entries/PALOMAR-2026-10-29-000034-v1.json)). Those files contain harfe's fixed-point theorems (MIT) and Kai Lam's invariance of domain (Apache-2.0).

The convex hull compactness proof in `src/ProjectiveFaces/Hull/Compact.lean` is copied from [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0). The Picard–Lindelöf lemma `exists_traj_mem` in `src/ProjectiveFaces/JoinODE/Geodesic.lean` adapts a proof in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean) to record that the trajectory stays in a closed ball. [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) gives revisions, licences and changes. Each copied file carries its own notice.

The following earlier packages by the author are cited for context. This repository takes no code directly from them.

- [albert-frame-triple-invariants](https://github.com/macgregor-sudo/albert-frame-triple-invariants/tree/dd06ef5d423a0e4a5d814d2c221e999b98887ee1) ([PALOMAR-2026-09-13-000001](https://data.palomar-registry.org/entries/PALOMAR-2026-09-13-000001-v1.json)) on frames in the split Albert algebra.
- [cartan-cubic-planes](https://github.com/macgregor-sudo/cartan-cubic-planes/tree/38a79db212924d3f85f38d86277330d833f8c83f) ([PALOMAR-2026-11-27-000073](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000073-v1.json)) on Cartan's cubics and the Hurwitz algebras.
- [quaternionic-mub-bound](https://github.com/macgregor-sudo/quaternionic-mub-bound/tree/12f6e508223a02fe465e4fb7f0c8e454daf720f3) ([PALOMAR-2026-12-10-000057](https://data.palomar-registry.org/entries/PALOMAR-2026-12-10-000057-v1.json)) on quaternionic unbiased bases.
- [finite-quantum-memory](https://github.com/macgregor-sudo/finite-quantum-memory/tree/cfa30b0baf15776a75eb6007e1189391b1891b56) ([PALOMAR-2026-12-11-000005](https://data.palomar-registry.org/entries/PALOMAR-2026-12-11-000005-v1.json)) on cones of squares in Jordan algebras.

## Lean verification and licence

The project uses Lean 4.36.0, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the other dependencies pinned in [lake-manifest.json](lake-manifest.json). With the checked-in toolchain, run `lake exe cache get`, `lake build` and `lake build ProjectiveFacesTargets.Solution` in a checkout. [comparator.json](comparator.json) selects the seven declarations named above and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. The statement file contains intentional proof placeholders and the proof file contains the proved counterparts. To check the axioms, import `ProjectiveFacesTargets.Solution` and run `#print axioms` on each of the seven declarations. As a negative control, the same query in a file importing `ProjectiveFacesTargets.Challenge` reports `sorryAx`, which the comparison rejects in a proof.

Robert R. MacGregor directed the work. Except for attributed material, the text, mathematics, proofs and Lean code were generated by Anthropic Claude Fable 5.2 and Opus 5.5, OpenAI Astra 6.3 and Sol 6.2, and Google Gemini 4 Carbon and Neon, and have not been understood without AI interpretation. [ORCID 0009-0003-1734-8054](https://orcid.org/0009-0003-1734-8054)

The software is licensed under [Apache-2.0](LICENSE). Copied files keep their original licences as listed in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
