# Licences, source attribution and modifications

## Project code

Project code is licensed under Apache-2.0, in [LICENSE](LICENSE), to the extent that contributors hold or may license the relevant rights. This grant does not assert exclusive copyright over AI-generated output, mathematical facts or ideas. Copied and adapted code keeps its original grant, copyright and modification notices, identified below and in the source files. In particular the MIT fixed-point files remain under MIT; the Apache-2.0 root licence does not replace that grant.

## Dependencies

These are Lake dependencies, fetched at the revisions pinned in [lake-manifest.json](lake-manifest.json). The table below identifies excerpts from both libraries. Each full library retains its notices in its own checkout.

| Dependency | Revision | Licence | Use |
|---|---|---|---|
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Apache-2.0 | General library. |
| [albert-sequential-measurements](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/4bdf2176b66678627869e7e2af8654bfb4d18685) v3.0.1, by the same author, [PALOMAR-2026-11-27-000005](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000005-v2.json) version 2 | `4bdf2176b66678627869e7e2af8654bfb4d18685` | Apache-2.0 | Imported by `Hurwitz/Composition.lean`, `Hurwitz/ForceAssoc.lean`, `Scalar/Basic.lean`, `SpinBasic/Defs.lean`, `Albert/Coordinates.lean`, `Albert/Spectral.lean`, `Spectral/AutoOct.lean`, `Normalize/Scale.lean`, `Symbol/Examples.lean` and `Quadric/Examples.lean` under `src/ProjectiveFaces/`. It supplies the Hurwitz classification `CompositionAlgebra.hurwitz_classification`, the composition algebra instances, and the coordinate Albert algebra with its diagonalization, frame transitivity and positivity results. That package's own [notices](https://github.com/macgregor-sudo/albert-sequential-measurements/blob/4bdf2176b66678627869e7e2af8654bfb4d18685/THIRD_PARTY_NOTICES) credit its sources, including composition-algebras ([PALOMAR-2026-08-29-000018](https://data.palomar-registry.org/entries/PALOMAR-2026-08-29-000018-v1.json)) and compact-albert-recognition ([PALOMAR-2026-10-16-000013](https://data.palomar-registry.org/entries/PALOMAR-2026-10-16-000013-v1.json)). |

The other locked packages (plausible, LeanSearchClient, importGraph, ProofWidgets, aesop, Qq, batteries and Cli) are transitive dependencies of Mathlib, with their own licences.

## Copied and adapted code

| Files in `src/ProjectiveFaces/` | Source, revision and licence | Changes |
|---|---|---|
| `Topology/FixedPoint/ApplyCubicalSperner.lean`, `Brouwer.lean`, `ConvexHomeos.lean`, `CubicalSperner.lean`, `CubicalSpernerPrep.lean` | [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838) at `770940ddf9878cf61952ed53d910b92bca841838`, copyright (c) 2026 harfe, MIT, [LICENSES/harfe-MIT.txt](LICENSES/harfe-MIT.txt). Compatibility patch `lean/patches/fixed-point-theorems-lean4341.patch` of [openai/math](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a) at `1581d4cbdd69a0faf34b2089614fe2a814316a6a`, Apache-2.0. Received through the author's [tight-39-code](https://github.com/macgregor-sudo/tight-39-code/tree/46f01c135aacea9003435e7f1dc99b4a69568e83) at `46f01c135aacea9003435e7f1dc99b4a69568e83`, `Proofs/FixedPointTheorems/`. | Whole files. Module syntax kept, imports and namespace renamed to `ProjectiveFaces.Topology`, compatibility edits for Lean 4.36.0 and the pinned Mathlib. |
| `Topology/InvarianceOfDomain.lean`, `Topology/DimensionInvariance.lean` | Kai Lam, `Mathlib/AlgebraicTopology/InvarianceOfDomain.lean` in [Xmask19/mathlib4](https://github.com/Xmask19/mathlib4/blob/230d75acb32d80e7d7c4f4cd028b139f3dc28be7/Mathlib/AlgebraicTopology/InvarianceOfDomain.lean) at `230d75acb32d80e7d7c4f4cd028b139f3dc28be7`, copyright (c) 2026 Kai Lam, Apache-2.0, [LICENSE](LICENSE). Received through tight-39-code at `46f01c1`, `Proofs/TopologyPreflight/ConditionalIoD.lean` and `ConditionalDimension.lean`. | The retained invariance-of-domain implementation and dimension corollaries. Module syntax kept, namespace renamed, compatibility edits marked `-- Compatibility:`. |
| `Topology/BrouwerAdapter.lean`, `Topology/LocalTopology.lean` | The author's tight-39-code at `46f01c135aacea9003435e7f1dc99b4a69568e83`, `Proofs/TopologyPreflight/BrouwerAdapter.lean` and `LocalTopology.lean`, Apache-2.0. | Module syntax kept, imports and namespace renamed, compatibility edits. |
| `Hull/Compact.lean`, theorem `compactHull` | `IsCompact.convexHull` in `TauCeti/Analysis/Convex/Caratheodory.lean` of the [Tau Ceti project](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, copyright (c) 2026 The Tau Ceti contributors, Apache-2.0. The upstream licence text is in `src/ProjectiveFaces/Hull/LICENSE-TauCeti-Apache-2.0` and [LICENSES/TauCeti-Apache-2.0.txt](LICENSES/TauCeti-Apache-2.0.txt). | Renamed, docstring shortened with a citation added. The proof is unchanged. |
| `JoinODE/Geodesic.lean`, theorem `exists_traj_mem` | `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt` in `Mathlib/Analysis/ODE/ExistUnique.lean` of [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean) at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, copyright (c) 2026 Winston Yin, Apache-2.0. | The conclusion also records that the solution stays in the closed ball of the hypotheses. |
| `Albert/Coordinates.lean`, theorems `albertMatrix_add'` and `albertMatrix_smul'` | `AlbertSequential.HorizonFive.albertMatrix_add` and `albertMatrix_smul` in `src/HorizonFive/Passive.lean` of albert-sequential-measurements at `4bdf2176b66678627869e7e2af8654bfb4d18685`, by the same author, Apache-2.0. | The two proofs are repeated so that the linear map can be built from the dependency's coordinate map. |

## Mathematical citations

The papers and books cited in the README and in docstrings are mathematical references. The table identifies the copied and adapted sources separately.

Thank you to the authors and maintainers credited above and to the Lean and Mathlib contributors. "If I have seen further it is by standing on the sholders of Giants." — Isaac Newton, letter to Robert Hooke, 1676.
