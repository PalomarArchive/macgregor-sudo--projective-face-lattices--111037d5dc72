module

public import ProjectiveFaces.LocalSmooth.Defs
public import ProjectiveFaces.LocalSmooth.Main
public import ProjectiveFaces.LocalSmooth.Examples

/-!
# Smoothness from local L² bounds on iterated differences

`ProjectiveFaces.LocalSmooth.Defs` defines the hypothesis `LocalDiffBound`;
`ProjectiveFaces.LocalSmooth.Main` proves `smoothOfLocalDifferences` from the Fourier argument
(`Fourier`), the Leibniz rule for differences (`Leibniz`), the compactness step (`Cover`) and the
cutoff (`Cutoff`); `Examples` holds non-vacuity checks.
-/
