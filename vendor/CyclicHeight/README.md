# Cyclic height inequality

This directory contains the 570 Lean source modules used by the proof for
placement 2110 in Erdős problem 699. It includes the spectral inequality, its
cyclic specialization and the finite prime-sum lemmas.

The proofs come from [OpenAI's mathematics repository](https://github.com/openai/math)
via the [Lean 4.36.0 port by Bhavik Mehta](https://github.com/b-mehta/OpenAIproofs/tree/3a83dd7b2f8c75e6f79ed946f42bc19884ffd0f7).
The upstream commit is `3a83dd7b2f8c75e6f79ed946f42bc19884ffd0f7`. See the
[upstream changes](https://github.com/b-mehta/OpenAIproofs/blob/3a83dd7b2f8c75e6f79ed946f42bc19884ffd0f7/CHANGES.md)
and the included [Apache 2.0 license](LICENSE). Original attribution comments
are preserved.

## Local build

The local Lake package uses the same Mathlib v4.37.1 as the main project.
The module roots are `OAI.NumberTheory.Beal.SpectralBound.Inequality`,
`OAI.NumberTheory.Beal.Cyclic.Bridge`, `OAI.NumberTheory.Beal.Cyclic.LocalEstimate`
and `OAI.NumberTheory.Beal.Cyclic.PrimeSum`. Only their transitive source
dependencies are included. There are no precompiled objects or binary proof
certificates in this directory.

## Port changes

Compared with the pinned port, the files below have local changes to compile
with Lean and Mathlib 4.37.1. Each has a notice at the end. The project-specific
specialization and application to binomial coefficients are in
[the main proof library](../../Erdos699/EightCyclicClosure.lean).

* [OAI/NumberTheory/ABC/Witt/Vec.lean](OAI/NumberTheory/ABC/Witt/Vec.lean)
* [OAI/NumberTheory/Beal/Calibration/MoveCosts.lean](OAI/NumberTheory/Beal/Calibration/MoveCosts.lean)
* [OAI/NumberTheory/Beal/Calibration/TaperThermal.lean](OAI/NumberTheory/Beal/Calibration/TaperThermal.lean)
* [OAI/NumberTheory/Beal/Degree/Gain.lean](OAI/NumberTheory/Beal/Degree/Gain.lean)
* [OAI/NumberTheory/Beal/Frobenius.lean](OAI/NumberTheory/Beal/Frobenius.lean)
* [OAI/NumberTheory/Beal/Gauss/Interpolate.lean](OAI/NumberTheory/Beal/Gauss/Interpolate.lean)
* [OAI/NumberTheory/Beal/JetBounds/Cover.lean](OAI/NumberTheory/Beal/JetBounds/Cover.lean)
* [OAI/NumberTheory/Beal/Jets/FontaineDual.lean](OAI/NumberTheory/Beal/Jets/FontaineDual.lean)
* [OAI/NumberTheory/Beal/NeutralSubstitution/Gap.lean](OAI/NumberTheory/Beal/NeutralSubstitution/Gap.lean)
* [OAI/NumberTheory/Beal/NeutralSubstitution/RowRealization.lean](OAI/NumberTheory/Beal/NeutralSubstitution/RowRealization.lean)
* [OAI/NumberTheory/Beal/NeutralSubstitution/Tile.lean](OAI/NumberTheory/Beal/NeutralSubstitution/Tile.lean)
* [OAI/NumberTheory/Beal/Profile/RasterLaws.lean](OAI/NumberTheory/Beal/Profile/RasterLaws.lean)
* [OAI/NumberTheory/Beal/SpectralBound/Markers.lean](OAI/NumberTheory/Beal/SpectralBound/Markers.lean)
* [OAI/NumberTheory/Beal/Width/Core.lean](OAI/NumberTheory/Beal/Width/Core.lean)
* [OAI/NumberTheory/Beal/Width/Gradient.lean](OAI/NumberTheory/Beal/Width/Gradient.lean)
* [OAI/NumberTheory/Beal/WindowPrice/Test.lean](OAI/NumberTheory/Beal/WindowPrice/Test.lean)
* [OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Amp.lean](OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Amp.lean)
* [OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Soft.lean](OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Soft.lean)
* [OAI/NumberTheory/Transcendence/Arith/Geometry/MinimaBasic.lean](OAI/NumberTheory/Transcendence/Arith/Geometry/MinimaBasic.lean)
* [OAI/NumberTheory/Transcendence/Arith/Place/Infinity.lean](OAI/NumberTheory/Transcendence/Arith/Place/Infinity.lean)
* [OAI/NumberTheory/Transcendence/Arith/Place/Value.lean](OAI/NumberTheory/Transcendence/Arith/Place/Value.lean)
* [OAI/NumberTheory/Transcendence/Curves/Cover/Splitting.lean](OAI/NumberTheory/Transcendence/Curves/Cover/Splitting.lean)
* [OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Extension.lean](OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Extension.lean)
* [OAI/NumberTheory/Transcendence/Shared/Compound.lean](OAI/NumberTheory/Transcendence/Shared/Compound.lean)
* [OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Coefficient.lean](OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Coefficient.lean)
* [OAI/NumberTheory/Transcendence/Shared/PolyAction/Basic.lean](OAI/NumberTheory/Transcendence/Shared/PolyAction/Basic.lean)
* [OAI/NumberTheory/Transcendence/Shared/PolyAction/Coords.lean](OAI/NumberTheory/Transcendence/Shared/PolyAction/Coords.lean)
* [OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Extraction.lean](OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Extraction.lean)
