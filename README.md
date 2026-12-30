# An interacting conformal quantum field theory from a critical three-dimensional lattice model

Xulei Sun, Yale University · xulei.sun@yale.edu

[Paper](main.pdf) · [LaTeX source](main.tex) · [Lean statements](lean/ConformalQFT/Statement.lean) · [Proofs](lean/ConformalQFT/MainTheorem.lean) · [Numerical checks](checks/reflection_and_lattice.py) · [Reference output](checks/reference/reflection_and_lattice.txt)

For sufficiently small positive ε the critical long-range lattice model with kinetic operator (−Δ) raised to (3 + ε)/4 and one-site quartic coupling 0 < g < g₀ has a unique tempered Gibbs state. The upper bound g₀ is independent of ε. Theorem 1.3 identifies the limit of the rescaled field through all real magnifications. Theorems 1.1 and 1.2 give reflection positivity, Wightman reconstruction in 2 + 1 dimensions and bounds on the radial dilation spectrum. The scalar is non-Gaussian. The spectral bounds exclude a local conformal stress tensor with the translation Ward identity in Section 3.6.

## Relation to the continuum paper

[Conformal invariance of the critical three-dimensional long-range φ⁴ field](https://doi.org/10.5281/zenodo.25648779), cited as P, constructs the critical Euclidean law from smooth cutoffs and proves Möbius covariance. The present paper uses that theorem and the estimates collected in Appendix A. It constructs reflection-positive approximations and connects the same law to the fractional lattice Laplacian. Appendix B lists the notation.

The citation and page numbers in Appendix A refer to the 52-page edition. The [continuum library](lean/phi4) included here accompanies version 3 of the continuum paper by Xulei Sun and Yang Chen. Its [main theorem](lean/phi4/ConformalPhi4/MainTheorem.lean) and [one-step estimates](lean/phi4/ConformalPhi4/BMS/Estimates.lean) are proved in Lean.

## Lean theorems

[`ConformalQFT.main : ConformalQFT.MainStatement`](lean/ConformalQFT/MainTheorem.lean) proves all three results for the same law, moment densities and positive ε threshold. The [statement file](lean/ConformalQFT/Statement.lean) gives the quantifiers. Each of the following declarations also includes the [continuum construction](lean/ConformalQFT/Definitions.lean) and has no hypotheses.

| Paper | Lean declaration | Content |
|---|---|---|
| Theorem 1.1 | `ConformalQFT.theorem1_1` | [Reflection positivity](lean/ConformalQFT/Definitions.lean) for complex square-integrable functions measurable on either open side of any affine hyperplane, up to null sets. |
| Theorem 1.2 | `ConformalQFT.theorem1_2` | [Euclidean axioms and analyticity](lean/ConformalQFT/OSDefinitions.lean), [Wightman reconstruction and conformal action](lean/ConformalQFT/Spacetime.lean), failure of the generalized free pairing formula, [both radial bounds](lean/ConformalQFT/RadialDefinitions.lean) and [stress tensor exclusion](lean/ConformalQFT/StressDefinitions.lean). |
| Theorem 1.3 | `ConformalQFT.theorem1_3` | [Critical lattice limit](lean/ConformalQFT/LatticeDefinitions.lean) with the quartic interval fixed before ε, both phases, uniqueness among all tempered Gibbs states, divergent susceptibility, zero magnetization and weak convergence through positive real scales. |

### Conventions and proof differences

* The proof derives Theorem 1.1 from [site reflections in free lattice boxes](lean/ConformalQFT/LatticeReflection.lean) and Theorem 1.3. The [time-circle](lean/ConformalQFT/Circle.lean) and [twisted Gaussian](lean/ConformalQFT/PositiveBox.lean) arguments from Section 2 are auxiliary results.
* The [Wightman construction](lean/ConformalQFT/Wightman.lean) uses vacuum products on a dense polynomial domain, holomorphic tube vectors and distributional boundary values. The [translation spectrum](lean/ConformalQFT/WightmanSpectrum.lean) is expressed by the spectral measures of individual vectors. The proof [integrates the local action](lean/ConformalQFT/WightmanCover.lean) along paths starting at the identity and proves invariance under homotopies fixing the endpoints. [Local covariance](lean/ConformalQFT/WightmanCovariance.lean) is stated for transformed test densities.
* The two inequalities in (1.2) are [norm bounds](lean/ConformalQFT/RadialGap.lean) on the self-adjoint dilation semigroup, with decay exponents Δ − 1/50 and 2Δ + 2 − 2/50. The [stress tensor argument](lean/ConformalQFT/Stress.lean) rules out a mixed three-point function with the stated tensor symmetries, the reflection-positivity bound against scalar pairs and the spherical translation flux identity of Section 3.6.
* On the shifted frequency grid, Lean uses `+π` for the endpoint represented by `−π` in Section 4.2. These give the same lattice character. In Section 4.6, agreement of the compact shift with the twisted translation “at all sites” holds on the fundamental box for sufficiently large period. Its extension to the full lattice uses [signed periodization](lean/ConformalQFT/TwistWrapLocal.lean).
* The [coupling interval](lean/ConformalQFT/MovingTuning.lean) is chosen before the upper bound on ε. To compare the continuous decompositions in Section 4.6, the proof uses a [positive intermediate covariance](lean/ConformalQFT/BridgePositive.lean). Switching at the first or the last step gives the same finite integral. Two translations of the final field control the mass; [the source comparison](lean/ConformalQFT/BridgeIdentification.lean) identifies the limiting Laplace transform.
* The [criticality proof](lean/ConformalQFT/TwistCritical.lean) uses the [identification of the symmetric state and uniqueness](lean/ConformalQFT/SpinUniqueness.lean) for this model. [Sharpness](lean/ConformalQFT/SpinSharpLimit.lean) is proved at fixed quartic coupling: zero spontaneous magnetization at one mass implies finite susceptibility at every larger mass. The [scaling limit](lean/ConformalQFT/SpinScaling.lean) tests weak convergence against all bounded continuous functions on the real Schwartz dual with its weak-* topology.

## Building and auditing the Lean proofs

Use Lean 4.33.0 through Elan and the dependencies pinned in [lake-manifest.json](lean/lake-manifest.json), including Mathlib v4.33.0. Both project libraries are supplied as source. With Elan and Lake installed, the standard build from the repository root is:

```sh
cd lean
lake build
lake env lean -j1 Axioms.lean
```

For the bounded-parallel build used for timing, use Python 3.9 or later and precompiled dependencies. Place or link Mathlib and its dependencies at `lean/.lake/packages`, and the build of the included continuum library at `lean/phi4/.lake/build`. If only Mathlib and its dependencies are precompiled, run these commands from `lean/` first:

```sh
mkdir -p phi4/.lake
ln -s ../../.lake/packages phi4/.lake/packages
python3 phi4/build.py -j 4
```

With those dependencies in place and `lean/.lake/build` absent, run from `lean/`:

```sh
python3 build.py -j 4
```

The [build script](lean/build.py) checks that the top-level import covers the whole QFT library, compiles the modules in dependency order and runs [Axioms.lean](lean/Axioms.lean). The audit checks the transitive axioms of each declaration, including private and generated declarations, in both the QFT modules and the continuum modules they import. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. To repeat just the audit, run `python3 build.py --audit-only`.

### Clean build results

Both runs used Linux, four CPU cores and a 54 GB memory allocation. Each started with an empty QFT build directory. The second run used a separate copy of this repository and the Python command above. Mathlib and the continuum library were precompiled. The continuum sources used for the second run matched the bundled sources byte for byte. The times exclude dependency builds.

| Run | QFT compilation | Axiom audit |
|---|---:|---:|
| Local project | 2754.83 s | 7.41 s |
| Copy of this repository | 2545.09 s | 7.38 s |

Both runs produced the same [audit report](lean/axioms.txt). Each run checked the following declarations and found **zero violations**.

| Library | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| `ConformalQFT` | 891 | 11,906 | 9,632 |
| `ConformalPhi4` (imported modules) | 1,833 | 35,461 | 25,332 |

All four entry points depend on exactly `propext`, `Classical.choice` and `Quot.sound`.

Each build emitted one linter warning: the section instance `[NeZero P.L]` is unused in [`append_law`](lean/ConformalQFT/BridgePrefix.lean#L79).

## Reading and building the paper

Open [main.pdf](main.pdf) directly, or build the self-contained source with pdfLaTeX. The distributed PDF was built with TeX Live 2024. From the repository root run

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## Reproducing the checks

The tested environment was Linux x86-64 with CPython 3.11.11, NumPy 2.3.5, SciPy 1.17.1 and mpmath 1.3.0. Use an environment with these packages installed. To set up a fresh environment and compare the complete output, run

```sh
python3.11 -m venv .venv
.venv/bin/python -m pip install numpy==2.3.5 scipy==1.17.1 mpmath==1.3.0
.venv/bin/python -I checks/reflection_and_lattice.py > actual.txt
cmp checks/reference/reflection_and_lattice.txt actual.txt
```

All checks are deterministic. The program sets the BLAS and OpenMP thread counts to one. One timed run in a separate copy took 1.47 seconds of wall time and matched the reference byte for byte. Small differences in the last digits can occur with different numerical libraries. The assertions in the script test the numerical tolerances.

* Gaussian quadrature checks the action on four Wick polynomials, a strip mass derivative and the first bulk mass derivative.
* A six-variable integral tests reflected matrices of five characters and their response to a quadratic perturbation. The strip and finite-dimensional examples are supplementary diagnostics. The proof in Section 2 uses smoothing parallel to the reflection plane.
* Resolvent quadrature and Fourier inversion check the Stieltjes identity and the finite range of the Chebyshev polynomials used in Section 4.1.

The sample values of ε illustrate identities. The paper gives existence bounds on ε and g₀ without numerical thresholds.

## Licenses

Copyright 2026 Xulei Sun. The [paper and its source](LICENSE-paper.md) are licensed under CC BY 4.0. All other files are licensed under the [Apache License 2.0](LICENSE).
