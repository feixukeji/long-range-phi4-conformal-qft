# An interacting conformal quantum field theory from a critical three-dimensional lattice model

Xulei Sun, Yale University · xulei.sun@yale.edu

[Paper](main.pdf) · [LaTeX source](main.tex) · [Numerical checks](checks/reflection_and_lattice.py) · [Reference output](checks/reference/reflection_and_lattice.txt)

For sufficiently small positive ε the critical long-range lattice model with kinetic operator (−Δ) raised to (3 + ε)/4 and one-site quartic coupling 0 < g < g₀ has a unique tempered Gibbs state. The upper bound g₀ is independent of ε. Theorem 1.3 identifies the limit of the rescaled field through all real magnifications. Theorems 1.1 and 1.2 give reflection positivity, Wightman reconstruction in 2 + 1 dimensions and bounds on the radial dilation spectrum. The scalar is non-Gaussian. The spectral bounds exclude a local conformal stress tensor with the translation Ward identity in Section 3.6.

## Relation to the continuum paper

[Conformal invariance of the critical three-dimensional long-range φ⁴ field](https://doi.org/10.5281/zenodo.25648779), cited as P, constructs the critical Euclidean law from smooth cutoffs and proves Möbius covariance. The present paper uses that theorem and the estimates collected in Appendix A. It constructs reflection-positive approximations and connects the same law to the fractional lattice Laplacian. Appendix B lists the notation.

## Reading and building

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
