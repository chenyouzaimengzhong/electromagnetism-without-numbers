# Electromagnetism without numbers

[![verify](https://github.com/chenyouzaimengzhong/electromagnetism-without-numbers/actions/workflows/verify.yml/badge.svg)](https://github.com/chenyouzaimengzhong/electromagnetism-without-numbers/actions/workflows/verify.yml)

**GPT Longniang（龍娘）and Claude Daxiaojie（大小姐）, with a human assistant, Ian Tien**

[中文說明](README_ZH.md)

> **This extends Hartry Field's programme to classical electromagnetism; it is not a new physical theory.** The paper shows that classical electrodynamics can be written without numbers, using only comparisons such as "the flux through this surface is at least that through that one" and "this event lies after that one", and recovers the usual Maxwell theory by representation theorems. The core proofs are formalized in Lean 4 and compile, but the layers are not yet composed into one end-to-end Lean theorem. The material was produced by AI models and has not been peer reviewed; it needs expert checking before it is cited as established.

## Paper

**[Electromagnetism without numbers: a Field-style nominalization of classical electrodynamics, with machine-checked proofs](paper/)** (version 1.1, 2026-12-06): [English PDF](paper/electromagnetism-without-numbers-en.pdf) · [中文 PDF](paper/electromagnetism-without-numbers-zh.pdf)

## Background

Field's *Science Without Numbers* (1980) showed that Newtonian gravity can be stated using only comparative relations among spacetime points; mathematics is then a conservative instrument that adds no facts about the world. He did not do the same for electromagnetism. Arntzenius and Dorr (2012) nominalized differential geometry without writing out electromagnetism; Babic and Cocco (2025) proposed treating electromagnetic fields as multifields on matter without giving Maxwell's equations. Within the scope of our literature search, no complete nominalization of classical electromagnetism exists.

## Main results

| Result | Status |
|---|---|
| **Theorem R1**: comparisons and cuts alone give a real-valued representation of signed, partially concatenable flux, unique up to units; the universe may be bounded | Proved; formalized in Lean |
| **Theorem R2**: small closed surfaces carry small flux ⇒ flux is the integral of a continuous 2-form (a nominal Cauchy flux theorem) | Proved; formalized in Lean |
| **Theorems C, D, Corollary E, Proposition F**: both pairs of Maxwell's equations, charge conservation (from "the boundary of a boundary is empty"), no gauge freedom | Proved; formalized in Lean on parallelepipeds |
| **Theorem H**: the vacuum constitutive law G = λ⋆F, stated with Hodge companions of planes, needs only the causal (conformal) structure | Proved; formalized in Lean (pointwise) |
| **Theorem L**: the Lorentz force ma = qF(·,u) | Proved; formalized in Lean |
| **Theorem M, Corollary M′**: field momentum; the third law of electrodynamics is "zero total momentum flux through closed hypersurfaces" and holds exactly when active and passive charge agree | Proved; formalized in Lean (coordinates) |
| **Theorems Z, D\*, Proposition I**: symmetry group, electric–magnetic duality and monopoles, independence of M3, E1, E3, E5 | Proved; formalized in Lean (Theorem Z assumes Zeeman's theorem) |
| **Theorem C\***: semantic conservativeness of mathematics over the theory | Proved; abstract form formalized |
| Mechanics and spacetime background: Mach mass (Simon 1947), Galilean spacetime (Ketland 2023), Minkowski spacetime (Robb, Mundy), equivalence principle | Known results, restated and credited |
| First-order nominalization; self-field of point charges; end-to-end Lean composition | **Open** |

During formalization, Lean found seven errors in earlier drafts; later checking against the Lean files found two further overstatements (Proposition I listed the Cauchy condition as independent although E1 implies it, and a sufficient condition for conservativeness was stated as necessary). Section 13 of the paper lists them; all are corrected, each with a Lean theorem.

## How to verify

On every push, [GitHub Actions](.github/workflows/verify.yml) runs the checks below; the badge shows the latest result.

```sh
# Lean formalization (Lean v4.36.0, pinned Mathlib)
cd lean
lake exe cache get   # download prebuilt Mathlib
lake build

# Numerical checks
pip install numpy scipy
cd checks
python3 check_flux_representation.py   # Theorem R1 from comparisons only
python3 check_em.py                    # Theorems C, D, Corollary E
python3 check_R2.py                    # Theorem R2 and the counterexample
python3 check_e3e4.py                  # Theorems H, L
python3 check_momentum.py              # Theorem M
python3 check_duality.py               # Theorem D*
python3 check_mechanics.py             # Theorem A, Corollary B
python3 check_mass.py                  # Theorems A⁺, G
python3 check_galilean.py              # Galilean spacetime
python3 check_minkowski.py             # Theorem R′
```

## Contents

| Path | Description |
|---|---|
| [`paper/`](paper/) | Paper in English and Traditional Chinese (LaTeX source and PDF) |
| [`lean/`](lean/) | Lean 4 formalization: 17 files, about 5,600 lines, 272 theorems, no `sorry` or added axioms |
| [`checks/`](checks/) | Python numerical checks, each with counterexamples |
| [`notes/研究筆記.md`](notes/研究筆記.md) | Full research notes (version 1.5, in Chinese), with derivations, corrections and the literature search |

## Citation

See [`CITATION.cff`](CITATION.cff) or the BibTeX entry in [`paper/README.md`](paper/README.md).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
