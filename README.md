---
title: FinSc-Lens-Wiki README
---

# FinSc-Lens-Wiki

**Literate Idris 2 specifications, `QTT 0` proofs, and multi-observer experimental suites for [`FinSc-Lens`](../FinSc-Lens).**

> **Overview Essay:** [Arc I.4 — Observing a Closed Universe](https://justinkelly-ie.github.io/2026/12/20/observing-a-closed-universe-without-breaking-it.html) · [Wiki & Proof Index](https://justinkelly-ie.github.io/wiki/)

## Pages & Experiment Modules

- [`LensSterlingSpec.md`](Library/Wiki/LensSterlingSpec.md) — Overview of `FinSc-Lens` and full Sterling Definition Audit across `Lenses` (`zoomTime`/`zoomSpace`, `packZoomSpec`), `Horizons`, `Measurements`, and `Lab` (`EndAudit`, `Universe` & coupled seam/reservoir runners).
- [`LensHorizonSpec.md`](Library/Wiki/LensHorizonSpec.md) — Literate walkthrough and `QTT 0 Refl` + runtime proofs covering `Observer = Time` horizons, Goh spread stream freeze-out, quenched `SupportResidue` skeletons, and exact `Proportion` / `Rotor` external readouts.
- [`LensBoundaryAudits.md`](Library/Wiki/LensBoundaryAudits.md) — Audits 1 & 3: 0D root conservation, `Dec`/`Subset` boundary guards (`InvalidMultisetTextError`, `UnbalancedVacuumSplitError`, `InvalidHorizonSpecError`), `RetroTime` freeze cutoffs, and non-interfering `ExternalLens` / `PureObservation`.
- [`LensLoadAudits.md`](Library/Wiki/LensLoadAudits.md) — Audits 4 & 5: causal `1`-hop interaction load self-trapping, equal-quadrance 2-body deflection, `c = 1` spacelike light-cone proof, anisotropic stress quadrupole, and 5-component `Universe` + bound-matter residue audit across `amp = 1` and `amp = 100`.
- [`LensResidueAudits.md`](Library/Wiki/LensResidueAudits.md) — Audits 6, 7 & 8: Goh spread streams, `SupportResidue` attractors, emergent 3D load, string-breaking threshold, `GohBound` lifetime, CP-like skew baths, plaquette collisions, and freeze-out non-collapse invariants.
- [`LensFrameAudits.md`](Library/Wiki/LensFrameAudits.md) — Live deflection spread, frame-covariant 3D observation through `observeRotatedMoment`, and **Audit 10** emergent dynamical Regge curvature (`observeStarCurvature`, historically Regge deficit curvature: exact vacuum/linear/uniform-load/spacelike flatness, 2D & 3D dipole positive curvature with mass monotonicity, and 3D rim-ring negative hyperbolic saddle curvature).

## Building & Running

```bash
cd FinSc-Lens-Wiki
idris2 --build finsc-lens-wiki.ipkg
./build/exec/finsc-lens-wiki           # Full suite (Sterling + Horizon + all multi-observer experiments)
./build/exec/finsc-lens-wiki --quick   # Fast Sterling + Horizon + Boundary/Lens checks only
```

## License

Released under the MIT License.
