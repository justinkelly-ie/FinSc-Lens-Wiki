---
title: FinSc-Lens-Wiki README
---

# FinSc-Lens-Wiki

**Literate Idris 2 specifications, `QTT 0` proofs, and multi-observer experimental suites for [`FinSc-Lens`](../FinSc-Lens).**

## Pages & Experiment Modules

- [`LensSterlingSpec.md`](Library/Wiki/LensSterlingSpec.md) — Overview of `FinSc-Lens` and full Sterling Definition Audit across `Horizons`, `Measurements`, and `Lab` (`StepTel`, `EndAudit`, `BlackBoxLab`).
- [`LensHorizonSpec.md`](Library/Wiki/LensHorizonSpec.md) — Literate walkthrough and `QTT 0 Refl` + runtime proofs covering `Observer = Time` horizons, Goh spread stream freeze-out, quenched `TopologicalRelic` skeletons, and exact `Proportion` / `Rotor` external readouts.
- [`LensBoundaryAudits.idr`](Library/Wiki/LensBoundaryAudits.idr) — Audits 1 & 3: 0D root conservation, `Dec`/`Subset` boundary guards (`InvalidMultisetTextError`, `UnbalancedVacuumSplitError`, `InvalidHorizonSpecError`), `RetroTime` freeze cutoffs, and non-interfering `ExternalLens` / `PureObservation`.
- [`LensLoadAudits.idr`](Library/Wiki/LensLoadAudits.idr) — Audits 4 & 5: causal `1`-hop interaction load self-trapping, equal-quadrance 2-body deflection, `c = 1` spacelike light-cone proof, anisotropic stress quadrupole, and `ClosedBox (Space 2) == ClosedBox Configuration` parity across `(1, 4)`, `(2, 2)`, and `(4, 1)`.
- [`LensRelicAudits.idr`](Library/Wiki/LensRelicAudits.idr) — Audits 6, 7 & 8: Goh spread streams, `TopologicalRelic` attractors, emergent 3D parity (`hereditaryLab 2`), string-breaking threshold, `GohBound` lifetime, CP-like skew baths, plaquette collisions, and hypothesis falsification.
- [`LensFrameAudits.idr`](Library/Wiki/LensFrameAudits.idr) — Live deflection spread, frame-covariant 3D observation (`Space 3 == (RecBox BoxInt)`) through `observeRotatedMoment`, and **Audit 10** emergent dynamical Regge curvature (`observeStarCurvature`, historically Regge deficit curvature: exact vacuum/linear/uniform-load/spacelike flatness, 2D & 3D dipole positive curvature with mass monotonicity, `Space 3 == (RecBox BoxInt)` parity, and 3D rim-ring negative hyperbolic saddle curvature).

## Building & Running

```bash
cd FinSc-Lens-Wiki
idris2 --build finsc-lens-wiki.ipkg
./build/exec/finsc-lens-wiki           # Full suite (Sterling + Horizon + all multi-observer experiments)
./build/exec/finsc-lens-wiki --quick   # Fast Sterling + Horizon + Boundary/Lens checks only
```

## License

Released under the MIT License.
