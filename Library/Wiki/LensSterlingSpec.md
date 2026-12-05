# Sterling Definitions in `FinSc-Lens`

`FinSc-Lens` is the **Layer 3** external observer library built over `FinSc-Box` and `FinSc-Space`. It provides non-perturbing horizon cutoffs (`HorizonSpec`), boundary `Dec` validation exceptions (`UniverseErr`), closed universe freeze classifications (`CloseOutcome`), quenched unsigned support skeletons (`TopologicalRelic`), and exact division-free projective/moment/rotor readouts (`ExcitationReport`, `SelfTrapReport`, `TwoBodyReport`, `CausalLightConeReport`, `AnisotropicStressReport`) with zero raw `Integer` or percentage-truncation shims.

```idris
module Wiki.LensSterlingSpec

import FinScBox
import FinScSpace
import FinScLens
import FinScLens.Horizons
import FinScLens.Measurements
import FinScLens.Lab

%default total
```

## Sterling Definition Audit Table (`FinSc-Lens`)

Following *Rebuilding Pure Mathematics*, each named `data`, `record`, or alias in `FinSc-Lens` is audited below against **Recognition** and **Equality**:

| Type                       | Module & Definition                                                                                                                       | Sterling?            | Recognition, Equality & Rationale                                                                                                                                                  |
| :------------------------- | :---------------------------------------------------------------------------------------------------------------------------------------- | :------------------- | :--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `TopologicalRelic`         | `FinScLens.Horizons` — alias for `HereditaryMSet MultisetBit`                                                                             | **Yes**              | **Recognition:** `isCanonicalHMSet`. **Equality:** `compareHMSet` over canonical `MultisetBit` trees.                                                                              |
| `CloseOutcome`             | `FinScLens.Horizons` — `CleanVacuumCollapse \| FrozenAtHorizon Time String Nat BoxInt`                                                    | **Yes**              | Tagged union over Sterling components; structural `Eq CloseOutcome` & `Show`.                                                                                                      |
| `HorizonSpec`              | `FinScLens.Horizons` — `(boundTime : Time, retroDepth, budgetCap : Nat)`                                                                  | **Yes**              | **Recognition:** `isValidHorizonSpec` / `requireValidHorizon` (rejects un-sliced `OpenFuture`/`BilateralTime` and inverted `StaticTime`). **Equality:** `Eq HorizonSpec` & `Show`. |
| `UniverseErr`              | `FinScLens.Horizons` — `InvalidMultisetTextError \| UnbalancedVacuumSplitError \| HorizonFrozenError \| InvalidHorizonSpecError`          | **Yes**              | Finite 4-constructor tagged sum of boundary exceptions; structural `Eq UniverseErr` & `Show`.                                                                                      |
| `HorizonObservationReport` | `FinScLens.Horizons` — `(horizonTime, retroDepth, cyclesCompleted, streamWorkUsed, freezeReason)`                                         | **Yes**              | Finite product over Sterling fields; componentwise `Eq HorizonObservationReport` & `Show`.                                                                                         |
| `QuadChannel`              | `FinScLens.Measurements` — `InitQ \| FinalQ \| MaxQ \| NetSum`                                                                            | **Yes**              | Finite 4-constructor enum indexing `QuadSummary`; structural `Eq` and `Ord`.                                                                                                       |
| `QuadSummary`              | `FinScLens.Measurements` — `Box BoxInt QuadChannel`                                                                                       | **Yes**              | **Recognition:** `isValidQuadSummary` (`isValidQuadBounds`). **Equality:** derived from `Box` (`Eq QuadSummary`, `Show`).                                                          |
| `BandProbe`                | `FinScLens.Measurements` — `(probeX, probeY : Proportion, probeSy : BoxInt)`                                                              | **Yes**              | **Recognition:** `isValidBandProbe` (`isAffineRatio` on `probeX`, `probeY`). **Equality:** `Eq BandProbe` & `Show`.                                                                |
| `ExcitationReport`         | `FinScLens.Measurements` — `excProbe : BandProbe`, `excQuad : QuadSummary`, `activeWorkSteps : Nat`                                       | **Yes**              | **Recognition:** `isValidExcitationReport` (`isValidBandProbe` + `isValidQuadSummary`). **Equality:** `Eq ExcitationReport`.                                                       |
| `SelfTrapReport`           | `FinScLens.Measurements` — `stQuad : QuadSummary`, `coreShare : Proportion`, `workSteps : Nat`                                            | **Yes**              | **Recognition:** `isValidSelfTrapReport` (`isUnitShare coreShare` + `isValidQuadSummary`). **Equality:** `Eq SelfTrapReport`.                                                      |
| `TwoBodyReport`            | `FinScLens.Measurements` — `tbBot`, `tbTop`, `tbSingleBot : BandProbe`, `tbLinearBotSy`, `tbQuad : QuadSummary`                           | **Yes**              | **Recognition:** `isValidTwoBodyReport` (`isValidBandProbe` + `isValidQuadSummary`). **Equality:** `Eq TwoBodyReport`.                                                             |
| `CausalLightConeReport`    | `FinScLens.Measurements` — spacelike flag + `clEarlyVacX`/`clLateVacX` + `clEarlyDp`/`clLateDp : BandProbe`                               | **Yes**              | **Recognition:** `isValidCausalLightConeReport`. **Equality:** `Eq CausalLightConeReport`.                                                                                         |
| `AnisotropicStressReport`  | `FinScLens.Measurements` — quadrupole `BoxInt`s + `asProbeHoriz`/`asProbeVert : BandProbe`                                                | **Yes**              | **Recognition:** `isValidAnisotropicStressReport`. **Equality:** `Eq AnisotropicStressReport`.                                                                                     |
| `ReggeVertexReport`        | `FinScLens.Measurements` — face quadreas `List BoxInt`, apex spreads, `rvGramDet`, scale-free `rvNormalizedDet`                           | **Yes**              | **Recognition:** `isValidReggeVertexReport` (`length >= 3`, `A_i > 0` non-degenerate faces + affine `Proportion`s). **Equality:** `Eq ReggeVertexReport` & `Show`.                 |
| `StepTel`                  | `FinScLens.Lab` — `(stQuad : BoxInt, stWork : Nat, stBalOk : Bool)`                                                                       | **Yes**              | **Recognition:** `isValidStepTel` (`stQuad >= 0 && stBalOk`). **Equality:** `Eq StepTel` & `Show`.                                                                                 |
| `EndAudit k`               | `FinScLens.Lab` — `(eaState : EvolutionState k, eaQuad, eaAntiOk, eaSymOk, eaBalOk, eaNetSum)`                                            | **Yes**              | **Recognition:** `isValidEndAudit` (`isCanonicalEvolutionState`, `eaQuad == stateQuadrance eaState`, symmetry/balance/neutrality flags). **Equality:** `Eq (EndAudit k)`.          |
| `BlackBoxLab e box k`      | `FinScLens.Lab` — linear `App1` multi-observer driver `(labBasis, labBoot, labInject, labStepSteps, labObserve, labStepTel, labEndAudit)` | **No (Lab Harness)** | Bundles effectful linear `App1` procedures over an opaque handle `box`; instantiated by `flatLab` and `hereditaryLab minDim`.                                                      |

## Compile-Time `QTT 0` Sterling Verification

```idris
public export
0 prfLensSterlingSuite :
  (let hSpec  = MkHorizonSpec (BoundedTime 2) 0 2
       hObs   = observeHorizonFreeze hSpec 1
       clsVac = CleanVacuumCollapse
       clsFrz = FrozenAtHorizon (StaticTime 0 4) "[]" 4 0
       errBad = InvalidMultisetTextError "bad"
       errNet = UnbalancedVacuumSplitError 3
       pOk    = MkProportion 1 2
       pBad   = MkProportion 1 0
       qOk    = mkQuadSummary 10 10 10 0
       qBad   = mkQuadSummary 20 10 10 0
       prOk   = MkBandProbe pOk pOk 0
       prBad  = MkBandProbe pBad pOk 0
       erOk   = MkExcitationReport prOk qOk 1
       erBad  = MkExcitationReport prBad qOk 1
       stOk   = MkSelfTrapReport qOk pOk 1
       stBad  = MkSelfTrapReport qOk pBad 1
       tbOk   = MkTwoBodyReport prOk prOk prOk 0 qOk
       tbBad  = MkTwoBodyReport prOk prBad prOk 0 qOk
       lcOk   = MkCausalLightConeReport True pOk prOk pOk prOk
       lcBad  = MkCausalLightConeReport True pOk prOk pOk prBad
       asOk   = MkAnisotropicStressReport 0 0 prOk prOk True 0
       asBad  = MkAnisotropicStressReport 0 0 prOk prBad True 0
       rvOk   = MkReggeVertexReport [4, 4, 4] [MkProportion 3 4, MkProportion 3 4, MkProportion 3 4] 0 (MkProportion 0 1)
       rvBad  = MkReggeVertexReport [0, 4, 4] [MkProportion 3 4, MkProportion 3 4, MkProportion 3 4] 0 (MkProportion 0 1)
       tel    = MkStepTel 400 4 True
   in (hSpec == hSpec) &&
      (hObs == hObs) &&
      (clsFrz == clsFrz) &&
      not (clsVac == clsFrz) &&
      (errBad == errBad) &&
      not (errBad == errNet) &&
      (qOk == qOk) && isValidQuadSummary qOk && not (isValidQuadSummary qBad) &&
      (prOk == prOk) && isValidBandProbe prOk && not (isValidBandProbe prBad) &&
      isValidExcitationReport erOk && not (isValidExcitationReport erBad) && (erOk == erOk) &&
      isValidSelfTrapReport stOk && not (isValidSelfTrapReport stBad) && (stOk == stOk) &&
      isValidTwoBodyReport tbOk && not (isValidTwoBodyReport tbBad) && (tbOk == tbOk) &&
      isValidCausalLightConeReport lcOk && not (isValidCausalLightConeReport lcBad) && (lcOk == lcOk) &&
      isValidAnisotropicStressReport asOk && not (isValidAnisotropicStressReport asBad) && (asOk == asOk) &&
      isValidHorizonSpec hSpec &&
      not (isValidHorizonSpec (MkHorizonSpec OpenFuture 0 2)) &&
      not (isValidHorizonSpec (MkHorizonSpec (StaticTime 4 0) 0 2)) &&
      isBalancedSplit (5, -5) &&
      (tel == tel) &&
      isValidStepTel tel &&
      isValidReggeVertexReport rvOk &&
      not (isValidReggeVertexReport rvBad) &&
      (rvOk == rvOk) &&
      not (isValidSelfTrapReport (MkSelfTrapReport qOk (MkProportion 3 2) 1)) &&
      not (isValidExcitationReport (MkExcitationReport prOk qBad 1))) = True
prfLensSterlingSuite = Refl
```
