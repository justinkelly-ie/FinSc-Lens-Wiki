# Sterling Definitions in `FinSc-Lens`

`FinSc-Lens` is the **Layer 3** external observer library built over `FinSc-Box` and `FinSc-SpaceTime`. It provides non-perturbing `ExternalLens`es, horizon cutoffs (`HorizonSpec`), boundary `Dec` validation exceptions (`UniverseErr`), closed universe freeze classifications (`CloseOutcome`), quenched unsigned support skeletons (`TopologicalRelic`), and exact division-free projective/moment/rotor readouts (`ExcitationReport`, `SelfTrapReport`, `TwoBodyReport`, `CausalLightConeReport`, `AnisotropicStressReport`) with zero raw `Integer` or percentage-truncation shims.

```idris
module Wiki.LensSterlingSpec

import FinScBox
import FinScSpaceTime
import FinScLens
import FinScLens.Lenses
import FinScLens.Horizons
import FinScLens.Measurements
import FinScLens.Lab

%default total
```

## Sterling Definition Audit Table (`FinSc-Lens`)

Following *Rebuilding Pure Mathematics*, each named `data`, `record`, or alias in `FinSc-Lens` is audited below against **Recognition** and **Equality**:

| Type                       | Module & Definition                                                                                                                       | Sterling?            | Recognition, Equality & Rationale                                                                                                                                                  |
| :------------------------- | :---------------------------------------------------------------------------------------------------------------------------------------- | :------------------- | :--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `TopologicalRelic`         | `FinScLens.Horizons` — alias for `RecBox MultisetBit`                                                                             | **Yes**              | **Recognition:** `isCanonicalRecBox`. **Equality:** `compareRecBox` over canonical `MultisetBit` trees.                                                                              |
| `CloseOutcome`             | `FinScLens.Horizons` — `CleanVacuumCollapse \| FrozenAtHorizon Time String Nat BoxInt`                                                    | **Yes**              | Tagged union over Sterling components; structural `Eq CloseOutcome` & `Show`.                                                                                                      |
| `HorizonSpec`              | `FinScLens.Horizons` — `(boundTime : Time, retroDepth, budgetCap : Nat)`                                                                  | **Yes**              | **Recognition:** `isValidHorizonSpec` / `requireValidHorizon` (rejects un-sliced `OpenFuture`/`BilateralTime` and inverted `StaticTime`). **Equality:** `Eq HorizonSpec` & `Show`. |
| `UniverseErr`              | `FinScLens.Horizons` — `InvalidMultisetTextError \| UnbalancedVacuumSplitError \| HorizonFrozenError \| InvalidHorizonSpecError`          | **Yes**              | Finite 4-constructor tagged sum of boundary exceptions; structural `Eq UniverseErr` & `Show`.                                                                                      |
| `HorizonObservationReport` | `FinScLens.Horizons` — `(Time, Nat, Nat, Nat, StreamFreezeReason)`                                                                        | **Yes**              | Tuple over Sterling fields; componentwise `Eq HorizonObservationReport` & `Show`.                                                                                                   |
| `QuadChannel`              | `FinScLens.Measurements` — `InitQ \| FinalQ \| MaxQ \| NetSum`                                                                            | **Yes**              | Finite 4-constructor enum indexing `QuadSummary`; structural `Eq` and `Ord`.                                                                                                       |
| `QuadSummary`              | `FinScLens.Measurements` — `Box BoxInt QuadChannel`                                                                                       | **Yes**              | **Recognition:** `isValidQuadSummary` (`isValidQuadBounds`). **Equality:** derived from `Box` (`Eq QuadSummary`, `Show`).                                                          |
| `BandProbe`                | `FinScLens.Measurements` — `(Proportion, Proportion, BoxInt)`                                                                             | **Yes**              | **Recognition:** `isValidBandProbe` (`isAffineRatio` on `bpX`, `bpY`). **Equality:** tuple `Eq BandProbe` & `Show`.                                                               |
| `ExcitationReport`         | `FinScLens.Measurements` — `(BandProbe, QuadSummary, Nat)`                                                                                | **Yes**              | **Recognition:** `isValidExcitationReport` (`isValidBandProbe` + `isValidQuadSummary`). **Equality:** tuple `Eq ExcitationReport`.                                                 |
| `SelfTrapReport`           | `FinScLens.Measurements` — `(QuadSummary, Proportion, Nat)`                                                                               | **Yes**              | **Recognition:** `isValidSelfTrapReport` (`isUnitShare` + `isValidQuadSummary`). **Equality:** tuple `Eq SelfTrapReport`.                                                          |
| `TwoBodyReport`            | `FinScLens.Measurements` — `(BandProbe, BandProbe, BandProbe, BoxInt, QuadSummary)`                                                       | **Yes**              | **Recognition:** `isValidTwoBodyReport` (`isValidBandProbe` + `isValidQuadSummary`). **Equality:** tuple `Eq TwoBodyReport`.                                                       |
| `CausalLightConeReport`    | `FinScLens.Measurements` — `(Bool, Proportion, BandProbe, Proportion, BandProbe)`                                                         | **Yes**              | **Recognition:** `isValidCausalLightConeReport`. **Equality:** tuple `Eq CausalLightConeReport`.                                                                                   |
| `AnisotropicStressReport`  | `FinScLens.Measurements` — `(BoxInt, BoxInt, BandProbe, BandProbe, Bool, BoxInt)`                                                         | **Yes**              | **Recognition:** `isValidAnisotropicStressReport`. **Equality:** tuple `Eq AnisotropicStressReport`.                                                                               |
| `ReggeVertexReport m`      | `FinScLens.Measurements` — face quadreas `Box BoxInt (Fin m)`, denoms, `rvGramDet`, `rvNormalizedDet`    | **Yes**              | **Recognition:** `isValidReggeVertexReport` (`m >= 3`, `A_i > 0` non-degenerate faces + affine `Proportion`). **Equality:** `Eq (ReggeVertexReport m)` & `Show`.                    |
| `StepTel`                  | `FinScLens.Lab` — `(BoxInt, Nat, Bool)`                                                                                                   | **Yes**              | **Recognition:** `isValidStepTel` (`stQuad >= 0 && stBalOk`). **Equality:** tuple `Eq StepTel` & `Show`.                                                                           |
| `EndAudit k`               | `FinScLens.Lab` — `(eaState : EvolutionState k, eaQuad, eaAntiOk, eaSymOk, eaBalOk, eaNetSum)`                                            | **Yes**              | **Recognition:** `isValidEndAudit` (`isCanonicalEvolutionState`, `eaQuad == stateQuadrance eaState`, symmetry/balance/neutrality flags). **Equality:** `Eq (EndAudit k)`.          |
| `BlackBoxLab e box k`      | `FinScLens.Lab` — linear `App1` multi-observer driver `(labBasis, labBoot, labInject, labStepSteps, labObserve, labStepTel, labEndAudit)` | **No (Lab Harness)** | Bundles effectful linear `App1` procedures over an opaque handle `box`; instantiated by `flatLab` and `hereditaryLab minDim`.                                                      |
| `ExternalLens c src out`   | `FinScLens.Lenses` — `(focus, spaceShift, timeShift, project)`                                                                            | **No (Procedure)**     | Bundles passive focus/projection functions and `(spaceShift, timeShift)` zoom coordinates; `observeLinearWith` / `observeClosedLens` emit `PureObservation`.                       |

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
       prOk   = (pOk, pOk, 0)
       prBad  = (pBad, pOk, 0)
       erOk   = (prOk, qOk, 1)
       erBad  = (prBad, qOk, 1)
       stOk   = (qOk, pOk, 1)
       stBad  = (qOk, pBad, 1)
       tbOk   = (prOk, prOk, prOk, 0, qOk)
       tbBad  = (prOk, prBad, prOk, 0, qOk)
       lcOk   = (True, pOk, prOk, pOk, prOk)
       lcBad  = (True, pOk, prOk, pOk, prBad)
       asOk   = (0, 0, prOk, prOk, True, 0)
       asBad  = (0, 0, prOk, prBad, True, 0)
       rvOk   = MkReggeVertexReport (fromSeqBox {n = 3} [4, 4, 4]) (fromSeqBox {n = 3} [16, 16, 16]) 0 (MkProportion 0 1)
       rvBad  = MkReggeVertexReport (fromSeqBox {n = 3} [0, 4, 4]) (fromSeqBox {n = 3} [16, 16, 16]) 0 (MkProportion 0 1)
       tel    = (400, 4, True)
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
      not (isValidSelfTrapReport (qOk, MkProportion 3 2, 1)) &&
      not (isValidExcitationReport (prOk, qBad, 1))) = True
prfLensSterlingSuite = Refl

public export
0 prfLensZoomNonPerturbing :
  FinScLens.Lenses.applyExternalLens
    (FinScLens.Lenses.zoomedRecBoxLens (blackShift 1) FinScBox.RecBox.emptyRecBox (\m => m))
    FinScBox.RecBox.sampleUnitPairRecBox
  = zoomSpace (blackShift 1) FinScBox.RecBox.sampleUnitPairRecBox
prfLensZoomNonPerturbing = prfExternalLensSpaceZoomMatches
```
