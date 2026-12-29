# Sterling Definitions in `FinSc-Lens`

`FinSc-Lens` is the external observer library built over `FinSc-Box` and `FinSc-SpaceTime`. It provides non-perturbing `ExternalLens`es (`homogPolyLens`, `composeExternalLens`), horizon cutoffs (`HorizonSpec`), boundary `Dec` validation exceptions (`UniverseErr`), closed universe freeze summaries (`CloseSummary`), quenched unsigned support skeletons (`SupportResidue`), and general division-free projective/moment/rotor readouts (`QuadSummary`, `BandProbe`, `StarCurvatureReport`) with zero raw `Integer` or percentage-truncation shims.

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
| `SupportResidue`           | `FinScLens.Horizons` — alias for `RecBox MultisetBit`                                                                             | **Yes**              | **Recognition:** `isCanonicalRecBox`. **Equality:** `compareRecBox` over canonical `MultisetBit` trees.                                                                              |
| `CloseSummary`             | `FinScLens.Horizons` — `(Time, Nat, BoxInt, Configuration)` tuple alias                                                                   | **Yes**              | Tuple over Sterling components (`isCleanVacuumClose`, `closeNetSum`, lazy `closeOutcomeText`); inherited `Eq` & `Show`.                                                            |
| `HorizonSpec`              | `FinScLens.Horizons` — `(Time, Nat, Nat)` tuple alias (`boundTime`, `retroDepth`, `budgetCap`)                                            | **Yes**              | **Recognition:** `isValidHorizonSpec` / `requireValidHorizon` (rejects un-sliced `OpenFuture`/`BilateralTime` and inverted `StaticTime`). **Equality:** tuple `Eq` & `Show`.       |
| `UniverseErr`              | `FinScLens.Horizons` — `InvalidMultisetTextError \| UnbalancedVacuumSplitError \| HorizonFrozenError \| InvalidHorizonSpecError`          | **Yes**              | Finite 4-constructor tagged sum of boundary exceptions; structural `Eq UniverseErr` & `Show`.                                                                                      |
| `HorizonObservationReport` | `FinScLens.Horizons` — `(Time, Nat, Nat, Nat, StreamFreezeReason)`                                                                        | **Yes**              | Tuple over Sterling fields; componentwise `Eq HorizonObservationReport` & `Show`.                                                                                                   |
| `QuadSummary`              | `FinScLens.Measurements` — `Box BoxInt (Fin 4)` (`0 = initQ`, `1 = finalQ`, `2 = maxQ`, `3 = netSum`)                               | **Yes**              | **Recognition:** `isValidQuadSummary` (`isValidQuadBounds`). **Equality:** derived from `Box` (`Eq QuadSummary`, `Show`).                                                          |
| `BandProbe`                | `FinScLens.Measurements` — `(Proportion, Proportion, BoxInt)`                                                                             | **Yes**              | **Recognition:** `isValidBandProbe` (`isAffineRatio` on `bpX`, `bpY`). **Equality:** tuple `Eq BandProbe` & `Show`.                                                               |
| `StarCurvatureReport m`    | `FinScLens.Measurements` — `(Box BoxInt (Fin m), Box BoxInt (Fin m), BoxInt, Proportion)` tuple alias    | **Yes**              | **Recognition:** `isValidStarCurvatureReport` (`m >= 3`, `A_i > 0` non-degenerate faces + affine `Proportion`). **Equality:** inherited tuple `Eq`, `Ord`, and `Show`.      |
| `StepTel`                  | `FinScLens.Lab` — `(BoxInt, Nat, Bool)`                                                                                                   | **Yes**              | **Recognition:** `isValidStepTel` (`stQuad >= 0 && stBalOk`). **Equality:** tuple `Eq StepTel` & `Show`.                                                                           |
| `EndAudit`                 | `FinScLens.Lab` — `(EvolutionState, BoxInt, Bool, BoxInt)` tuple alias                                                                    | **Yes**              | **Recognition:** `isValidEndAudit` (`isCanonicalEvolutionState`, `eaMatterQuad >= 0`, derived `eaQuad`/`eaAntiOk`/`eaSymOk` + `eaBalOk`, `eaNetSum == 0`). **Equality:** inherited tuple `Eq` & `Show`. |
| `ExternalLens c src out`   | `FinScLens.Lenses` — `(focus, spaceShift, timeShift, project)`                                                                            | **No (Procedure)**     | Bundles passive focus/projection functions and `(spaceShift, timeShift)` zoom coordinates; `observeLinearWith` / `observeClosedLens` emit `PureObservation`.                       |

## Compile-Time `QTT 0` Sterling Verification

```idris
public export
0 prfLensSterlingSuite :
  (let hSpec  : HorizonSpec
       hSpec  = (BoundedTime 2, 0, 2)
       hObs   = observeHorizonFreeze hSpec 1
       clsVac = classifyUniverseClose emptyRecBox
       clsFrz : CloseSummary
       clsFrz = (StaticTime 0 4, 4, MkBoxInt 0, sampleUnitPairRecBox)
       errBad = InvalidMultisetTextError "bad"
       errNet = UnbalancedVacuumSplitError 3
       pOk    = MkProportion 1 2
       pBad   = MkProportion 1 0
       qOk    = mkQuadSummary 10 10 10 0
       qBad   = mkQuadSummary 20 10 10 0
       z0     = MkBoxInt 0
       prOk   : BandProbe; prOk   = (pOk, pOk, z0)
       prBad  : BandProbe; prBad  = (pBad, pOk, z0)
       rvOk   : StarCurvatureReport 3; rvOk   = (fromSeqBox {n = 3} [4, 4, 4], fromSeqBox {n = 3} [16, 16, 16], z0, MkProportion 0 1)
       rvBad  : StarCurvatureReport 3; rvBad  = (fromSeqBox {n = 3} [0, 4, 4], fromSeqBox {n = 3} [16, 16, 16], z0, MkProportion 0 1)
       tel    : StepTel; tel    = (MkBoxInt 400, 4, True)
       lensOk = case observeLinearWith (homogPolyLens 2 100 13) (spreadZ 2) of
                  MkPureObs _ polyVal _ => polyVal == evalHomogPoly 2 (spreadZ 2) 100 13
   in (hSpec == hSpec) &&
      (hObs == hObs) &&
      isCleanVacuumClose clsVac &&
      not (isCleanVacuumClose clsFrz) &&
      (clsFrz == clsFrz) &&
      not (clsVac == clsFrz) &&
      (errBad == errBad) &&
      not (errBad == errNet) &&
      (qOk == qOk) && isValidQuadSummary qOk && not (isValidQuadSummary qBad) &&
      (prOk == prOk) && isValidBandProbe prOk && not (isValidBandProbe prBad) &&
      isValidHorizonSpec hSpec &&
      not (isValidHorizonSpec (OpenFuture, 0, 2)) &&
      not (isValidHorizonSpec (StaticTime 4 0, 0, 2)) &&
      isBalancedSplit (5, -5) &&
      (tel == tel) &&
      isValidStepTel tel &&
      isValidStarCurvatureReport rvOk &&
      not (isValidStarCurvatureReport rvBad) &&
      (rvOk == rvOk) &&
      lensOk) = True
prfLensSterlingSuite = Refl

public export
0 prfLensZoomNonPerturbing :
  FinScLens.Lenses.applyExternalLens
    (FinScLens.Lenses.zoomedRecBoxLens (blackShift 1) FinScBox.RecBox.emptyRecBox (\m => m))
    FinScBox.RecBox.sampleUnitPairRecBox
  = zoomSpace (blackShift 1) FinScBox.RecBox.sampleUnitPairRecBox
prfLensZoomNonPerturbing = prfExternalLensSpaceZoomMatches
```
