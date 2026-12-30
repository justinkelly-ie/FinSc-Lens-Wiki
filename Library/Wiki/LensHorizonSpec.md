# Horizons, Quenched Residues & Projective Readouts in `FinSc-Lens`

`FinSc-Lens` models external measurement without ever mutating the closed inner universe. Observers supply finite `Time` budgets (`HorizonSpec`), validate serialized configurations at the exception boundary (`validateAndDecodeSetting`, `requireBalancedSplit`), inspect quenched unsigned `SupportResidue` skeletons, and extract exact rational `Proportion` and rotated 3D moment readouts from closed `EvolutionState` snapshots.

```idris
module Wiki.LensHorizonSpec

import FinScBox
import FinScSpaceTime
import FinScLens
import FinScLens.Horizons
import FinScLens.Measurements

%default total
```

---

## 1. `Observer = Time` Freeze-Out & `streamGohDivisorFactors` Streams

`observeHorizonFreeze` runs a constant-work observer stream under `hsBudgetCap spec` (`budgetCap` governing step exhaustion cleanly with no hardcoded cap). Meanwhile `freezeGohSpreadStream n` consumes `streamGohDivisorFactors n`, multiplying only irreducible Cigler–Herbig cyclotomic divisor yields `Psi_d(x)` via Cauchy multiplication while composite non-divisor `StreamSkip` ticks consume zero `GohBound`:

```idris
public export
0 prfLensHorizonQuick :
  (let h8 = the HorizonSpec (BoundedTime 8, 1, 8)
       (_, _, cyc, wrk, rsn) = observeHorizonFreeze h8 3
   in (cyc == 2) &&
      (wrk == 6) &&
      (rsn == YieldExhausted) &&
      isCleanVacuumClose (classifyUniverseClose emptyRecBox)) = True
prfLensHorizonQuick = Refl
```

---

## 2. Goh Spread Factor Stream, Exact `Proportion` Readouts & 3D Frame Observation

Unlike integer-scaled milli/percentage approximations, `fieldCoreQuadranceShare` and `measureBandAxis` report exact projective `Proportion`s (`[num : den]`), and `observeRotatedMoment` applies `rotatePlanarVector g u1 u2` externally to `EvolutionState`:

```idris
public export
checkLensHorizonAndReadoutSuite : Bool
checkLensHorizonAndReadoutSuite =
  let frz6 = freezeGohSpreadStream 6
      dp2  = seedBoundDipole [0, 0] [0, 1] 10
      shr = fieldCoreQuadranceShare [-1, -1] [1, 2] dp2
      dp3  = seedBoundDipole [1, 0, 0] [0, 0, 1] 2
      g3   = idNestedOn (baseAxesN 3)
      u1   = singletonBox (axisAtom 0) (MkBoxInt 1)
      u2   = fromListBox [(axisAtom 0, MkBoxInt 1), (axisAtom 1, MkBoxInt (-1)), (axisAtom 2, MkBoxInt 2)]
      raw3 = observeStateMoment dp3
      rot3 = observeRotatedMoment g3 u1 u2 dp3
      nB   = metricQuadrance g3 u1 * metricQuadrance g3 u2
      ea2  = (dp2, MkBoxInt 0, True, MkBoxInt 0)
      (v0, ring) = flatStar3D 0 0 0 1
      rvVac = observeStarCurvature 1 v0 ring neutral
      uLoad = diagEmbedNested (foldBox (\i, _, b => setBox (ring i) (MkBoxInt 5000000) b) (singletonBox v0 (MkBoxInt 5000000)) (finSupportBox 3))
      rvUni = observeStarCurvature 1 v0 ring (mkEvolutionState BoxLeaf uLoad BoxLeaf)
      spoke4 : Fin 4 -> Space 2
      spoke4 FZ               = [1, 0]
      spoke4 (FS FZ)          = [0, 1]
      spoke4 (FS (FS FZ))     = [-1, 0]
      spoke4 (FS (FS (FS _))) = [0, -1]
      rv4   = observeStarCurvature 1 (mkRecBoxCoord [0, 0]) (mkRecBoxCoord . spoke4) neutral
  in (residueState frz6 == spreadZ 6) &&
     (ssYieldsUsed frz6 == 4) &&
     (ssStepsUsed frz6 == 6) &&
     (ssYieldsUsed frz6 + ssRemYield frz6 == fst (selfBoundOfRecBox (spreadZ 6))) &&
     (freezeReason frz6 == NaturalCompletion) &&
     (shr == MkProportion 1 1) &&
     (raw3 /= BoxLeaf) &&
     (metricQuadrance g3 rot3 == nB * nB * metricQuadrance g3 raw3) &&
     (closeNetSum (classifyUniverseClose (packEvolutionStateToRoot emptyRecBox dp2)) == 0) &&
     isValidEndAudit ea2 &&
     isJust (toSubsetBy isValidEndAudit ea2) &&
     isValidStarCurvatureReport rvVac &&
     (rvGramDet rvVac == 0) &&
     (rvNormalizedDet rvVac == MkProportion 0 1) &&
     isValidStarCurvatureReport rvUni &&
     (rvGramDet rvUni == 0) &&
     isValidStarCurvatureReport rv4 &&
     (boxNonZeroCount (rvFaceQuadreas rv4) == 4) &&
     (rvGramDet rv4 == 0)
```
