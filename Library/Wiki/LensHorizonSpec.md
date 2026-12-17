# Horizons, Quenched Relics & Projective Readouts in `FinSc-Lens`

`FinSc-Lens` models external measurement without ever mutating the closed inner universe. Observers supply finite `Time` budgets (`HorizonSpec`), validate serialized configurations at the exception boundary (`validateAndDecodeSetting`, `requireBalancedSplit`), inspect quenched unsigned `TopologicalRelic` skeletons, and extract exact rational `Proportion` and rotated 3D moment readouts from closed `EvolutionState` snapshots.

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

`observeHorizonFreeze` runs a constant-work observer stream under both `GohBound` and `spec.budgetCap` (`budgetCap` governing step exhaustion cleanly with no hardcoded cap). Meanwhile `freezeGohSpreadStream n` consumes `streamGohDivisorFactors n`, multiplying only irreducible Cigler–Herbig cyclotomic divisor yields `Psi_d(x)` via Cauchy multiplication while composite non-divisor `StreamSkip` ticks consume zero `GohBound`:

```idris
public export
0 prfLensHorizonQuick :
  (let h8  = MkHorizonSpec (BoundedTime 8) 1 8
       (_, _, cyc, wrk, rsn) = observeHorizonFreeze h8 3
   in (cyc == 2) &&
      (wrk == 6) &&
      (rsn == YieldExhausted) &&
      (classifyHereditaryClose emptyRecBox == CleanVacuumCollapse)) = True
prfLensHorizonQuick = Refl
```

---

## 2. Goh Spread Factor Stream, Exact `Proportion` Readouts & 3D Frame Observation

Unlike integer-scaled milli/percentage approximations, `fieldCoreQuadranceShare` and `measureBandAxis` report exact projective `Proportion`s (`[num : den]`), and `observeRotatedMoment` applies `rotatePlanarVector g u1 u2` externally to `EvolutionState k`:

```idris
public export
checkLensHorizonAndReadoutSuite : Bool
checkLensHorizonAndReadoutSuite =
  let (r6, b6, y6, s6, f6) = freezeGohSpreadStream 6
      ax2  = spaceBasis {n = 2}
      dp2  = seedBoundDipole ax2 [0, 0] [0, 1] 10
      shr  = fieldCoreQuadranceShare ax2 [-1, -1] [1, 2] dp2
      ax3  = spaceBasis {n = 3}
      dp3  = seedBoundDipole ax3 [1, 0, 0] [0, 0, 1] 2
      g3   = idNestedOn (baseAxesN 3)
      u1   = singletonBox (axisAtom 0) (MkBoxInt 1)
      u2   = fromListBox [(axisAtom 0, MkBoxInt 1), (axisAtom 1, MkBoxInt (-1)), (axisAtom 2, MkBoxInt 2)]
      raw3 = observeStateMoment ax3 dp3
      rot3 = observeRotatedMoment ax3 g3 u1 u2 dp3
      nB   = metricQuadrance g3 u1 * metricQuadrance g3 u2
      ea2  = (dp2, True, MkBoxInt 0)
      (v0, ring) = reggeStar3D ax3 0 0 0 1
      rvVac = observeReggeVertexStar ax3 1 v0 ring neutral
      uLoad = diagEmbedNested (foldBox (\i, _, b => setBox (ring i) (MkBoxInt 5000000) b) (singletonBox v0 (MkBoxInt 5000000)) (finSupportBox 3))
      rvUni = observeReggeVertexStar ax3 1 v0 ring (mkEvolutionState BoxLeaf uLoad BoxLeaf)
      spoke4 : Fin 4 -> Space 2
      spoke4 FZ             = [1, 0]
      spoke4 (FS FZ)        = [0, 1]
      spoke4 (FS (FS FZ))   = [-1, 0]
      spoke4 (FS (FS (FS _))) = [0, -1]
      rv4   = observeReggeVertexStar ax2 1 (mkCoord ax2 [0, 0]) (mkCoord ax2 . spoke4) neutral
  in (r6 == spreadZ 6) &&
     (y6 == 4) &&
     (s6 == 6) &&
     (y6 <= b6) &&
     (f6 == NaturalCompletion) &&
     (shr == MkProportion 1 1) &&
     (raw3 /= BoxLeaf) &&
     (metricQuadrance g3 rot3 == nB * nB * metricQuadrance g3 raw3) &&
     (closeNetSum (classifyFlatClose ax2 dp2) == 0) &&
     isValidEndAudit ea2 &&
     isJust (toSubsetBy isValidEndAudit ea2) &&
     isValidReggeVertexReport rvVac &&
     (rvGramDet rvVac == 0) &&
     (rvNormalizedDet rvVac == MkProportion 0 1) &&
     isValidReggeVertexReport rvUni &&
     (rvGramDet rvUni == 0) &&
     isValidReggeVertexReport rv4 &&
     (boxNonZeroCount (rvFaceQuadreas rv4) == 4) &&
     (rvGramDet rv4 == 0)
```
