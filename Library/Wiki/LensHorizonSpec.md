# Horizons, Quenched Relics & Projective Readouts in `FinSc-Lens`

`FinSc-Lens` models external measurement without ever mutating the closed inner universe. Observers supply finite `Time` budgets (`HorizonSpec`), validate serialized configurations at the exception boundary (`validateAndDecodeSetting`, `requireBalancedSplit`), inspect quenched unsigned `TopologicalRelic` skeletons, and extract exact rational `Proportion` and rotated 3D moment readouts from closed `EvolutionState` snapshots.

```idris
module Wiki.LensHorizonSpec

import FinScBox
import FinScSpace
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
       obs = observeHorizonFreeze h8 3
   in (obs.cyclesCompleted == 2) &&
      (obs.streamWorkUsed == 6) &&
      (obs.freezeReason == YieldExhausted) &&
      (classifyHereditaryClose emptyRecBox == CleanVacuumCollapse)) = True
prfLensHorizonQuick = Refl
```

---

## 2. Goh Spread Factor Stream, Exact `Proportion` Readouts & 3D Frame Observation

Unlike integer-scaled milli/percentage approximations, `fieldCoreQuadranceShare` and `measureBandAxis` report exact projective `Proportion`s (`[num : den]`), and `observeRotatedMoment3D` applies `frameActionBox blueMetric 2 (fromSeqBox [1, (-1), 2])` externally to `EvolutionState k`:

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
      rotV = fromSeqBox [1, (-1), 2]
      raw3 = observeStateMoment3D ax3 dp3
      rot3 = observeRotatedMoment3D ax3 blueMetric 2 rotV dp3
      nB   = 4 + metricQuadrance blueMetric rotV
      ea2  = MkEndAudit dp2 400 True True True 0
      pSpr = canonDynamicsParams (ModeFactor 1 4)
      (v0, ring) = reggeStar3D ax3 0 0 0 1
      rvVac = observeReggeVertexStar ax3 pSpr v0 ring neutral
      uLoad = diagEmbedNested (foldBox (\i, _, b => setBox (ring i) (MkBoxInt 5000000) b) (singletonBox v0 (MkBoxInt 5000000)) (tabulateFinBox {v = MultisetBit, n = 3} (\_ => OneBit)))
      rvUni = observeReggeVertexStar ax3 pSpr v0 ring (mkEvolutionState BoxLeaf uLoad BoxLeaf)
      spoke4 : Fin 4 -> Space 2
      spoke4 FZ             = [1, 0]
      spoke4 (FS FZ)        = [0, 1]
      spoke4 (FS (FS FZ))   = [-1, 0]
      spoke4 (FS (FS (FS _))) = [0, -1]
      rv4   = observeReggeVertexStar ax2 pSpr (mkCoord ax2 [0, 0]) (mkCoord ax2 . spoke4) neutral
  in (r6 == spreadZ 6) &&
     (y6 == 4) &&
     (s6 == 6) &&
     (y6 <= b6) &&
     (f6 == NaturalCompletion) &&
     (shr == MkProportion 1 1) &&
     (raw3 /= BoxLeaf) &&
     (metricQuadrance blueMetric rot3 == nB * nB * metricQuadrance blueMetric raw3) &&
     (closeNetSum (classifyFlatClose dp2) == 0) &&
     isValidEndAudit ea2 &&
     isJust (toSubsetBy isValidEndAudit ea2) &&
     isValidReggeVertexReport rvVac &&
     (rvVac.rvGramDet == 0) &&
     (rvVac.rvNormalizedDet == MkProportion 0 1) &&
     isValidReggeVertexReport rvUni &&
     (rvUni.rvGramDet == 0) &&
     isValidReggeVertexReport rv4 &&
     (boxNonZeroCount rv4.rvFaceQuadreas == 4) &&
     (rv4.rvGramDet == 0)
```
