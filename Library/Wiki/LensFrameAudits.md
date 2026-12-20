```idris
module Wiki.LensFrameAudits

import Control.App
import Control.App.Console
import FinScBox
import FinScSpaceTime
import FinScLens

%default total

--------------------------------------------------------------------------------
-- LIVE LAYER 3 FRAME-COVARIANT OBSERVATION & DEFLECTION SPREAD EXPERIMENTS
-- (Static Layer 2 Chromogeometry & Rotor tests live in FinSc-SpaceTime-Wiki.)
--------------------------------------------------------------------------------

||| Canonical coordinate-free 3D Euclidean metric and two reflection directions `(Q_1 = 1, Q_2 = 6)`.
public export
observerMetric3D : Box (Box BoxInt Configuration) Configuration
observerMetric3D = idNestedOn (baseAxesN 3)

public export
observerRefl1, observerRefl2 : Box BoxInt Configuration
observerRefl1 = singletonBox (axisAtom 0) (MkBoxInt 1)
observerRefl2 = fromListBox [(axisAtom 0, MkBoxInt 1), (axisAtom 1, MkBoxInt (-1)), (axisAtom 2, MkBoxInt 2)]

||| Evolves a 3D dipole in any `BlackBoxLab` and observes its rotated moment through `PureObservation`.
export
runLab3DFrame :
  Ord k =>
  BlackBoxLab e box k ->
  Nat ->
  App1 {u = Any} e (Box BoxInt Configuration, Box BoxInt Configuration, BoxInt)
runLab3DFrame lab steps = App1.do
  let seed = seedBoundDipole lab.labBasis [1, 0, 0] [0, 0, 1] 2048
  (mRot, ea) <- bootInjectObserveAndClose lab steps seed
                  (observeRotatedMoment lab.labBasis observerMetric3D observerRefl1 observerRefl2)
  App1.pure (mRot, observeStateMoment lab.labBasis (eaState ea), eaQuad ea)

||| Live 2D deflection spread of an 18-sweep directed pulse with and without a top dipole load.
export
runDeflectionSpreads : App1 {u = Any} e (Proportion, Proportion)
runDeflectionSpreads = App1.do
  let lab   = flatLab {n = 2}
      dpTop = seedBoundDipole lab.labBasis [4, 5] [4, 6] 8192
      pulse = seedDirectedPulse lab.labBasis [0, 0] (FS FZ) 512
  eaVac <- bootInjectAndRun lab 18 pulse
  eaBg  <- bootInjectAndRun lab 18 dpTop
  eaDp  <- bootInjectAndRun lab 18 (dpTop <+> pulse)
  App1.pure ( measureBandDeflectionSpread lab.labBasis (axisAtom 1) (-3) 4 0 (eaState eaVac) neutral
            , measureBandDeflectionSpread lab.labBasis (axisAtom 1) (-3) 4 0 (eaState eaDp) (eaState eaBg) )

export
runFrameAudit : Has [Console] e => App e (Bool, List String)
runFrameAudit = do
  (sVac, sDp)         <- app1 runDeflectionSpreads
  (fRot1, fRaw1, fQ1) <- app1 (runLab3DFrame (flatLab {n = 3}) 1)
  (hRot1, hRaw1, hQ1) <- app1 (runLab3DFrame (hereditaryLab 3) 1)
  (fRot,  fRaw,  fQ)  <- app1 (runLab3DFrame (flatLab {n = 3}) 4)
  (hRot,  hRaw,  _)   <- app1 (runLab3DFrame (hereditaryLab 3) 4)
  let deflOk = isAffineRatio sVac && isAffineRatio sDp && isValidProportion sDp && not (sVac == sDp)
      nBlue  = metricQuadrance observerMetric3D observerRefl1 * metricQuadrance observerMetric3D observerRefl2
      frmOk  = (fRaw1 == hRaw1) && (fRot1 == hRot1) && (fQ1 == hQ1) && (fRaw /= BoxLeaf) &&
               (metricQuadrance observerMetric3D fRot == nBlue * nBlue * metricQuadrance observerMetric3D fRaw) &&
               (metricQuadrance observerMetric3D hRot == nBlue * nBlue * metricQuadrance observerMetric3D hRaw)
      pass   = deflOk && frmOk
      lines  =
        [ "----------------------------------------------------------------"
        , "[Audit 9-Live] Deflection Spread & Frame-Covariant 3D Observation"
        , "  * Live Load Deflection Spread (18 sweeps): vac=" ++ show sVac ++ ", topDipole=" ++ show sDp ++ ": ok=" ++ show deflOk
        , "  * Frame-Covariant 3D Observation (Space 3 == (RecBox BoxInt)): raw=" ++ show fRaw ++
          ", rotated=" ++ show fRot ++ ", Q=" ++ show fQ ++ ": ok=" ++ show frmOk
        , "  -> Live Frame Audit pass=" ++ show pass
        ]
  traverse_ putStrLn lines
  pure (pass, lines)

--------------------------------------------------------------------------------
-- AUDIT 10: EMERGENT DYNAMICAL STAR CURVATURE FROM BLIND `loadBox` PACING
-- (Historically: simplicial Regge vertex deficit curvature.)
--------------------------------------------------------------------------------

||| Evolves any seed inside any `BlackBoxLab` and observes star curvature via `PureObservation`.
export
runLabStarCurvature :
  {m : Nat} ->
  Ord k =>
  BlackBoxLab e box k ->
  Nat ->
  EvolutionState k ->
  (AxisBasis k -> (k, Fin (S m) -> k)) ->
  App1 {u = Any} e (StarCurvatureReport (S m))
runLabStarCurvature lab steps seed mkStar = App1.do
  let probeQ     = stateQuadrance (seedDirectedPulse {n = 2} (spaceBasis {n = 3}) [0, 0, 0] (FS FZ) 512)
      (v0, ring) = mkStar lab.labBasis
  (rep, _) <- bootInjectObserveAndClose lab steps seed
                (observeStarCurvature lab.labBasis probeQ v0 ring)
  App1.pure rep

||| Seeds 3 equal dipoles at the rim vertices of `flatStar3D ax 0 0 0 2` to form a hollow hyperbolic saddle center.
public export
seedRimSaddle3D : Ord k => AxisBasis k -> BoxInt -> EvolutionState k
seedRimSaddle3D ax amp =
  seedBoundDipole ax [2, -2, 0]  [2, -2, 1] amp <+>
  seedBoundDipole ax [0, 2, -2]  [1, 2, -2] amp <+>
  seedBoundDipole ax [-2, 0, 2]  [-2, 1, 2] amp

export
runStarCurvatureAudit : Has [Console] e => App e (Bool, List String)
runStarCurvatureAudit = do
  let ax2  = spaceBasis {n = 2}
      ax3  = spaceBasis {n = 3}
      ax3B = recBoxBasis 3
      dp2D     = seedBoundDipole ax2  [0, 0]    [0, 1]    4096
      dp3DLow  = seedBoundDipole ax3  [0, 0, 0] [0, 0, 1] 2048
      dp3DHigh = seedBoundDipole ax3  [0, 0, 0] [0, 0, 1] 4096
      dp3DHiB  = seedBoundDipole ax3B [0, 0, 0] [0, 0, 1] 4096
      rim3D    = seedRimSaddle3D ax3 1500
      star2D   = \ax => flatStar2D ax 0 0 1
      star3D   = \ax => flatStar3D ax 0 0 0 2
      starFar  = \ax => flatStar3D ax 10 0 0 2
      (v3, r3) = flatStar3D ax3 0 0 0 2
      probeQ   = stateQuadrance (seedDirectedPulse {n = 2} ax3 [0, 0, 0] (FS FZ) 512)
      uLoad    = diagEmbedNested (foldBox (\i, _, b => setBox (r3 i) (MkBoxInt 5000000) b) (singletonBox v3 (MkBoxInt 5000000)) (finSupportBox 3))
      repUni3D = observeStarCurvature ax3 probeQ v3 r3 (mkEvolutionState BoxLeaf uLoad BoxLeaf)
  repVac3D  <- app1 (runLabStarCurvature (flatLab {n = 3})  4 neutral  star3D)
  rep2D     <- app1 (runLabStarCurvature (flatLab {n = 2})  4 dp2D     star2D)
  repLow3D  <- app1 (runLabStarCurvature (flatLab {n = 3})  4 dp3DLow  star3D)
  repHi3DA1 <- app1 (runLabStarCurvature (flatLab {n = 3})  1 dp3DHigh star3D)
  repHi3DB1 <- app1 (runLabStarCurvature (hereditaryLab 3)  1 dp3DHiB  (\ax => flatStar3D ax 0 0 0 2))
  repHi3DA  <- app1 (runLabStarCurvature (flatLab {n = 3})  4 dp3DHigh star3D)
  repHi3DB  <- app1 (runLabStarCurvature (hereditaryLab 3)  4 dp3DHiB  (\ax => flatStar3D ax 0 0 0 2))
  repFar3D  <- app1 (runLabStarCurvature (flatLab {n = 3})  4 dp3DHigh starFar)
  repSad3D  <- app1 (runLabStarCurvature (flatLab {n = 3})  4 rim3D    star3D)
  let flatOk   = isValidStarCurvatureReport repVac3D && (rvGramDet repVac3D == 0) &&
                 isValidStarCurvatureReport repUni3D && (rvGramDet repUni3D == 0) &&
                 isValidStarCurvatureReport repFar3D && (rvGramDet repFar3D == 0)
      pos2DOk  = isValidStarCurvatureReport rep2D && (rvGramDet rep2D > 0) &&
                 propGt (rvNormalizedDet rep2D) (MkProportion 0 1)
      pos3DOk  = isValidStarCurvatureReport repLow3D &&
                 isValidStarCurvatureReport repHi3DA &&
                 isValidStarCurvatureReport repHi3DB &&
                 (rvGramDet repLow3D > 0) && (rvGramDet repHi3DA > 0) && (rvGramDet repHi3DB > 0) &&
                 propGt (rvNormalizedDet repHi3DA) (rvNormalizedDet repLow3D)
      parityOk = repHi3DA1 == repHi3DB1
      saddleOk = isValidStarCurvatureReport repSad3D &&
                 (rvGramDet repSad3D < 0) &&
                 propLt (rvNormalizedDet repSad3D) (MkProportion 0 1)
      pass     = flatOk && pos2DOk && pos3DOk && parityOk && saddleOk
      lines    =
        [ "----------------------------------------------------------------"
        , "[Audit 10] Emergent Dynamical Star Curvature from Blind `loadBox` Pacing"
        , "  * Flatness (vacuum / uniform-load / outside c=1 cone): ok=" ++ show flatOk ++
          " (vac=" ++ show (rvGramDet repVac3D) ++ ", uni=" ++ show (rvGramDet repUni3D) ++ ", far=" ++ show (rvGramDet repFar3D) ++ ")"
        , "  * 2D Dipole Gravity Well (amp=4096, r=1): ok=" ++ show pos2DOk ++
          " -> det>0=" ++ show (rvGramDet rep2D > 0) ++ ", facesOk=" ++ show (isValidStarCurvatureReport rep2D)
        , "  * 3D Dipole Mass Monotonicity (amp=2048 < amp=4096, r=2): ok=" ++ show pos3DOk ++
          " -> det2048>0=" ++ show (rvGramDet repLow3D > 0) ++ ", det4096>0=" ++ show (rvGramDet repHi3DA > 0)
        , "  * 3D Model A (Space 3) == Model B ((RecBox BoxInt)) Parity: ok=" ++ show parityOk
        , "  * 3D Rim-Ring Hyperbolic Saddle (3x amp=1500 at r=2): ok=" ++ show saddleOk ++
          " -> det<0=" ++ show (rvGramDet repSad3D < 0) ++ ", facesOk=" ++ show (isValidStarCurvatureReport repSad3D)
        , "  -> Audit 10 (Dynamical Star Curvature) pass=" ++ show pass
        ]
  traverse_ putStrLn lines
  pure (pass, lines)
```