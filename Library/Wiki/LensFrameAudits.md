```idris
module Wiki.LensFrameAudits

import Control.App
import Control.App.Console
import FinScBox
import FinScSpaceTime
import FinScLens

%default total

--------------------------------------------------------------------------------
-- AUDIT 9-LIVE: DEFLECTION SPREAD & FRAME-COVARIANT 3D OBSERVATION
--------------------------------------------------------------------------------

public export
observerMetric3D : Box (Box BoxInt Configuration) Configuration
observerMetric3D = idNestedOn (baseAxesN 3)

public export
observerRefl1, observerRefl2 : Box BoxInt Configuration
observerRefl1 = singletonBox (axisAtom 0) (MkBoxInt 1)
observerRefl2 = fromListBox [(axisAtom 0, MkBoxInt 1), (axisAtom 1, MkBoxInt (-1)), (axisAtom 2, MkBoxInt 2)]

||| Evolves any 3D seed on `Universe` and applies an external `rotatePlanarVector` rotor via `PureObservation`.
export
runLab3DFrame :
  Nat ->
  App1 {u = Any} e (Box BoxInt Configuration, Box BoxInt Configuration, BoxInt)
runLab3DFrame steps = App1.do
  let seed = seedBoundDipole [1, 0, 0] [0, 0, 1] 10
  (rotMoment, ea) <- bootInjectObserveAndClose 3 steps seed
                       (observeRotatedMoment observerMetric3D observerRefl1 observerRefl2)
  App1.pure (rotMoment, observeStateMoment (eaState ea), eaQuad ea)

||| Live 2D deflection spread of a 6-sweep directed pulse with and without a top dipole load.
export
runDeflectionSpreads : App1 {u = Any} e (Proportion, Proportion)
runDeflectionSpreads = App1.do
  let dpTop = seedBoundDipole [1, 3] [1, 4] 8192
      pulse = seedDirectedPulse [0, 0] (FS FZ) 512
  eaVac <- bootInjectAndRun 2 6 pulse
  eaBg  <- bootInjectAndRun 2 6 dpTop
  eaDp  <- bootInjectAndRun 2 6 (dpTop <+> pulse)
  App1.pure ( measureBandDeflectionSpread (axisAtom 1) (-3) 4 0 (eaState eaVac) neutral
            , measureBandDeflectionSpread (axisAtom 1) (-3) 4 0 (eaState eaDp) (eaState eaBg) )

export
runFrameAudit : Has [Console] e => App e (Bool, List String)
runFrameAudit = do
  (sVac, sDp)   <- app1 runDeflectionSpreads
  (fRot1, fRaw1, fQ1) <- app1 (runLab3DFrame 1)
  (fRot,  fRaw,  fQ)  <- app1 (runLab3DFrame 4)
  let deflOk = isAffineRatio sVac && isAffineRatio sDp && isValidProportion sDp && not (sVac == sDp)
      nBlue  = metricQuadrance observerMetric3D observerRefl1 * metricQuadrance observerMetric3D observerRefl2
      frmOk  = (fRaw1 /= BoxLeaf) && (fRaw /= BoxLeaf) && (fQ1 > 0) && (fQ > 0) &&
               (metricQuadrance observerMetric3D fRot1 == nBlue * nBlue * metricQuadrance observerMetric3D fRaw1) &&
               (metricQuadrance observerMetric3D fRot  == nBlue * nBlue * metricQuadrance observerMetric3D fRaw)
      pass   = deflOk && frmOk
      lines  =
        [ "----------------------------------------------------------------"
        , "[Audit 9-Live] Deflection Spread & Frame-Covariant 3D Observation"
        , "  * Live Load Deflection Spread (6 sweeps): vac=" ++ show sVac ++ ", topDipole=" ++ show sDp ++ ": ok=" ++ show deflOk
        , "  * Frame-Covariant 3D Observation: raw=" ++ show fRaw ++
          ", rotated=" ++ show fRot ++ ", Q=" ++ show fQ ++ ": ok=" ++ show frmOk
        , "  -> Live Frame Audit pass=" ++ show pass
        ]
  traverse_ putStrLn lines
  pure (pass, lines)

--------------------------------------------------------------------------------
-- AUDIT 10: EMERGENT DYNAMICAL STAR CURVATURE FROM BLIND `loadBox` PACING
-- (Historically: simplicial Regge vertex deficit curvature.)
--------------------------------------------------------------------------------

||| Evolves any seed on `Universe` and observes star curvature via `PureObservation`.
export
runLabStarCurvature :
  {m : Nat} ->
  (minDim, steps : Nat) ->
  EvolutionState ->
  (Configuration, Fin (S m) -> Configuration) ->
  App1 {u = Any} e (StarCurvatureReport (S m))
runLabStarCurvature minDim steps seed (v0, ring) = App1.do
  let probeQ = stateQuadrance (seedDirectedPulse {n = 2} [0, 0, 0] (FS FZ) 512)
  (rep, _) <- bootInjectObserveAndClose minDim steps seed
                (observeStarCurvature probeQ v0 ring)
  App1.pure rep

||| Seeds 3 equal dipoles at the rim vertices of `flatStar3D 0 0 0 2` to form a hollow hyperbolic saddle center.
public export
seedRimSaddle3D : BoxInt -> EvolutionState
seedRimSaddle3D amp =
  seedBoundDipole [2, -2, 0]  [2, -2, 1] amp <+>
  seedBoundDipole [0, 2, -2]  [1, 2, -2] amp <+>
  seedBoundDipole [-2, 0, 2]  [-2, 1, 2] amp

export
runStarCurvatureAudit : Has [Console] e => App e (Bool, List String)
runStarCurvatureAudit = do
  let dp2D     = seedBoundDipole [0, 0]    [0, 1]    4096
      dp3DLow  = seedBoundDipole [0, 0, 0] [0, 0, 1] 2048
      dp3DHigh = seedBoundDipole [0, 0, 0] [0, 0, 1] 4096
      rim3D    = seedRimSaddle3D 1500
      star2D   = flatStar2D 0 0 1
      star3D   = flatStar3D 0 0 0 2
      starFar  = flatStar3D 10 0 0 2
      (v3, r3) = star3D
      probeQ   = stateQuadrance (seedDirectedPulse {n = 2} [0, 0, 0] (FS FZ) 512)
      uLoad    = diagEmbedNested (foldBox (\i, _, b => setBox (r3 i) (MkBoxInt 5000000) b) (singletonBox v3 (MkBoxInt 5000000)) (finSupportBox 3))
      repUni3D = observeStarCurvature probeQ v3 r3 (mkEvolutionState BoxLeaf uLoad BoxLeaf)
  repVac3D  <- app1 (runLabStarCurvature 3 4 neutral  star3D)
  rep2D     <- app1 (runLabStarCurvature 2 4 dp2D     star2D)
  repLow3D  <- app1 (runLabStarCurvature 3 4 dp3DLow  star3D)
  repHi3D   <- app1 (runLabStarCurvature 3 4 dp3DHigh star3D)
  repFar3D  <- app1 (runLabStarCurvature 3 4 dp3DHigh starFar)
  repSad3D  <- app1 (runLabStarCurvature 3 4 rim3D    star3D)
  let flatOk   = isValidStarCurvatureReport repVac3D && (rvGramDet repVac3D == 0) &&
                 isValidStarCurvatureReport repUni3D && (rvGramDet repUni3D == 0) &&
                 isValidStarCurvatureReport repFar3D && (rvGramDet repFar3D == 0)
      pos2DOk  = isValidStarCurvatureReport rep2D && (rvGramDet rep2D > 0) &&
                 propGt (rvNormalizedDet rep2D) (MkProportion 0 1)
      pos3DOk  = isValidStarCurvatureReport repLow3D &&
                 isValidStarCurvatureReport repHi3D  &&
                 (rvGramDet repLow3D > 0) &&
                 (rvGramDet repHi3D  > rvGramDet repLow3D) &&
                 propGt (rvNormalizedDet repHi3D) (rvNormalizedDet repLow3D)
      saddleOk = isValidStarCurvatureReport repSad3D &&
                 (rvGramDet repSad3D < 0) &&
                 propLt (rvNormalizedDet repSad3D) (MkProportion 0 1)
      pass     = flatOk && pos2DOk && pos3DOk && saddleOk
      lines    =
        [ "----------------------------------------------------------------"
        , "[Audit 10] Emergent Dynamical Star Curvature (Vacuum Flat, Mass-Monotone Positive & Hyperbolic Saddle)"
        , "  * Flatness (vacuum=0, uniform-load=0, spacelike-far=0): ok=" ++ show flatOk ++
          " (det_vac=" ++ show (rvGramDet repVac3D) ++ ", det_uni=" ++ show (rvGramDet repUni3D) ++ ", det_far=" ++ show (rvGramDet repFar3D) ++ ")"
        , "  * 2D & 3D Positive Dipole Curvature (mass-monotone): ok=" ++ show (pos2DOk && pos3DOk) ++
          " (2D=" ++ show (rvNormalizedDet rep2D) ++ ", 3D_2048=" ++ show (rvNormalizedDet repLow3D) ++ ", 3D_4096=" ++ show (rvNormalizedDet repHi3D) ++ ")"
        , "  * 3D Rim-Ring Hollow Center Negative Hyperbolic Saddle: ok=" ++ show saddleOk ++
          " (K_saddle=" ++ show (rvNormalizedDet repSad3D) ++ ")"
        , "  -> Audit 10 pass=" ++ show pass
        ]
  traverse_ putStrLn lines
  pure (pass, lines)
```
