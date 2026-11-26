module Wiki.LensFrameAudits

import Control.App
import Control.App.Console
import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Box
import FinScBox.HereditaryMSet
import FinScBox.Lenses
import FinScSpace
import FinScLens

%default total

--------------------------------------------------------------------------------
-- LIVE LAYER 3 FRAME-COVARIANT OBSERVATION & DEFLECTION SPREAD EXPERIMENTS
-- (Static Layer 2 Chromogeometry & Rotor tests live in FinSc-Space-Wiki.)
--------------------------------------------------------------------------------

public export
stepFlatN : GroupCoord k => Nat -> DynamicsParams -> (1 u : FlatBlackBox k) -> App1 e (FlatBlackBox k)
stepFlatN Z       _ u = App1.pure1 u
stepFlatN (S rem) p u = App1.do
  u1 <- stepFlatWith p u
  stepFlatN rem p u1

public export
stepHereditaryN : Nat -> DynamicsParams -> (1 u : HereditaryBlackBox) -> App1 e HereditaryBlackBox
stepHereditaryN Z       _ u = App1.pure1 u
stepHereditaryN (S rem) p u = App1.do
  u1 <- stepHereditaryWith 3 p u
  stepHereditaryN rem p u1

||| Canonical external observer frame (`N_blue = 4 + 1 + 1 + 4 = 10`).
public export
observerRotor : Rotor
observerRotor = MkRotor 2 (vec3Box 1 (-1) 2)

||| Evolves a 3D dipole in Model A and observes its rotated moment through `PureObservation`.
export
runFlat3DFrame : App1 {u = Any} e (Box BoxInt (Fin 3), Box BoxInt (Fin 3), BoxInt)
runFlat3DFrame = App1.do
  u0  <- bootFlatWith (spaceBasis {n = 3})
  u1  <- injectFlatState (seedBoundDipole (spaceBasis {n = 3}) [1, 0, 0] [0, 0, 1] 2048) u0
  u2  <- stepFlatN 4 (canonDynamicsParams (ModeFactor 1 4)) u1
  obs <- observeFlatPure (observeRotatedMoment3D spaceBasis blueMetric observerRotor) u2
  let MkPureObs u3 mRot _ = obs
  st  <- closeFlat0D u3
  App1.pure (mRot, observeStateMoment3D spaceBasis st, stateQuadrance st)

||| Evolves the same 3D dipole in Model B and observes its rotated moment through `PureObservation`.
export
runHereditary3DFrame : App1 {u = Any} e (Box BoxInt (Fin 3), Box BoxInt (Fin 3), BoxInt)
runHereditary3DFrame = App1.do
  u0  <- bootHereditary0D
  u1  <- injectHereditaryState (seedBoundDipole (pureMSetBasis 3) [1, 0, 0] [0, 0, 1] 2048) u0
  u2  <- stepHereditaryN 4 (canonDynamicsParams (ModeFactor 1 4)) u1
  obs <- observeHereditaryPure
           (\r => observeRotatedMoment3D (pureMSetBasis 3) blueMetric observerRotor
                    (unpackRootToEvolutionState r).stateData) u2
  let MkPureObs u3 mRot _ = obs
  root <- closeHereditary0D u3
  let st = (unpackRootToEvolutionState root).stateData
  App1.pure (mRot, observeStateMoment3D (pureMSetBasis 3) st, stateQuadrance st)

||| Live 2D deflection spread of an 18-sweep directed pulse with and without a top dipole load.
export
runDeflectionSpreads : App1 {u = Any} e (Proportion, Proportion)
runDeflectionSpreads = App1.do
  let lab   = flatLab {n = 2}
      mode  = ModeFactor 1 4
      dpTop = seedBoundDipole lab.labBasis [4, 5] [4, 6] 8192
      pulse = seedDirectedPulse lab.labBasis [0, 0] (FS FZ) 512
  eaVac <- bootInjectAndRun lab mode 18 pulse
  eaBg  <- bootInjectAndRun lab mode 18 dpTop
  eaDp  <- bootInjectAndRun lab mode 18 (dpTop <+> pulse)
  App1.pure ( measureBandDeflectionSpread lab.labBasis (axisAtom 1) (-3) 4 0 eaVac.eaState neutral
            , measureBandDeflectionSpread lab.labBasis (axisAtom 1) (-3) 4 0 eaDp.eaState eaBg.eaState )

export
runFrameAudit : Has [Console] e => App e (Bool, List String)
runFrameAudit = do
  (sVac, sDp)      <- app1 runDeflectionSpreads
  (fRot, fRaw, fQ) <- app1 runFlat3DFrame
  (hRot, hRaw, hQ) <- app1 runHereditary3DFrame
  let deflOk = isAffineRatio sVac && isAffineRatio sDp && isValidProportion sDp && not (sVac == sDp)
      nBlue  = rotorNorm blueMetric observerRotor
      frmOk  = (fRaw == hRaw) && (fRot == hRot) && (fQ == hQ) && (fRaw /= BoxLeaf) &&
               (metricQuadrance blueMetric fRot == nBlue * nBlue * metricQuadrance blueMetric fRaw)
      pass   = deflOk && frmOk
      lines  =
        [ "----------------------------------------------------------------"
        , "[Audit 9-Live] Deflection Spread & Frame-Covariant 3D Observation"
        , "  * Live Load Deflection Spread (18 sweeps): vac=" ++ show sVac ++ ", topDipole=" ++ show sDp ++ ": ok=" ++ show deflOk
        , "  * Frame-Covariant 3D Observation (Space 3 == PureMultiset): raw=" ++ show fRaw ++
          ", rotated=" ++ show fRot ++ ", Q=" ++ show fQ ++ ": ok=" ++ show frmOk
        , "  -> Live Frame Audit pass=" ++ show pass
        ]
  traverse_ putStrLn lines
  pure (pass, lines)

--------------------------------------------------------------------------------
-- AUDIT 10: EMERGENT DYNAMICAL REGGE CURVATURE FROM BLIND `loadMaxel` PACING
--------------------------------------------------------------------------------

||| Evolves a 2D seed inside `FlatBlackBox (Space 2)` and observes Regge curvature via `PureObservation`.
export
runFlat2DRegge : DynamicsParams -> Nat -> EvolutionState (Space 2) -> (SignedCoord, SignedCoord, SignedCoord) -> App1 {u = Any} e ReggeVertexReport
runFlat2DRegge params steps seed (cx, cy, r) = App1.do
  let ax = spaceBasis {n = 2}
      (v0, v1, v2, v3) = reggeStar2D ax cx cy r
  u0  <- bootFlatWith ax
  u1  <- injectFlatState seed u0
  u2  <- stepFlatN steps params u1
  obs <- observeFlatPure (observeReggeVertexStar ax params v0 v1 v2 v3) u2
  let MkPureObs u3 rep _ = obs
  _   <- closeFlat0D u3
  App1.pure rep

||| Evolves a 3D seed inside `FlatBlackBox (Space 3)` and observes Regge curvature via `PureObservation`.
export
runFlat3DRegge : DynamicsParams -> Nat -> EvolutionState (Space 3) -> (SignedCoord, SignedCoord, SignedCoord, SignedCoord) -> App1 {u = Any} e ReggeVertexReport
runFlat3DRegge params steps seed (cx, cy, cz, r) = App1.do
  let ax = spaceBasis {n = 3}
      (v0, v1, v2, v3) = reggeStar3D ax cx cy cz r
  u0  <- bootFlatWith ax
  u1  <- injectFlatState seed u0
  u2  <- stepFlatN steps params u1
  obs <- observeFlatPure (observeReggeVertexStar ax params v0 v1 v2 v3) u2
  let MkPureObs u3 rep _ = obs
  _   <- closeFlat0D u3
  App1.pure rep

||| Evolves a 3D seed inside `HereditaryBlackBox` (`PureMultiset`) and observes Regge curvature via `PureObservation`.
export
runHereditary3DRegge : DynamicsParams -> Nat -> EvolutionState PureMultiset -> (SignedCoord, SignedCoord, SignedCoord, SignedCoord) -> App1 {u = Any} e ReggeVertexReport
runHereditary3DRegge params steps seed (cx, cy, cz, r) = App1.do
  let ax = pureMSetBasis 3
      (v0, v1, v2, v3) = reggeStar3D ax cx cy cz r
  u0  <- bootHereditary0D
  u1  <- injectHereditaryState seed u0
  u2  <- stepHereditaryN steps params u1
  obs <- observeHereditaryPure
           (\root => observeReggeVertexStar ax params v0 v1 v2 v3 (unpackRootToEvolutionState root).stateData)
           u2
  let MkPureObs u3 rep _ = obs
  _   <- closeHereditary0D u3
  App1.pure rep

||| Seeds 3 equal dipoles at the rim vertices of `reggeStar3D ax 0 0 0 2` to form a hollow hyperbolic saddle center.
public export
seedRimSaddle3D : Ord k => AxisBasis k -> BoxInt -> EvolutionState k
seedRimSaddle3D ax amp =
  seedBoundDipole ax [2, -2, 0]  [2, -2, 1] amp <+>
  seedBoundDipole ax [0, 2, -2]  [1, 2, -2] amp <+>
  seedBoundDipole ax [-2, 0, 2]  [-2, 1, 2] amp

export
runReggeCurvatureAudit : Has [Console] e => App e (Bool, List String)
runReggeCurvatureAudit = do
  let pLin = canonDynamicsParams ModeLinear
      pSpr = canonDynamicsParams (ModeFactor 1 4)
      ax2  = spaceBasis {n = 2}
      ax3  = spaceBasis {n = 3}
      ax3B = pureMSetBasis 3
      dp2D     = seedBoundDipole ax2  [0, 0]    [0, 1]    4096
      dp3DLow  = seedBoundDipole ax3  [0, 0, 0] [0, 0, 1] 2048
      dp3DHigh = seedBoundDipole ax3  [0, 0, 0] [0, 0, 1] 4096
      dp3DHiB  = seedBoundDipole ax3B [0, 0, 0] [0, 0, 1] 4096
      rim3D    = seedRimSaddle3D ax3 1500
  repVac3D <- app1 (runFlat3DRegge pSpr 4 neutral  (0, 0, 0, 2))
  repLin3D <- app1 (runFlat3DRegge pLin 4 dp3DHigh (0, 0, 0, 2))
  rep2D    <- app1 (runFlat2DRegge pSpr 4 dp2D     (0, 0, 1))
  repLow3D <- app1 (runFlat3DRegge pSpr 4 dp3DLow  (0, 0, 0, 2))
  repHi3DA <- app1 (runFlat3DRegge pSpr 4 dp3DHigh (0, 0, 0, 2))
  repHi3DB <- app1 (runHereditary3DRegge pSpr 4 dp3DHiB (0, 0, 0, 2))
  repFar3D <- app1 (runFlat3DRegge pSpr 4 dp3DHigh (10, 0, 0, 2))
  repSad3D <- app1 (runFlat3DRegge pSpr 4 rim3D    (0, 0, 0, 2))
  let flatOk   = isValidReggeVertexReport repVac3D && (repVac3D.rvGramDet == 0) &&
                 isValidReggeVertexReport repLin3D && (repLin3D.rvGramDet == 0) &&
                 isValidReggeVertexReport repFar3D && (repFar3D.rvGramDet == 0)
      pos2DOk  = isValidReggeVertexReport rep2D && (rep2D.rvGramDet > 0) &&
                 propGt rep2D.rvNormalizedDet (MkProportion 0 1)
      pos3DOk  = isJust (toSubsetBy isValidReggeVertexReport repLow3D) &&
                 isJust (toSubsetBy isValidReggeVertexReport repHi3DA) &&
                 (repLow3D.rvGramDet > 0) && (repHi3DA.rvGramDet > 0) &&
                 propGt repHi3DA.rvNormalizedDet repLow3D.rvNormalizedDet
      parityOk = repHi3DA == repHi3DB
      saddleOk = isJust (toSubsetBy isValidReggeVertexReport repSad3D) &&
                 (repSad3D.rvGramDet < 0) &&
                 propLt repSad3D.rvNormalizedDet (MkProportion 0 1)
      pass     = flatOk && pos2DOk && pos3DOk && parityOk && saddleOk
      lines    =
        [ "----------------------------------------------------------------"
        , "[Audit 10] Emergent Dynamical Regge Curvature from Blind `loadMaxel` Pacing"
        , "  * Flatness (vacuum / ModeLinear / outside c=1 cone): ok=" ++ show flatOk ++
          " (vac=" ++ show repVac3D.rvGramDet ++ ", lin=" ++ show repLin3D.rvGramDet ++ ", far=" ++ show repFar3D.rvGramDet ++ ")"
        , "  * 2D Dipole Gravity Well (amp=4096, r=1): ok=" ++ show pos2DOk ++
          " -> det>0=" ++ show (rep2D.rvGramDet > 0) ++ ", facesOk=" ++ show (isValidReggeVertexReport rep2D)
        , "  * 3D Dipole Mass Monotonicity (amp=2048 < amp=4096, r=2): ok=" ++ show pos3DOk ++
          " -> det2048>0=" ++ show (repLow3D.rvGramDet > 0) ++ ", det4096>0=" ++ show (repHi3DA.rvGramDet > 0)
        , "  * 3D Model A (Space 3) == Model B (PureMultiset) Parity: ok=" ++ show parityOk
        , "  * 3D Rim-Ring Hyperbolic Saddle (3x amp=1500 at r=2): ok=" ++ show saddleOk ++
          " -> det<0=" ++ show (repSad3D.rvGramDet < 0) ++ ", facesOk=" ++ show (isValidReggeVertexReport repSad3D)
        , "  -> Audit 10 (Dynamical Regge Curvature) pass=" ++ show pass
        ]
  traverse_ putStrLn lines
  pure (pass, lines)
