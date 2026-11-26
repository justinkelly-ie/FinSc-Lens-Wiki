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
