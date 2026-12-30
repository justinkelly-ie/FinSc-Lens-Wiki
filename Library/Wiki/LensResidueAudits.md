```idris
module Wiki.LensResidueAudits

import Control.App
import Control.App.Console
import Data.List
import FinScBox
import FinScSpaceTime
import FinScLens
import Wiki.LensLoadAudits

%default total

--------------------------------------------------------------------------------
-- AUDIT 6: GOH SPREADS, SUPPORT RESIDUE ATTRACTOR, MAXEL-SEAM & 3D LOAD
--------------------------------------------------------------------------------

public export
PacedWorkStats : Type
PacedWorkStats = Box BoxInt (Fin 3)

public export
pwYields, pwSkips, pwNodes : PacedWorkStats -> Nat
pwYields = boxToNat . lookupBox FZ
pwSkips  = boxToNat . lookupBox (FS FZ)
pwNodes  = boxToNat . lookupBox (FS (FS FZ))

public export
mkPacedWorkStats : (yields, skips, nodes : Nat) -> PacedWorkStats
mkPacedWorkStats y s n = fromSeqBox {n = 3} [cast y, cast s, cast n]

public export
Emergent3DReport : Type
Emergent3DReport = (Nat, Nat, (ExcitationReport, ExcitationReport, ExcitationReport), Bool)

public export
e3AxesCount, e3UnitCount : Emergent3DReport -> Nat
e3AxesCount (a, _, _, _) = a
e3UnitCount (_, u, _, _) = u

public export
e3VacZ, e3TopZ, e3BotZ : Emergent3DReport -> ExcitationReport
e3VacZ (_, _, (v, _, _), _) = v
e3TopZ (_, _, (_, t, _), _) = t
e3BotZ (_, _, (_, _, b), _) = b

public export
e3FlagsOk : Emergent3DReport -> Bool
e3FlagsOk (_, _, _, f) = f

export
runLab3DZBand : App1 {u = Any} e (ExcitationReport, ExcitationReport, ExcitationReport, Bool)
runLab3DZBand = App1.do
  let exc3D  = seedDirectedPulse [0, 0, 0] (FS (FS FZ)) 512
      dpTopZ = seedBoundDipole   [1, 0, 3]  [1, 0, 4]  8192
      dpBotZ = seedBoundDipole   [1, 0, -2] [1, 0, -3] 8192
  eaBgT <- bootInjectAndRun 3 4 dpTopZ
  eaBgB <- bootInjectAndRun 3 4 dpBotZ
  (vZ, balV, antiV, symV) <- runLabExcitationAxis (axisAtom 2) 4 exc3D neutral neutral
  (tZ, balT, antiT, symT) <- runLabExcitationAxis (axisAtom 2) 4 exc3D dpTopZ (eaState eaBgT)
  (bZ, balB, antiB, symB) <- runLabExcitationAxis (axisAtom 2) 4 exc3D dpBotZ (eaState eaBgB)
  let ok = balV && antiV && symV &&
           endAuditFlagsOk eaBgT && balT && antiT && symT &&
           endAuditFlagsOk eaBgB && balB && antiB && symB
  App1.pure (vZ, tZ, bZ, ok)

export
runEmergent3DLoad : App1 {u = Any} e Emergent3DReport
runEmergent3DLoad = App1.do
  let exc3D  = seedDirectedPulse {n = 2} [0, 0, 0] (FS (FS FZ)) 512
      dpTopZ = seedBoundDipole   {n = 3} [1, 0, 3] [1, 0, 4] 8192
      combP  = polarityBox (dpTopZ <+> exc3D)
      axCnt  = boxNonZeroCount (activeAxisAtomsOf 2 combP)
      unCnt  = boxNonZeroCount (activeUnitAxesOf  2 combP)
  (vZ, tZ, bZ, ok3) <- runLab3DZBand
  ep3D <- runUniverseEpoch0D 100
  let epOk = isValidEndAudit ep3D &&
             (boxNonZeroCount (activeAxisAtomsOf 0 (polarityBox (eaState ep3D))) == 3)
  App1.pure (axCnt, unCnt, (vZ, tZ, bZ), ok3 && epOk)

public export
emergent3DCriteriaOk : Emergent3DReport -> Bool
emergent3DCriteriaOk r =
  (e3AxesCount r == 3) &&
  (e3UnitCount r == 6) &&
  e3FlagsOk r &&
  isConservedMonoQuad (erQuad (e3VacZ r)) &&
  isConservedMonoQuad (erQuad (e3TopZ r)) &&
  isConservedMonoQuad (erQuad (e3BotZ r)) &&
  (bpY (erProbe (e3VacZ r)) == MkProportion 1 2) &&
  (bpSy (erProbe (e3VacZ r)) == 0) &&
  (bpX (erProbe (e3TopZ r)) /= bpX (erProbe (e3VacZ r))) &&
  propGt (bpY (erProbe (e3TopZ r))) (MkProportion 1 2) &&
  (bpSy (erProbe (e3TopZ r)) /= 0) &&
  (bpX (erProbe (e3BotZ r)) == bpX (erProbe (e3TopZ r))) &&
  propLt (bpY (erProbe (e3BotZ r))) (MkProportion 1 2) &&
  (addProportion (bpY (erProbe (e3TopZ r))) (bpY (erProbe (e3BotZ r))) == MkProportion 1 1) &&
  (bpSy (erProbe (e3BotZ r)) == negate (bpSy (erProbe (e3TopZ r))))

export
freezeDynamics :
  (minDim, budget, steps : Nat) ->
  EvolutionState ->
  SolidifiedStream EvolutionState
freezeDynamics minDim budget steps =
  freezeStateStreamWith budget steps (stepDynamicsStream minDim)

export
collectPacedWork : Nat -> EvolutionState -> PacedWorkStats
collectPacedWork steps st0 =
  let res = freezeDynamics 2 1000000 steps st0
  in mkPacedWorkStats (ssYieldsUsed res) (ssSkipsUsed res) (nestedNodeCount (throttleBox (residueState res)))

public export
pacedSkipShare : Nat -> Nat -> Proportion
pacedSkipShare y s =
  if y + s == 0 then MkProportion 0 1 else MkProportion (cast s) (cast (y + s))

public export
showPacedStats : PacedWorkStats -> String
showPacedStats w =
  "yields=" ++ show (pwYields w) ++ ", skips=" ++ show (pwSkips w) ++
  " (" ++ show (pacedSkipShare (pwYields w) (pwSkips w)) ++ "), throttleNodes=" ++ show (pwNodes w)

export
runZ12ThrottledRace : (Bool, Nat, Nat, Nat, Nat)
runZ12ThrottledRace =
  let (gb12, _) = selfBoundOfRecBox (spreadZ 12)
      quota  = gb12 * 40
      dp1    = seedBoundDipole [4, 5] [4, 6] 1
      dp8192 = seedBoundDipole [4, 5] [4, 6] 8192
      rFast  = freezeDynamics 2 quota 12 dp1
      rBrake = freezeDynamics 2 quota 12 dp8192
      ok = (freezeReason rFast == StepHorizonReached) && (freezeReason rBrake == YieldExhausted) &&
           (ssSkipsUsed rFast == 0) && (ssSkipsUsed rBrake > 100) && (ssStepsUsed rFast >= 3 * ssStepsUsed rBrake)
  in (ok, quota, ssStepsUsed rFast, ssStepsUsed rBrake, ssSkipsUsed rBrake)

export
auditCoupledSourceFlow : (Bool, BoxInt, BoxInt)
auditCoupledSourceFlow =
  let eSrc0 : Configuration
      eSrc0 = wrapRecBox (mkRecBoxCoord [0, 8]) + wrapRecBox (mkRecBoxCoord [0, -4]) + wrapRecBox (mkRecBoxCoord [0, 0])
      stepF = stepCoupledSourceFlow 2 50
      qBud  = the Nat 10000
      s1    = residueState (freezeStateStreamWith qBud 1 stepF (neutral, eSrc0))
      s2    = residueState (freezeStateStreamWith qBud 1 stepF s1)
      s3    = residueState (freezeStateStreamWith qBud 1 stepF s2)
      s6    = residueState (freezeStateStreamWith qBud 3 stepF s3)
      qU1   = stateTotalQuadrance (fst s1)
      qU2   = stateTotalQuadrance (fst s2)
      qU3   = stateTotalQuadrance (fst s3)
      qU6   = stateTotalQuadrance (fst s6)
      ok    = (qU1 > 0) && (qU1 <= 2500) && (qU2 > qU1) && (qU2 <= 5000) &&
              (qU3 > qU2) && (qU3 <= 7500) && (snd s3 == emptyRecBox) &&
              (qU6 <= qU3) && (qU6 > 0) &&
              (stateNetSum (fst s6) == 0)
  in (ok, qU3, qU6)

||| One cosmological cycle where `eSrc : SupportResidue` (`RecBox MultisetBit`) serves as BOTH `GohBound` clock
||| AND boundary bond reservoir feeding an empty universe, quenching to the next `SupportResidue`.
export
runResidueCycle : (qAmp : BoxInt) -> SupportResidue -> (SupportResidue, Nat, Nat, BoxInt, Bool)
runResidueCycle qAmp eSrc =
  let (bnd, sBud) = selfBoundOfRecBox eSrc
      rCyc   = freezeStateStreamWith (bnd * 25) (max 4 sBud)
                                     (stepCoupledSourceFlow 2 qAmp)
                                     (neutral, the Configuration (castSupportRecBox eSrc))
      uOut   = fst (residueState rCyc)
      remSrc = snd (residueState rCyc)
      qOut   = stateTotalQuadrance uOut
      nextR  = the SupportResidue (castSupportRecBox (packEvolutionStateToRoot emptyRecBox uOut))
      ok     = (bnd > 0) && (sBud > 0) && (ssStepsUsed rCyc > 0) &&
               (qOut > 0) && (fastPeelWorkRecBox remSrc < fastPeelWorkRecBox eSrc) &&
               (stateNetSum uOut == 0) &&
               (freezeReason rCyc == YieldExhausted || freezeReason rCyc == StepHorizonReached)
  in (nextR, bnd, ssStepsUsed rCyc, qOut, ok)

export
runResidueChain : Nat -> BoxInt -> SupportResidue -> (Bool, Bool, List (Nat, Nat, BoxInt), SupportResidue)
runResidueChain Z       _    eSrc = (True, False, [], eSrc)
runResidueChain (S Z)   qAmp eSrc =
  let (nextR, bnd, sw, qOut, ok) = runResidueCycle qAmp eSrc
  in (ok, nextR == eSrc, [(bnd, sw, qOut)], nextR)
runResidueChain (S rem) qAmp eSrc =
  let (nextR, bnd, sw, qOut, ok)           = runResidueCycle qAmp eSrc
      (restOk, fixedPt, restTrace, finalR) = runResidueChain rem qAmp nextR
  in (ok && restOk, fixedPt, (bnd, sw, qOut) :: restTrace, finalR)

export
seedToFirstResidue : EvolutionState -> SupportResidue
seedToFirstResidue seedPure =
  let rCyc1 = freezeDynamics 2 600 4 seedPure
  in castSupportRecBox (packEvolutionStateToRoot emptyRecBox (residueState rCyc1))

export
auditResidueBoundChain : (Bool, Bool, Bool, Bool, List (Nat, Nat, BoxInt), List (Nat, Nat, BoxInt))
auditResidueBoundChain =
  let suppA = seedToFirstResidue (seedBoundDipole [4, 5] [4, 6] 8192)
      suppB = seedToFirstResidue (seedDirectedPulse [0, -3] (FS FZ) 2048 <+>
                                  seedDirectedPulse [0, 3] (FS FZ) 2048)
      (okA, fixA, trA, lastA) = runResidueChain 4 50 suppA
      (okB, fixB, trB, lastB) = runResidueChain 4 50 suppB
  in (okA && okB && fixA, fixA, fixB, lastA == lastB, trA, trB)

export
auditActiveUniversePair : (Bool, BoxInt, BoxInt, BoxInt, BoxInt)
auditActiveUniversePair =
  let seam       = polarityBox (seedEdgeFlux [0, 0] [1, 0] 1 <+> seedEdgeFlux [0, 1] [1, 1] 1)
      uA0        = seedEdgeFlux [0, 0] [1, 0] 200 <+> seedEdgeFlux [0, 1] [1, 1] 120
      qA0        = stateQuadrance uA0
      qBud       = the Nat 10000
      stepPair   = stepCoupledUniversePair 2 seam 50
      (uA3, uB3) = residueState (freezeStateStreamWith qBud 3 stepPair (uA0, neutral))
      (uA6, uB6) = residueState (freezeStateStreamWith qBud 3 stepPair (uA3, uB3))
      qA3 = stateTotalQuadrance uA3; qB3 = stateTotalQuadrance uB3
      qA6 = stateTotalQuadrance uA6; qB6 = stateTotalQuadrance uB6
      ok  = (qA3 < qA0) && (qB3 > 0) && (qA3 + qB3 <= qA0) &&
            (qA6 + qB6 <= qA3 + qB3) && (abs (qA6 - qB6) < qA0) &&
            (stateNetSum uA6 == 0) &&
            (stateNetSum uB6 == 0)
  in (ok, qA3, qB3, qA6, qB6)

export
auditGohSpreadPoly : (Bool, List String)
auditGohSpreadPoly =
  let psi     = gohPsiFactor
      factOk  = all id
        [ all (\n => spreadZ n == productRecBox (gohDivisorFactors n)) (the (List Nat) [1..12])
        , gohDivisorFactors 6 .*. gohDivisorFactors 10 == gohDivisorFactors 2
        , productRecBox (gohDivisorFactors 6 - gohDivisorFactors 2) == divExactPoly (spreadZ 6) (spreadZ 2)
        ]
      rootOk  = all id
        [ evalPolyAt (psi 2)  (the BoxInt 2) == 2,   evalPolyAt (psi 3)  (the BoxInt 3) == 0
        , evalPolyAt (psi 4)  (the BoxInt 2) == 0,   evalPolyAt (psi 6)  (the BoxInt 1) == 0
        , evalPolyAt (psi 2)  (the BoxInt 0) == 4,   evalPolyAt (psi 3)  (the BoxInt 0) == 9
        , evalPolyAt (psi 4)  (the BoxInt 0) == 4,   evalPolyAt (psi 5)  (the BoxInt 0) == 25
        , evalPolyAt (psi 6)  (the BoxInt 0) == 1,   evalPolyAt (psi 7)  (the BoxInt 0) == 49
        , evalPolyAt (psi 8)  (the BoxInt 0) == 4,   evalPolyAt (psi 9)  (the BoxInt 0) == 9
        , evalPolyAt (psi 10) (the BoxInt 0) == 1,   evalPolyAt (psi 11) (the BoxInt 0) == 121
        , evalPolyAt (psi 12) (the BoxInt 0) == 1
        ]
      fibOk = all (\(n, v) => evalPolyAt (spreadZ n) (the BoxInt 5) == v)
        (the (List (Nat, BoxInt)) [(1, 5), (2, -5), (3, 20), (4, -45), (5, 125), (6, -320)])
      z2 = spreadZ 2; z3 = spreadZ 3; z4 = spreadZ 4; z5 = spreadZ 5
      z6 = spreadZ 6; z8 = spreadZ 8; z9 = spreadZ 9; z10 = spreadZ 10; z12 = spreadZ 12
      compOk = all (\(p, q, r) => evalPolyAt p q == r)
        [(z2, z2, z4), (z2, z3, z6), (z3, z2, z6), (z2, z4, z8), (z3, z3, z9), (z2, z5, z10), (z5, z2, z10), (z3, z4, z12), (z4, z3, z12)]
      MkQuadraticTriple _ b1 r1 = pythPowerTriple 1 gohBaseGenerator
      numG        = 4 * b1 * b1
      denG        = r1 * r1
      homogOk     = all (\y => let MkQuadraticTriple _ by _ = pythPowerTriple y gohBaseGenerator
                               in evalHomogPoly y (spreadZ y) numG denG == 4 * by * by)
                        (the (List Nat) [1, 2, 3, 4])
      frz6    = freezeGohSpreadStream 6
      frz10   = freezeGohSpreadStream 10
      yBound6  = ssYieldsUsed frz6 + ssRemYield frz6
      yBound10 = ssYieldsUsed frz10 + ssRemYield frz10
      yUsed10  = ssYieldsUsed frz10
      sUsed10  = ssStepsUsed frz10
      frzOk = all id
        [ residueState frz6 == z6, ssYieldsUsed frz6 == 4, ssStepsUsed frz6 == 6, ssYieldsUsed frz6 <= yBound6, freezeReason frz6 == NaturalCompletion
        , residueState frz10 == z10, yUsed10 == 4, sUsed10 == 10, yUsed10 <= yBound10, freezeReason frz10 == NaturalCompletion
        ]
      (selfTimeOk, _, cycDil, cycDen, sDen) = runZ12ThrottledRace
      (coupledOk, qU3, qU6)                 = auditCoupledSourceFlow
      (resCycleOk, fixA, fixB, sameAttr, resTrace, resTraceB) = auditResidueBoundChain
      (activePairOk, pQA3, pQB3, pQA6, pQB6)                  = auditActiveUniversePair
      gohOk = all id [factOk, rootOk, fibOk, compOk, homogOk, frzOk, selfTimeOk, coupledOk, resCycleOk, activePairOk]
      lines =
        [ "  * 6-A (RecBox BoxInt) Goh Spread Polynumber Algebra & Coupled Multiset Dynamics (" ++ show gohOk ++ "):"
        , "    - Factorization Z_n == prod_{d|n} Psi_d (n=1..12 in (RecBox BoxInt)) : " ++ show factOk
        , "    - Prime Roots & von Mangoldt Spectrum (Psi_3(3)=0, Psi_4(2)=0, Psi_6(1)=0, Psi_{p^k}(0)=p^2, Psi_comp(0)=1): " ++ show rootOk
        , "    - Fibonacci Specialization Z_n(5) == (-1)^(n-1) * 5 * F_n^2 (n=1..6): " ++ show fibOk
        , "    - Semigroup Composition (Z_2 o Z_2 = Z_4, Z_2 o Z_3 = Z_6, Z_2 o Z_5 = Z_10, Z_3 o Z_4 = Z_12): " ++ show compOk
        , "    - Exact Pythagorean Power Homogenization R_1^(2y) Z_y(4 B_1^2 / R_1^2) == 4 B_y^2 (m=8, y=1..4): " ++ show homogOk
        , "    - Support -> selfBoundOfRecBox -> freezeTimeStreamWith(Z_6 & Z_10): ok=" ++ show frzOk ++
          " (Z_10 yieldBound=" ++ show yBound10 ++ ", yields=" ++ show yUsed10 ++
          ", steps=" ++ show sUsed10 ++ ", skips=6 at d=3,4,6,7,8,9 cost 0 GohBound)"
        , "    - Live GohBound Time Dilation (bound=1640 from Z_12): ok=" ++ show selfTimeOk ++
          " (unthrottled sweeps=" ++ show cycDil ++ " [0 skips] vs load-throttled dipole sweeps=" ++
          show cycDen ++ " [" ++ show sDen ++ " StreamSkips cost 0 GohBound])"
        , "    - Signed Coupled Reservoir Flow (E_src[3x2500=7500, y in {-4,0,8}] -> U -> cooling): ok=" ++ show coupledOk ++
          " (Q(U_3)=" ++ show qU3 ++ " [E_src=[]], Q(U_6)=" ++ show qU6 ++ " <= Q(U_3), net=0)"
        , "    - 5-Cycle SupportResidue Attractor & Basin Check (Dipole vs 2-Pulse): ok=" ++ show resCycleOk ++
          " (fixA=" ++ show fixA ++ ", fixB=" ++ show fixB ++ ", sameAttractor=" ++ show sameAttr ++
          ", A=" ++ show resTrace ++ ", B=" ++ show resTraceB ++ ", net=0)"
        , "    - Local Nested-Seam Coupling (universal law across 2-bond wall, maskByBox): ok=" ++ show activePairOk ++
          " (t3: [" ++ show pQA3 ++ "," ++ show pQB3 ++ "] -> t6: [" ++ show pQA6 ++ "," ++ show pQB6 ++ "], netA=netB=0)"
        ]
  in (gohOk, lines)

export
buildAudit6Report : Emergent3DReport -> (Bool, List String)
buildAudit6Report e3D =
  let (gohOk, gohLines) = auditGohSpreadPoly
      wDp               = collectPacedWork 8 (seedBoundDipole [4, 5] [4, 6] 8192)
      wQuant            = collectPacedWork 8 (seedBoundDipole [4, 5] [4, 6] 1)
      ok3D              = emergent3DCriteriaOk e3D
      quiescenceOk      =
        propGe (pacedSkipShare (pwYields wDp) (pwSkips wDp)) (MkProportion 3 10) &&
        propLt (pacedSkipShare (pwYields wQuant) (pwSkips wQuant)) (MkProportion 3 100)
      pass              = gohOk && ok3D && quiescenceOk
      lines             =
        [ "----------------------------------------------------------------"
        , "[Audit 6] Goh Spread Polynumbers, SupportResidue Attractor, Nested-Seam & 3D Load"
        ] ++ gohLines ++
        [ "  * 6-B Universal-Law StreamSkip Quiescence (" ++ show quiescenceOk ++ "):"
        , "    - dense(8192): " ++ showPacedStats wDp ++ " | quantum(1): " ++ showPacedStats wQuant
        , "  * 6-3D Emergent 3D Causal Load (" ++ show ok3D ++
          ", axes=" ++ show (e3AxesCount e3D) ++ ", neighbors=" ++ show (e3UnitCount e3D) ++ "):"
        , "    - 3D Vacuum Z-Band -> " ++ showExcitationReport (e3VacZ e3D)
        , "    - 3D +Z Dipole     -> " ++ showExcitationReport (e3TopZ e3D)
        , "    - 3D -Z Dipole     -> " ++ showExcitationReport (e3BotZ e3D)
        , "  * Gate Audit: gohSpreadOk=" ++ show gohOk ++
          ", quiescenceOk=" ++ show quiescenceOk ++ ", emergent3D=" ++ show ok3D
        , "  -> Audit 6 pass=" ++ show pass
        ]
  in (pass, lines)

export
runAudit6 : Has [Console] e => App e (Bool, List String)
runAudit6 = do
  e3D <- app1 runEmergent3DLoad
  let res = buildAudit6Report e3D
  traverse_ putStrLn (snd res)
  pure res

--------------------------------------------------------------------------------
-- AUDIT 7: DELAYED ANNIHILATION, STRING-BREAKING THRESHOLD & GOHBOUND LIFETIME
--------------------------------------------------------------------------------

export
countCoreResidenceSweeps : Nat -> EvolutionState -> (Nat, Proportion)
countCoreResidenceSweeps Z       st = (0, fieldCoreQuadranceShare [-1, -1] [1, 2] st)
countCoreResidenceSweeps (S rem) st =
  let (st1, _) = stepDynamics 2 st
      cShare   = fieldCoreQuadranceShare [-1, -1] [1, 2] st1
      (k, fin) = countCoreResidenceSweeps rem st1
  in (if propGe cShare (MkProportion 3 4) then S k else k, fin)

export
audit7A : (Bool, String)
audit7A =
  let r0 = freezeDynamics 2 100000 8 (seedBoundDipole [0, 0] [0, 0] 1400)
      ok = all id
             [ freezeReason r0 == NaturalCompletion, ssStepsUsed r0 == 0
             , ssYieldsUsed r0 == 0, ssSkipsUsed r0 == 0, stateTotalQuadrance (residueState r0) == 0
             ]
      ln = "  * 7-A Coincident d=0 Vacuum Collapse: ok=" ++ show ok ++
           " (reason=" ++ show (freezeReason r0) ++ ", steps=" ++ show (ssStepsUsed r0) ++
           ", yields=" ++ show (ssYieldsUsed r0) ++ ", Q=" ++ show (stateTotalQuadrance (residueState r0)) ++ ")"
  in (ok, ln)

export
audit7B : (Bool, List String)
audit7B =
  let seedD1 = seedBoundDipole [0, 0]  [0, 1] 1400
      seedD6 = seedBoundDipole [0, -3] [0, 3] 1400
      r1     = freezeDynamics 2 100000 8 seedD1
      r6     = freezeDynamics 2 100000 8 seedD6
      sk1    = ssSkipsUsed r1
      sk6    = ssSkipsUsed r6
      thr1   = nestedNodeCount (throttleBox (residueState r1))
      thr6   = nestedNodeCount (throttleBox (residueState r6))
      sh1    = fieldCoreQuadranceShare [-1, -1] [1, 2] (residueState r1)
      sh6    = fieldCoreQuadranceShare [-1, -1] [1, 2] (residueState r6)
      ok = all id
             [ stateQuadrance seedD1 == 7840000, stateQuadrance seedD6 == 7840000
             , ssStepsUsed r1 == 8, ssStepsUsed r6 == 8
             , sk1 > 0, thr1 > 0
             , ssYieldsUsed r6 >= 2 * ssYieldsUsed r1
             , propGe sh1 (MkProportion 85 100), propLt sh6 (MkProportion 1 5)
             , stateTotalQuadrance (residueState r1) <= stateQuadrance seedD1
             , stateTotalQuadrance (residueState r6) <= stateQuadrance seedD6
             , stateNetSum (residueState r1) == 0, stateNetSum (residueState r6) == 0
             ]
      lns = [ "  * 7-B Pair-Separation / String-Breaking Threshold (amp=1400, Q0=7840000, 8 sweeps): ok=" ++ show ok
            , "    - d=1 bound  ([0,0]/[0,1]) : yields=" ++ show (ssYieldsUsed r1) ++ ", skips=" ++ show sk1 ++ ", core=" ++ show sh1 ++ ", thrNodes=" ++ show thr1
            , "    - d=6 broken ([0,-3]/[0,3]): yields=" ++ show (ssYieldsUsed r6) ++ ", skips=" ++ show sk6 ++ ", core=" ++ show sh6 ++ ", thrNodes=" ++ show thr6
            ]
  in (ok, lns)

export
audit7C : (Bool, List String)
audit7C =
  let dpSep  = seedBoundDipole [0, -1] [0, 2] 4096
      dp4096 = seedBoundDipole [0, 0]  [0, 1] 4096
      (tauSep, finSep)   = countCoreResidenceSweeps 10 dpSep
      (tauTrap, finTrap) = countCoreResidenceSweeps 10 dp4096
      (raceOk, quota, stepsFast, stepsBrake, skBrake) = runZ12ThrottledRace
      ok = all id
             [ tauTrap >= 9, tauTrap > tauSep
             , propGe finTrap (MkProportion 85 100), propLt finSep (MkProportion 80 100)
             , raceOk
             ]
      lns = [ "  * 7-C Bound vs Separated Core Residence & GohBound Lifetime: ok=" ++ show ok
            , "    - Core>=75% sweeps (amp=4096, 10 sweeps): separated=" ++ show tauSep ++ " (fin=" ++ show finSep ++ ") vs bound=" ++ show tauTrap ++ " (fin=" ++ show finTrap ++ ")"
            , "    - Intrinsic GohBound=" ++ show quota ++ " (Z_12): quantum(amp=1)=" ++ show stepsFast ++ " sweeps (skips=0) vs dense(amp=8192)=" ++ show stepsBrake ++ " sweeps (skips=" ++ show skBrake ++ ")"
            ]
  in (ok, lns)

export
buildAudit7Report : (Bool, List String)
buildAudit7Report =
  let (okA, lnA)  = audit7A
      (okB, lnsB) = audit7B
      (okC, lnsC) = audit7C
      pass = okA && okB && okC
      lines = [ "----------------------------------------------------------------"
              , "[Audit 7] Delayed Annihilation, String-Breaking Threshold & GohBound Lifetime"
              , lnA
              ] ++ lnsB ++ lnsC ++
              [ "  -> Audit 7 pass=" ++ show pass ]
  in (pass, lines)

export
runAudit7 : Has [Console] e => App e (Bool, List String)
runAudit7 = do
  let res = buildAudit7Report
  traverse_ putStrLn (snd res)
  pure res

--------------------------------------------------------------------------------
-- AUDIT 8: DYNAMICAL PHYSICS BENCHMARKS & FREEZE-OUT NON-COLLAPSE INVARIANTS
--------------------------------------------------------------------------------

||| Zero-sum 2x2 antisymmetric edge-flux plaquette with quadrance `4 * amp^2` and net sum `0`.
export
seedFluxPlaquette : (x, y : SignedCoord) -> BoxInt -> EvolutionState
seedFluxPlaquette x y amp =
  let c00 : Space 2; c00 = [x,     y]
      c10 : Space 2; c10 = [x + 1, y]
      c11 : Space 2; c11 = [x + 1, y + 1]
      c01 : Space 2; c01 = [x,     y + 1]
  in seedEdgeFlux c00 c10 amp <+>
     seedEdgeFlux c10 c11 amp <+>
     seedEdgeFlux c01 c11 (negate amp) <+>
     seedEdgeFlux c00 c01 (negate amp)

export
audit8A1 : (Bool, String)
audit8A1 =
  let bathPair = the (SignedCoord -> EvolutionState) (\k => seedBoundDipole [k, 0] [k, 1] 2048)
      ks       = the (List SignedCoord) [0, 1, 2, 3, 4, 5, 6, 7]
      symBath  = foldl (<+>) (the EvolutionState neutral) (map (\k => bathPair k <+> negM (bathPair k)) ks)
      skewBath = symBath <+> bathPair 7
      rSymB    = freezeDynamics 2 100000 8 symBath
      rSkB     = freezeDynamics 2 100000 8 skewBath
      skSkB    = ssSkipsUsed rSkB
      resSk    = the SupportResidue (castSupportRecBox (packEvolutionStateToRoot emptyRecBox (residueState rSkB)))
      ok = all id
             [ isCleanVacuumClose (classifyUniverseClose (packEvolutionStateToRoot emptyRecBox symBath))
             , freezeReason rSymB == NaturalCompletion, ssStepsUsed rSymB == 0
             , stateQuadrance symBath == 0
             , not (isCleanVacuumClose (classifyUniverseClose (packEvolutionStateToRoot emptyRecBox (residueState rSkB))))
             , ssStepsUsed rSkB == 8, skSkB > 0, stateTotalQuadrance (residueState rSkB) > 0
             , stateNetSum (residueState rSkB) == 0
             , resSk /= emptyRecBox
             ]
      ln = "  * 8-A-1 1-in-8 CP-Like Skew Bath (amp=2048): ok=" ++ show ok ++
           " (symSteps=" ++ show (ssStepsUsed rSymB) ++ ", skewSkips=" ++ show skSkB ++
           ", skewQ=" ++ show (stateTotalQuadrance (residueState rSkB)) ++ ")"
  in (ok, ln)

export
audit8A2 : (Bool, String)
audit8A2 =
  let edge2000 = seedEdgeFlux [0, 0] [1, 0] 2000
      loop1000 = seedFluxPlaquette 0 0 1000
      rEdge    = freezeDynamics 2 100000 8 edge2000
      rLoop    = freezeDynamics 2 100000 8 loop1000
      skEdge   = ssSkipsUsed rEdge
      skLoop   = ssSkipsUsed rLoop
      ok = all id
             [ stateQuadrance edge2000 == 4000000, stateQuadrance loop1000 == 4000000
             , skEdge > 0, skLoop < skEdge
             , ssYieldsUsed rLoop < ssYieldsUsed rEdge
             , stateNetSum (residueState rEdge) == 0, stateNetSum (residueState rLoop) == 0
             ]
      ln = "  * 8-A-2 Equal-Q0 Topology Comparison (Q0=4000000, 8 sweeps): ok=" ++ show ok ++
           " (edgeSkips=" ++ show skEdge ++ ", edgeYields=" ++ show (ssYieldsUsed rEdge) ++
           " vs loopSkips=" ++ show skLoop ++ ", loopYields=" ++ show (ssYieldsUsed rLoop) ++ ")"
  in (ok, ln)

export
audit8A3 : (Bool, String)
audit8A3 =
  let vL     = seedFluxPlaquette 0 0 1050
      vR     = seedFluxPlaquette 1 0 1050
      vAnn   = vL <+> negM vL
      vSame  = vL <+> vR
      vOpp   = vL <+> negM vR
      rAnn   = freezeDynamics 2 100000 6 vAnn
      rSame  = freezeDynamics 2 100000 6 vSame
      rOpp   = freezeDynamics 2 100000 6 vOpp
      skAnn  = ssSkipsUsed rAnn
      skSame = ssSkipsUsed rSame
      skOpp  = ssSkipsUsed rOpp
      thrOpp = nestedNodeCount (throttleBox (residueState rOpp))
      ok = all id
             [ freezeReason rAnn == NaturalCompletion, ssStepsUsed rAnn == 0, skAnn == 0, stateTotalQuadrance (residueState rAnn) == 0
             , nestedNodeCount (polarityBox vSame) == 12, stateQuadrance vSame == 6615000
             , nestedNodeCount (polarityBox vOpp) == 14, stateQuadrance vOpp == 11025000
             , skOpp > skSame, thrOpp > 0
             ]
      ln = "  * 8-A-3 Vortex Plaquette Collisions (amp=1050): ok=" ++ show ok ++
           " (d0Q=" ++ show (stateTotalQuadrance (residueState rAnn)) ++
           ", same[edges=" ++ show (nestedNodeCount (polarityBox vSame)) ++ ",skips=" ++ show skSame ++ "]" ++
           ", opp[edges=" ++ show (nestedNodeCount (polarityBox vOpp)) ++ ",skips=" ++ show skOpp ++ ",thr=" ++ show thrOpp ++ "])"
  in (ok, ln)

export
audit8B : (Bool, List String)
audit8B =
  let dp1400     = seedBoundDipole [0, 0] [0, 1] 1400
      rZero      = freezeDynamics 2 0   8 dp1400
      rExh       = freezeDynamics 2 600 8 dp1400
      closeZero  = classifyUniverseClose (packEvolutionStateToRoot emptyRecBox (residueState rZero))
      closeExh   = classifyUniverseClose (packEvolutionStateToRoot emptyRecBox (residueState rExh))
      invFreezeOutPreservesResidue =
        not (isCleanVacuumClose closeZero) &&
        not (isCleanVacuumClose closeExh) &&
        closeNetSum closeZero == 0 &&
        closeNetSum closeExh  == 0 &&
        freezeReason rZero == YieldExhausted &&
        ssRemYield rZero == 0 &&
        stateTotalQuadrance (residueState rZero) == 7840000 &&
        freezeReason rExh == YieldExhausted &&
        ssStepsUsed rExh > 0 &&
        stateTotalQuadrance (residueState rExh) > 0
      rootDp            = packEvolutionStateToRoot emptyRecBox dp1400
      unprunedNodeSlack = minus (recBoxNodeCount rootDp) (recBoxNonZeroCount rootDp)
      (unsplitBound, _) = selfBoundOfRecBox (scalarKeyRecBox 1)
      invZeroPrunedSupportBound =
        unprunedNodeSlack == 0 &&
        rootDp /= emptyRecBox &&
        unsplitBound > 0
      rHoriz = freezeDynamics 2 100000 8 dp1400
      q8Tot  = stateTotalQuadrance (residueState rHoriz)
      invSeparatedDipolePersists =
        freezeReason rHoriz == StepHorizonReached &&
        q8Tot * 4 >= stateQuadrance dp1400 &&
        q8Tot <= stateQuadrance dp1400 &&
        stateQuadrance (residueState rHoriz) > 0 &&
        stateMatterQuadrance (residueState rHoriz) > 0 &&
        stateNetSum (residueState rHoriz) == 0
      closeTag =
        let (t, wk, netS, _) = closeExh
        in if isCleanVacuumClose closeExh
             then "CleanVacuumCollapse"
             else "FrozenAtHorizon(time=" ++ show t ++ ", work=" ++ show wk ++ ", net=" ++ show netS ++ ")"
      ok  = invFreezeOutPreservesResidue && invZeroPrunedSupportBound && invSeparatedDipolePersists
      lns = [ "  * 8-B Freeze-Out, Zero-Pruning & Separated-Dipole Persistence Invariants: ok=" ++ show ok
            , "    - YieldExhausted preserves non-zero residue: ok=" ++ show invFreezeOutPreservesResidue ++
              " (Q_0=" ++ show (stateTotalQuadrance (residueState rZero)) ++
              ", Q_exh=" ++ show (stateTotalQuadrance (residueState rExh)) ++
              ", close=" ++ closeTag ++ ")"
            , "    - Canonical zero-pruning & positive active-support GohBound: ok=" ++ show invZeroPrunedSupportBound ++
              " (slack=" ++ show unprunedNodeSlack ++ " on " ++ show (recBoxNodeCount rootDp) ++
              " nodes, scalarKey(1) boundSteps=" ++ show unsplitBound ++ ")"
            , "    - Separated dipole persists & condenses bound matter under local evolution: ok=" ++ show invSeparatedDipolePersists ++
              " (8-sweep reason=" ++ show (freezeReason rHoriz) ++ ", Q8_tot=" ++ show q8Tot ++
              "/" ++ show (stateQuadrance dp1400) ++ ")"
            ]
  in (ok, lns)

export
buildAudit8Report : (Bool, List String)
buildAudit8Report =
  let (ok1, ln1) = audit8A1
      (ok2, ln2) = audit8A2
      (ok3, ln3) = audit8A3
      (okB, lnsB) = audit8B
      pass = ok1 && ok2 && ok3 && okB
      lines = [ "----------------------------------------------------------------"
              , "[Audit 8] Dynamical Physics Benchmarks & Freeze-Out Non-Collapse Invariants"
              , ln1
              , ln2
              , ln3
              ] ++ lnsB ++
              [ "  -> Audit 8 pass=" ++ show pass ]
  in (pass, lines)

export
runAudit8 : Has [Console] e => App e (Bool, List String)
runAudit8 = do
  let res = buildAudit8Report
  traverse_ putStrLn (snd res)
  pure res
```
