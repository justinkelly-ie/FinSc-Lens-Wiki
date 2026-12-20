```idris
module Wiki.LensRelicAudits

import Control.App
import Control.App.Console
import Data.List
import FinScBox
import FinScSpaceTime
import FinScLens
import Wiki.LensLoadAudits

%default total

--------------------------------------------------------------------------------
-- AUDIT 6: GOH SPREADS, TOPOLOGICAL RELIC ATTRACTOR, MAXEL-SEAM & 3D PARITY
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
Emergent3DReport = (Nat, Nat, (ExcitationReport, ExcitationReport, ExcitationReport), (Bool, Bool))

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
e3Parity3D, e3FlagsOk : Emergent3DReport -> Bool
e3Parity3D (_, _, _, (p, _)) = p
e3FlagsOk  (_, _, _, (_, f)) = f

export
runLab3DZBand :
  GroupCoord k =>
  BlackBoxLab e box k ->
  App1 {u = Any} e (ExcitationReport, ExcitationReport, ExcitationReport, Bool)
runLab3DZBand lab = App1.do
  let ax     = lab.labBasis
      exc3D  = seedDirectedPulse ax [0, 0, 0] (FS (FS FZ)) 512
      dpTopZ = seedBoundDipole   ax [1, 0, 3]  [1, 0, 4]  8192
      dpBotZ = seedBoundDipole   ax [1, 0, -2] [1, 0, -3] 8192
  (vZ, balV, antiV, symV) <- runLabExcitationAxis lab (axisAtom 2) 6 exc3D neutral neutral
  (tZ, okT)               <- runBgExcitationAxis  lab (axisAtom 2) 6 exc3D dpTopZ
  (bZ, okB)               <- runBgExcitationAxis  lab (axisAtom 2) 6 exc3D dpBotZ
  App1.pure (vZ, tZ, bZ, balV && antiV && symV && okT && okB)

export
runEmergent3DLoad : App1 {u = Any} e Emergent3DReport
runEmergent3DLoad = App1.do
  let exc3DB  = seedDirectedPulse {n = 2} (recBoxBasis 3) [0, 0, 0] (FS (FS FZ)) 512
      dpTopZB = seedBoundDipole   {n = 3} (recBoxBasis 3) [1, 0, 3] [1, 0, 4] 8192
      combP   = polarityBox (dpTopZB <+> exc3DB)
      axCnt   = boxNonZeroCount (activeAxisAtomsOf (recBoxBasis 2) combP)
      unCnt   = boxNonZeroCount (activeUnitAxesOf  (recBoxBasis 2) combP)
  resA <- runLab3DZBand (flatLab {n = 3})
  resB <- runLab3DZBand (hereditaryLab 2)
  ep3D <- runHereditaryEpoch0D 100
  let (vZA, _,   _,   okA) = resA
      (vZB, tZB, bZB, okB) = resB
      epOk  = isValidEndAudit ep3D &&
              (boxNonZeroCount (activeAxisAtomsOf emptyAxisBasis (polarityBox (eaState ep3D))) == 3)
      par3D = (bpY (erProbe vZA) == bpY (erProbe vZB)) && (bpSy (erProbe vZA) == bpSy (erProbe vZB))
  App1.pure (axCnt, unCnt, (vZB, tZB, bZB), (par3D, okA && okB && epOk))

public export
emergent3DCriteriaOk : Emergent3DReport -> Bool
emergent3DCriteriaOk r =
  (e3AxesCount r == 3) &&
  (e3UnitCount r == 6) &&
  e3Parity3D r &&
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
  GroupCoord k =>
  AxisBasis k ->
  (budget, steps : Nat) ->
  EvolutionState k ->
  SolidifiedStream (EvolutionState k)
freezeDynamics ax budget steps =
  freezeStateStreamWith (MkGohBound budget) steps (stepDynamicsStream ax)

export
collectPacedWork : Nat -> EvolutionState (Space 2) -> PacedWorkStats
collectPacedWork steps st0 =
  let relic = freezeDynamics (spaceBasis {n = 2}) 1000000 steps st0
  in mkPacedWorkStats (ssYieldsUsed relic) (ssSkipsUsed relic) (nestedNodeCount (throttleBox relic.relicState))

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
check4SweepSkipParity3D :
  EvolutionState (Space 3) ->
  EvolutionState (RecBox BoxInt) ->
  (Bool, Nat, Nat)
check4SweepSkipParity3D stA stB =
  let skA4 = ssSkipsUsed (freezeDynamics (spaceBasis {n = 3}) 100000 4 stA)
      skB4 = ssSkipsUsed (freezeDynamics (recBoxBasis 3)    100000 4 stB)
  in (skB4 == skA4, skA4, skB4)

export
runZ12ThrottledRace : (Bool, Nat, Nat, Nat, Nat)
runZ12ThrottledRace =
  let (gb12, _) = selfBoundOfRecBox (spreadZ 12)
      quota  = gb12.boundSteps * 40
      dp1    = seedBoundDipole (spaceBasis {n = 2}) [4, 5] [4, 6] 1
      dp8192 = seedBoundDipole (spaceBasis {n = 2}) [4, 5] [4, 6] 8192
      rFast  = freezeDynamics (spaceBasis {n = 2}) quota 25 dp1
      rBrake = freezeDynamics (spaceBasis {n = 2}) quota 25 dp8192
      ok = (rFast.freezeReason == StepHorizonReached) && (rBrake.freezeReason == YieldExhausted) &&
           (ssSkipsUsed rFast == 0) && (ssSkipsUsed rBrake > 800) && (ssStepsUsed rFast >= 3 * ssStepsUsed rBrake)
  in (ok, quota, ssStepsUsed rFast, ssStepsUsed rBrake, ssSkipsUsed rBrake)

export
auditCoupledSourceFlow : (Bool, BoxInt, BoxInt)
auditCoupledSourceFlow =
  let eSrc0 : Configuration
      eSrc0 = wrapRecBox (mkRecBoxCoord [0, 8]) + wrapRecBox (mkRecBoxCoord [0, -4]) + wrapRecBox (mkRecBoxCoord [0, 0])
      stepF = stepCoupledSourceFlow (spaceBasis {n = 2}) 50
      qBud  = MkGohBound 10000
      s1    = (freezeStateStreamWith qBud 1 stepF (neutral, eSrc0)).relicState
      s2    = (freezeStateStreamWith qBud 1 stepF s1).relicState
      s3    = (freezeStateStreamWith qBud 1 stepF s2).relicState
      s6    = (freezeStateStreamWith qBud 3 stepF s3).relicState
      qU1   = stateQuadrance (fst s1)
      qU2   = stateQuadrance (fst s2)
      qU3   = stateQuadrance (fst s3)
      qU6   = stateQuadrance (fst s6)
      ok    = (qU1 > 0) && (qU1 <= 2500) && (qU2 > qU1) && (qU2 <= 5000) &&
              (qU3 > qU2) && (qU3 <= 7500) && (snd s3 == emptyRecBox) &&
              (qU6 <= qU3) && (qU6 > 0) &&
              (stateNetSum (fst s6) == 0)
  in (ok, qU3, qU6)

||| One cosmological cycle where `eSrc : TopologicalRelic` (`RecBox MultisetBit`) serves as BOTH `GohBound` clock
||| AND boundary bond reservoir feeding an empty universe, quenching to the next `TopologicalRelic`.
export
runRelicCycle : (qAmp : BoxInt) -> TopologicalRelic -> (TopologicalRelic, Nat, Nat, BoxInt, Bool)
runRelicCycle qAmp eSrc =
  let (yBound, sBud) = selfBoundOfRecBox eSrc
      bnd    = yBound.boundSteps
      rCyc   = freezeStateStreamWith (MkGohBound (bnd * 25)) (max 4 sBud)
                                     (stepCoupledSourceFlow (recBoxBasis 2) qAmp)
                                     (neutral, the Configuration (castSupportRecBox eSrc))
      uOut   = fst rCyc.relicState
      remSrc = snd rCyc.relicState
      qOut   = stateQuadrance uOut
      nextR  = the TopologicalRelic (castSupportRecBox (packEvolutionStateToRoot emptyRecBox uOut))
      ok     = (bnd > 0) && (sBud > 0) && (ssStepsUsed rCyc > 0) &&
               (qOut > 0) && (fastPeelWorkRecBox remSrc < fastPeelWorkRecBox eSrc) &&
               (stateNetSum uOut == 0) &&
               (rCyc.freezeReason == YieldExhausted || rCyc.freezeReason == StepHorizonReached)
  in (nextR, bnd, ssStepsUsed rCyc, qOut, ok)

export
runRelicChain : Nat -> BoxInt -> TopologicalRelic -> (Bool, Bool, List (Nat, Nat, BoxInt), TopologicalRelic)
runRelicChain Z       _    eSrc = (True, False, [], eSrc)
runRelicChain (S Z)   qAmp eSrc =
  let (nextR, bnd, sw, qOut, ok) = runRelicCycle qAmp eSrc
  in (ok, nextR == eSrc, [(bnd, sw, qOut)], nextR)
runRelicChain (S rem) qAmp eSrc =
  let (nextR, bnd, sw, qOut, ok)           = runRelicCycle qAmp eSrc
      (restOk, fixedPt, restTrace, finalR) = runRelicChain rem qAmp nextR
  in (ok && restOk, fixedPt, (bnd, sw, qOut) :: restTrace, finalR)

export
seedToFirstRelic : EvolutionState (RecBox BoxInt) -> TopologicalRelic
seedToFirstRelic seedPure =
  let rCyc1 = freezeDynamics (recBoxBasis 2) 600 5 seedPure
  in castSupportRecBox (packEvolutionStateToRoot emptyRecBox rCyc1.relicState)

export
auditRelicBoundChain : (Bool, Bool, Bool, Bool, List (Nat, Nat, BoxInt), List (Nat, Nat, BoxInt))
auditRelicBoundChain =
  let suppA = seedToFirstRelic (seedBoundDipole (recBoxBasis 2) [4, 5] [4, 6] 8192)
      suppB = seedToFirstRelic (seedDirectedPulse (recBoxBasis 2) [0, -3] (FS FZ) 2048 <+>
                                seedDirectedPulse (recBoxBasis 2) [0, 3] (FS FZ) 2048)
      (okA, fixA, trA, lastA) = runRelicChain 4 50 suppA
      (okB, fixB, trB, lastB) = runRelicChain 4 50 suppB
  in (okA && okB && fixA, fixA, fixB, lastA == lastB, trA, trB)

export
auditActiveUniversePair : (Bool, BoxInt, BoxInt, BoxInt, BoxInt)
auditActiveUniversePair =
  let ax2        = spaceBasis {n = 2}
      seam       = polarityBox (seedEdgeFlux ax2 [0, 0] [1, 0] 1 <+> seedEdgeFlux ax2 [0, 1] [1, 1] 1)
      uA0        = seedEdgeFlux ax2 [0, 0] [1, 0] 200 <+> seedEdgeFlux ax2 [0, 1] [1, 1] 120
      qA0        = stateQuadrance uA0
      qBud       = MkGohBound 10000
      stepPair   = stepCoupledUniversePair ax2 seam 50
      (uA3, uB3) = (freezeStateStreamWith qBud 3 stepPair (uA0, neutral)).relicState
      (uA6, uB6) = (freezeStateStreamWith qBud 3 stepPair (uA3, uB3)).relicState
      qA3 = stateQuadrance uA3; qB3 = stateQuadrance uB3
      qA6 = stateQuadrance uA6; qB6 = stateQuadrance uB6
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
      (relicZ6,  yBound6,  yUsed6,  sUsed6,  fReason6)  = freezeGohSpreadStream 6
      (relicZ10, yBound10, yUsed10, sUsed10, fReason10) = freezeGohSpreadStream 10
      frzOk = all id
        [ relicZ6 == z6, yUsed6 == 4, sUsed6 == 6, yUsed6 <= yBound6, fReason6 == NaturalCompletion
        , relicZ10 == z10, yUsed10 == 4, sUsed10 == 10, yUsed10 <= yBound10, fReason10 == NaturalCompletion
        ]
      (selfTimeOk, _, cycDil, cycDen, sDen) = runZ12ThrottledRace
      (coupledOk, qU3, qU6)                 = auditCoupledSourceFlow
      (relicCycleOk, fixA, fixB, sameAttr, relicTrace, relicTraceB) = auditRelicBoundChain
      (activePairOk, pQA3, pQB3, pQA6, pQB6)                        = auditActiveUniversePair
      gohOk = all id [factOk, rootOk, fibOk, compOk, homogOk, frzOk, selfTimeOk, coupledOk, relicCycleOk, activePairOk]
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
        , "    - 5-Cycle TopologicalRelic Attractor & Basin Check (Dipole vs 2-Pulse): ok=" ++ show relicCycleOk ++
          " (fixA=" ++ show fixA ++ ", fixB=" ++ show fixB ++ ", sameAttractor=" ++ show sameAttr ++
          ", A=" ++ show relicTrace ++ ", B=" ++ show relicTraceB ++ ", net=0)"
        , "    - Local Nested-Seam Coupling (universal law across 2-bond wall, maskByBox): ok=" ++ show activePairOk ++
          " (t3: [" ++ show pQA3 ++ "," ++ show pQB3 ++ "] -> t6: [" ++ show pQA6 ++ "," ++ show pQB6 ++ "], netA=netB=0)"
        ]
  in (gohOk, lines)

export
buildAudit6Report : LoadCoreMetrics -> Emergent3DReport -> (Bool, List String)
buildAudit6Report pCan e3D =
  let (gohOk, gohLines) = auditGohSpreadPoly
      wDp               = collectPacedWork 18 (seedBoundDipole (spaceBasis {n = 2}) [4, 5] [4, 6] 8192)
      wQuant            = collectPacedWork 18 (seedBoundDipole (spaceBasis {n = 2}) [4, 5] [4, 6] 1)
      ok3D              = emergent3DCriteriaOk e3D
      quadMonoOk        = coreQuadranceMonoOk pCan
      quiescenceOk      =
        propGe (pacedSkipShare (pwYields wDp) (pwSkips wDp)) (MkProportion 3 10) &&
        propLt (pacedSkipShare (pwYields wQuant) (pwSkips wQuant)) (MkProportion 3 100)
      pass              = gohOk && ok3D && quadMonoOk && quiescenceOk
      lines             =
        [ "----------------------------------------------------------------"
        , "[Audit 6] Goh Spread Polynumbers, TopologicalRelic Attractor, Nested-Seam & 3D Parity"
        ] ++ gohLines ++
        [ "  * 6-B Universal-Law StreamSkip Quiescence (" ++ show quiescenceOk ++ "):"
        , "    - dense(8192): " ++ showPacedStats wDp ++ " | quantum(1): " ++ showPacedStats wQuant
        , "  * 6-3D Emergent 3D Causal Load & Model A (Space 3) == Model B (`Configuration`) Parity (" ++ show ok3D ++
          ", parity3D=" ++ show (e3Parity3D e3D) ++ ", axes=" ++ show (e3AxesCount e3D) ++ ", neighbors=" ++ show (e3UnitCount e3D) ++ "):"
        , "    - 3D Vacuum Z-Band(B)-> " ++ showExcitationReport (e3VacZ e3D)
        , "    - 3D +Z Dipole    (B)-> " ++ showExcitationReport (e3TopZ e3D)
        , "    - 3D -Z Dipole    (B)-> " ++ showExcitationReport (e3BotZ e3D)
        , "  * Gate Audit: gohSpreadOk=" ++ show gohOk ++ ", quadMono=" ++ show quadMonoOk ++
          ", quiescenceOk=" ++ show quiescenceOk ++ ", emergent3D=" ++ show ok3D
        , "  -> Audit 6 pass=" ++ show pass
        ]
  in (pass, lines)

export
runAudit6 : Has [Console] e => LoadCoreMetrics -> App e (Bool, List String)
runAudit6 pCan = do
  e3D <- app1 runEmergent3DLoad
  let res = buildAudit6Report pCan e3D
  traverse_ putStrLn (snd res)
  pure res

--------------------------------------------------------------------------------
-- AUDIT 7: DELAYED ANNIHILATION, STRING-BREAKING THRESHOLD & GOHBOUND LIFETIME
--------------------------------------------------------------------------------

export
countCoreResidenceSweeps : Nat -> EvolutionState (Space 2) -> (Nat, Proportion)
countCoreResidenceSweeps Z       st = (0, fieldCoreQuadranceShare (spaceBasis {n = 2}) [-1, -1] [1, 2] st)
countCoreResidenceSweeps (S rem) st =
  let (st1, _) = stepDynamics (spaceBasis {n = 2}) st
      cShare   = fieldCoreQuadranceShare (spaceBasis {n = 2}) [-1, -1] [1, 2] st1
      (k, fin) = countCoreResidenceSweeps rem st1
  in (if propGe cShare (MkProportion 3 4) then S k else k, fin)

export
audit7A : (Bool, String)
audit7A =
  let ax2 = spaceBasis {n = 2}
      r0  = freezeDynamics ax2 100000 12 (seedBoundDipole ax2 [0, 0] [0, 0] 1400)
      ok  = all id
              [ r0.freezeReason == NaturalCompletion, ssStepsUsed r0 == 0
              , ssYieldsUsed r0 == 0, ssSkipsUsed r0 == 0, stateQuadrance r0.relicState == 0
              ]
      ln  = "  * 7-A Coincident d=0 Vacuum Collapse: ok=" ++ show ok ++
            " (reason=" ++ show r0.freezeReason ++ ", steps=" ++ show (ssStepsUsed r0) ++
            ", yields=" ++ show (ssYieldsUsed r0) ++ ", Q=" ++ show (stateQuadrance r0.relicState) ++ ")"
  in (ok, ln)

export
audit7B : (Bool, List String)
audit7B =
  let ax2    = spaceBasis {n = 2}
      ax3    = spaceBasis {n = 3}
      seedD1 = seedBoundDipole ax2 [0, 0] [0, 1] 1400
      seedD6 = seedBoundDipole ax2 [0, -3] [0, 3] 1400
      r1     = freezeDynamics ax2 100000 12 seedD1
      r6     = freezeDynamics ax2 100000 12 seedD6
      sk1    = ssSkipsUsed r1
      sk6    = ssSkipsUsed r6
      thr1   = nestedNodeCount (throttleBox r1.relicState)
      thr6   = nestedNodeCount (throttleBox r6.relicState)
      sh1    = fieldCoreQuadranceShare ax2 [-1, -1] [1, 2] r1.relicState
      sh6    = fieldCoreQuadranceShare ax2 [-1, -1] [1, 2] r6.relicState
      (par1Ok, sk1A4, sk1B4) = check4SweepSkipParity3D (seedBoundDipole {n = 3} ax3 [0, 0, 0] [0, 1, 0] 1400) (seedBoundDipole {n = 3} (recBoxBasis 3) [0, 0, 0] [0, 1, 0] 1400)
      (par6Ok, _,     sk6B4) = check4SweepSkipParity3D (seedBoundDipole {n = 3} ax3 [0, -3, 0] [0, 3, 0] 1400) (seedBoundDipole {n = 3} (recBoxBasis 3) [0, -3, 0] [0, 3, 0] 1400)
      ok = all id
             [ stateQuadrance seedD1 == 7840000, stateQuadrance seedD6 == 7840000
             , ssStepsUsed r1 == 12, ssStepsUsed r6 == 12
             , sk1 > 0, thr1 > 0
             , ssYieldsUsed r6 >= 2 * ssYieldsUsed r1
             , propGe sh1 (MkProportion 85 100), propLt sh6 (MkProportion 1 5)
             , par1Ok, sk1B4 > 0, par6Ok
             , stateQuadrance r1.relicState <= stateQuadrance seedD1
             , stateQuadrance r6.relicState <= stateQuadrance seedD6
             , stateNetSum r1.relicState == 0, stateNetSum r6.relicState == 0
             ]
      lns = [ "  * 7-B Pair-Separation / String-Breaking Threshold (amp=1400, Q0=7840000, 12 sweeps): ok=" ++ show ok
            , "    - d=1 bound  ([0,0]/[0,1]) : yields=" ++ show (ssYieldsUsed r1) ++ ", skips=" ++ show sk1 ++ ", core=" ++ show sh1 ++ ", thrNodes=" ++ show thr1
            , "    - d=6 broken ([0,-3]/[0,3]): yields=" ++ show (ssYieldsUsed r6) ++ ", skips=" ++ show sk6 ++ ", core=" ++ show sh6 ++ ", thrNodes=" ++ show thr6
            , "    - Hereditary 3D 4-sweep parity: d=1 skips=" ++ show sk1B4 ++ " (flat=" ++ show sk1A4 ++ "), d=6 skips=" ++ show sk6B4
            ]
  in (ok, lns)

export
audit7C : (Bool, List String)
audit7C =
  let ax2    = spaceBasis {n = 2}
      dpSep  = seedBoundDipole ax2 [0, -1] [0, 2] 4096
      dp4096 = seedBoundDipole ax2 [0, 0]  [0, 1] 4096
      (tauSep, finSep)   = countCoreResidenceSweeps 20 dpSep
      (tauTrap, finTrap) = countCoreResidenceSweeps 20 dp4096
      (raceOk, quota, stepsFast, stepsBrake, skBrake) = runZ12ThrottledRace
      ok = all id
             [ tauTrap >= 18, tauTrap > tauSep
             , propGe finTrap (MkProportion 85 100), propLt finSep (MkProportion 66 100)
             , raceOk
             ]
      lns = [ "  * 7-C Bound vs Separated Core Residence & GohBound Lifetime: ok=" ++ show ok
            , "    - Core>=75% sweeps (amp=4096, 20 sweeps): separated=" ++ show tauSep ++ " (fin=" ++ show finSep ++ ") vs bound=" ++ show tauTrap ++ " (fin=" ++ show finTrap ++ ")"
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
-- AUDIT 8: DYNAMICAL PHYSICS BENCHMARKS & FALSIFICATION OF PASTED CHAT CLAIMS
--------------------------------------------------------------------------------

||| Zero-sum 2x2 antisymmetric edge-flux plaquette with quadrance `4 * amp^2` and net sum `0`.
export
seedFluxPlaquette : Ord k => AxisBasis k -> (x, y : SignedCoord) -> BoxInt -> EvolutionState k
seedFluxPlaquette ax x y amp =
  let c00 : Space 2; c00 = [x,     y]
      c10 : Space 2; c10 = [x + 1, y]
      c11 : Space 2; c11 = [x + 1, y + 1]
      c01 : Space 2; c01 = [x,     y + 1]
  in seedEdgeFlux ax c00 c10 amp <+>
     seedEdgeFlux ax c10 c11 amp <+>
     seedEdgeFlux ax c01 c11 (negate amp) <+>
     seedEdgeFlux ax c00 c01 (negate amp)

||| Zero-sum 2x2 antisymmetric edge-flux plaquette in 3D (`z = 0`) with quadrance `4 * amp^2`.
export
seedFluxPlaquette3D : Ord k => AxisBasis k -> (x, y : SignedCoord) -> BoxInt -> EvolutionState k
seedFluxPlaquette3D ax x y amp =
  let c00 : Space 3; c00 = [x,     y,     0]
      c10 : Space 3; c10 = [x + 1, y,     0]
      c11 : Space 3; c11 = [x + 1, y + 1, 0]
      c01 : Space 3; c01 = [x,     y + 1, 0]
  in seedEdgeFlux ax c00 c10 amp <+>
     seedEdgeFlux ax c10 c11 amp <+>
     seedEdgeFlux ax c01 c11 (negate amp) <+>
     seedEdgeFlux ax c00 c01 (negate amp)

export
audit8A1 : (Bool, String)
audit8A1 =
  let ax2      = spaceBasis {n = 2}
      ax3      = spaceBasis {n = 3}
      bathPair = the (SignedCoord -> EvolutionState (Space 2)) (\k => seedBoundDipole ax2 [k, 0] [k, 1] 2048)
      ks       = the (List SignedCoord) [0, 1, 2, 3, 4, 5, 6, 7]
      symBath  = foldl (<+>) (the (EvolutionState (Space 2)) neutral) (map (\k => bathPair k <+> negM (bathPair k)) ks)
      skewBath = symBath <+> bathPair 7
      rSymB    = freezeDynamics ax2 100000 12 symBath
      rSkB     = freezeDynamics ax2 100000 12 skewBath
      skSkB    = ssSkipsUsed rSkB
      (parSkOk, _, skSkB4) = check4SweepSkipParity3D (seedBoundDipole {n = 3} ax3 [7, 0, 0] [7, 1, 0] 2048) (seedBoundDipole {n = 3} (recBoxBasis 3) [7, 0, 0] [7, 1, 0] 2048)
      rSkB4                = freezeDynamics (recBoxBasis 3) 100000 4 (seedBoundDipole {n = 3} (recBoxBasis 3) [7, 0, 0] [7, 1, 0] 2048)
      relicSk              = the TopologicalRelic (castSupportRecBox (packEvolutionStateToRoot emptyRecBox rSkB4.relicState))
      ok = all id
             [ classifyFlatClose ax2 symBath == CleanVacuumCollapse
             , rSymB.freezeReason == NaturalCompletion, ssStepsUsed rSymB == 0
             , stateQuadrance symBath == 0
             , classifyFlatClose ax2 rSkB.relicState /= CleanVacuumCollapse
             , ssStepsUsed rSkB == 12, skSkB > 0, stateQuadrance rSkB.relicState > 0
             , stateNetSum rSkB.relicState == 0
             , parSkOk, skSkB4 > 0, relicSk /= emptyRecBox
             ]
      ln = "  * 8-A-1 1-in-8 CP-Like Skew Bath (amp=2048): ok=" ++ show ok ++
           " (symSteps=" ++ show (ssStepsUsed rSymB) ++ ", skewSkips=" ++ show skSkB ++
           ", skewQ=" ++ show (stateQuadrance rSkB.relicState) ++ ", paritySkips=" ++ show skSkB4 ++ ")"
  in (ok, ln)

export
audit8A2 : (Bool, String)
audit8A2 =
  let ax2      = spaceBasis {n = 2}
      edge2000 = seedEdgeFlux ax2 [0, 0] [1, 0] 2000
      loop1000 = seedFluxPlaquette ax2 0 0 1000
      rEdge    = freezeDynamics ax2 100000 12 edge2000
      rLoop    = freezeDynamics ax2 100000 12 loop1000
      skEdge   = ssSkipsUsed rEdge
      skLoop   = ssSkipsUsed rLoop
      ok = all id
             [ stateQuadrance edge2000 == 4000000, stateQuadrance loop1000 == 4000000
             , skEdge > 0, skLoop < skEdge
             , ssYieldsUsed rLoop < ssYieldsUsed rEdge
             , stateNetSum rEdge.relicState == 0, stateNetSum rLoop.relicState == 0
             ]
      ln = "  * 8-A-2 Equal-Q0 Topology Comparison (Q0=4000000, 12 sweeps): ok=" ++ show ok ++
           " (edgeSkips=" ++ show skEdge ++ ", edgeYields=" ++ show (ssYieldsUsed rEdge) ++
           " vs loopSkips=" ++ show skLoop ++ ", loopYields=" ++ show (ssYieldsUsed rLoop) ++ ")"
  in (ok, ln)

export
audit8A3 : (Bool, String)
audit8A3 =
  let ax2     = spaceBasis {n = 2}
      ax3     = spaceBasis {n = 3}
      vL      = seedFluxPlaquette ax2 0 0 1050
      vR      = seedFluxPlaquette ax2 1 0 1050
      vAnn    = vL <+> negM vL
      vSame   = vL <+> vR
      vOpp    = vL <+> negM vR
      rAnn    = freezeDynamics ax2 100000 12 vAnn
      rSame   = freezeDynamics ax2 100000 12 vSame
      rOpp    = freezeDynamics ax2 100000 12 vOpp
      skAnn   = ssSkipsUsed rAnn
      skSame  = ssSkipsUsed rSame
      skOpp   = ssSkipsUsed rOpp
      thrOpp  = nestedNodeCount (throttleBox rOpp.relicState)
      vLA     = seedFluxPlaquette3D ax3 0 0 1050
      vRA     = seedFluxPlaquette3D ax3 1 0 1050
      vLB     = seedFluxPlaquette3D (recBoxBasis 3) 0 0 1050
      vRB     = seedFluxPlaquette3D (recBoxBasis 3) 1 0 1050
      (parSameOk, _, skSameB4) = check4SweepSkipParity3D (vLA <+> vRA)      (vLB <+> vRB)
      (parOppOk,  _, skOppB4)  = check4SweepSkipParity3D (vLA <+> negM vRA) (vLB <+> negM vRB)
      ok = all id
             [ rAnn.freezeReason == NaturalCompletion, ssStepsUsed rAnn == 0, skAnn == 0, stateQuadrance rAnn.relicState == 0
             , nestedNodeCount (polarityBox vSame) == 12, stateQuadrance vSame == 6615000
             , nestedNodeCount (polarityBox vOpp) == 14, stateQuadrance vOpp == 11025000
             , skOpp > skSame, thrOpp > 0
             , parSameOk, parOppOk, skOppB4 > skSameB4
             ]
      ln = "  * 8-A-3 Vortex Plaquette Collisions (amp=1050): ok=" ++ show ok ++
           " (d0Q=" ++ show (stateQuadrance rAnn.relicState) ++
           ", same[edges=" ++ show (nestedNodeCount (polarityBox vSame)) ++ ",skips=" ++ show skSame ++ ",pB4=" ++ show skSameB4 ++ "]" ++
           ", opp[edges=" ++ show (nestedNodeCount (polarityBox vOpp)) ++ ",skips=" ++ show skOpp ++ ",thr=" ++ show thrOpp ++ ",pB4=" ++ show skOppB4 ++ "])"
  in (ok, ln)

export
audit8B : (Bool, List String)
audit8B =
  let ax2    = spaceBasis {n = 2}
      dp1400 = seedBoundDipole ax2 [0, 0] [0, 1] 1400
      rZero  = freezeDynamics ax2 0   12 dp1400
      rExh   = freezeDynamics ax2 600 20 dp1400
      chatClaimZeroBoundVanishesSpace =
        classifyFlatClose ax2 rZero.relicState == CleanVacuumCollapse ||
        classifyFlatClose ax2 rExh.relicState == CleanVacuumCollapse
      rootDp            = packEvolutionStateToRoot emptyRecBox (seedBoundDipole (recBoxBasis 2) [0, 0] [0, 1] 1400)
      rawMinusNormalGap = minus (recBoxNodeCount rootDp) (recBoxNonZeroCount rootDp)
      (unsplitBound, _) = selfBoundOfRecBox (scalarKeyRecBox 1)
      chatClaimRawNormalGapNonZero =
        rawMinusNormalGap > 0 ||
        ((rawMinusNormalGap == 0) == (rootDp == emptyRecBox)) ||
        unsplitBound.boundSteps == 0
      r20 = freezeDynamics ax2 100000 20 dp1400
      chatClaimDipoleSettlesToVacuum =
        r20.freezeReason == NaturalCompletion ||
        stateQuadrance r20.relicState * 2 < stateQuadrance dp1400
      ok = all id
             [ not chatClaimZeroBoundVanishesSpace
             , not chatClaimRawNormalGapNonZero
             , not chatClaimDipoleSettlesToVacuum
             , rZero.freezeReason == YieldExhausted, (ssRemYield rZero).boundSteps == 0, stateQuadrance rZero.relicState == 7840000
             , rExh.freezeReason == YieldExhausted, ssStepsUsed rExh > 0, stateQuadrance rExh.relicState > 0
             , r20.freezeReason == StepHorizonReached, stateQuadrance r20.relicState * 100 >= stateQuadrance dp1400 * 90
             ]
      lns = [ "  * 8-B Falsification of Pasted Chat Claims (each claim MUST evaluate False): ok=" ++ show ok
            , "    - Claim \"GohBound=0 vanishes space to []\" -> " ++ show chatClaimZeroBoundVanishesSpace ++
              " (counterexample: YieldExhausted Q_0=" ++ show (stateQuadrance rZero.relicState) ++
              ", Q_exh=" ++ show (stateQuadrance rExh.relicState) ++ ", close=" ++ show (classifyFlatClose ax2 rExh.relicState) ++ ")"
            , "    - Claim \"GohBound is raw-vs-normal gap; gap=0 => []\" -> " ++ show chatClaimRawNormalGapNonZero ++
              " (counterexample: separated gap=" ++ show rawMinusNormalGap ++ " on " ++ show (recBoxNodeCount rootDp) ++
              " nodes /= [], unsplit scalarKey(1) boundSteps=" ++ show unsplitBound.boundSteps ++ ")"
            , "    - Claim \"FinSc-Space dynamics reconciles separated pairs to []\" -> " ++ show chatClaimDipoleSettlesToVacuum ++
              " (counterexample: 20-sweep reason=" ++ show r20.freezeReason ++ ", Q20=" ++ show (stateQuadrance r20.relicState) ++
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
              , "[Audit 8] Dynamical Physics Benchmarks & Falsification of Chat Claims"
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