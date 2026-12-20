```idris
module Wiki.LensLoadAudits

import Control.App
import Control.App.Console
import FinScBox
import FinScSpaceTime
import FinScLens

%default total

--------------------------------------------------------------------------------
-- AUDITS 4 & 5: INTERACTION LOAD, 2-BODY, LIGHT-CONE, QUADRUPOLE & A==B PARITY
--------------------------------------------------------------------------------

public export
staticQuad : Ord k => EndAudit k -> QuadSummary
staticQuad ea = mkQuadSummary (eaQuad ea) (eaQuad ea) (eaQuad ea) (eaNetSum ea)

export
runLabSelfTrap :
  GroupCoord k =>
  BlackBoxLab e box k ->
  (posA, posB : Space 2) ->
  App1 {u = Any} e (SelfTrapReport, (Bool, Bool, Bool))
runLabSelfTrap lab posA posB = App1.do
  (ea, quad, work, balOk) <- bootInjectAndRunTel lab 20 (seedBoundDipole lab.labBasis posA posB 4096)
  let coreShare = fieldCoreQuadranceShare lab.labBasis [-1, -1] [1, 2] (eaState ea)
  App1.pure ((quad, coreShare, work), (eaAntiOk ea, eaSymOk ea, balOk))

export
runLabExcitationAxis :
  GroupCoord k =>
  BlackBoxLab e box k ->
  (axisT : (RecBox BoxInt)) ->
  Nat ->
  EvolutionState k ->
  EvolutionState k ->
  EvolutionState k ->
  App1 {u = Any} e (ExcitationReport, Bool, Bool, Bool)
runLabExcitationAxis lab axisT steps excSeed extraBg bgState = App1.do
  (ea, quad, work, balOk) <- bootInjectAndRunTel lab steps (extraBg <+> excSeed)
  let eRep = measureBandAxis lab.labBasis axisT (-3) 4 (eaState ea) bgState quad work
  App1.pure (eRep, balOk, eaAntiOk ea, eaSymOk ea)

export
runBgExcitationAxis :
  GroupCoord k =>
  BlackBoxLab e box k ->
  (axisT : (RecBox BoxInt)) ->
  Nat ->
  EvolutionState k ->
  EvolutionState k ->
  App1 {u = Any} e (ExcitationReport, Bool)
runBgExcitationAxis lab axisT steps excSeed bgSeed = App1.do
  eaBg <- bootInjectAndRun lab steps bgSeed
  (rep, bal, anti, sym) <- runLabExcitationAxis lab axisT steps excSeed bgSeed (eaState eaBg)
  App1.pure (rep, endAuditFlagsOk eaBg && bal && anti && sym)

export
runLabExcitation :
  GroupCoord k =>
  BlackBoxLab e box k ->
  Nat ->
  EvolutionState k ->
  EvolutionState k ->
  App1 {u = Any} e (ExcitationReport, Bool, Bool, Bool)
runLabExcitation lab steps =
  runLabExcitationAxis lab (axisAtom 1) steps (seedDirectedPulse lab.labBasis [0, 0] (FS FZ) 512)

export
runLabTwoBody :
  GroupCoord k =>
  BlackBoxLab e box k ->
  Bool ->
  App1 {u = Any} e (ExcitationReport, ExcitationReport, BoxInt, (Bool, Bool, Bool))
runLabTwoBody lab bothPulses = App1.do
  let seed = seedDirectedPulse lab.labBasis [0, -3] (FS FZ) 2048 <+>
             (if bothPulses then seedDirectedPulse lab.labBasis [0, 3] (FS FZ) 2048 else neutral)
  (ea, quad, _, balOk) <- bootInjectAndRunTel lab 16 seed
  let botRep = measureBandAxis lab.labBasis (axisAtom 1) (-100) 0 (eaState ea) neutral quad 0
      topRep = measureBandAxis lab.labBasis (axisAtom 1) 1 100 (eaState ea) neutral quad 0
  App1.pure (botRep, topRep, eaNetSum ea, (eaAntiOk ea, eaSymOk ea, balOk))

export
runLabLightCone :
  GroupCoord k =>
  BlackBoxLab e box k ->
  (vRep18, tRep18 : ExcitationReport) ->
  App1 {u = Any} e (CausalLightConeReport, Bool, Bool)
runLabLightCone lab vRep18 tRep18 = App1.do
  let dpSeed  = seedBoundDipole lab.labBasis [4, 5] [4, 6] 8192
      excSeed = seedDirectedPulse lab.labBasis [0, 0] (FS FZ) 512
  eaVac1 <- bootInjectAndRun lab 1 excSeed
  eaBg1  <- bootInjectAndRun lab 1 dpSeed
  eaDp1  <- bootInjectAndRun lab 1 (dpSeed <+> excSeed)
  let exactSl = bandsEqualInBox lab.labBasis [-4, -3] [4, 3] (eaState eaDp1) (eaState eaBg1) (eaState eaVac1)
      balOk   = eaBalOk eaVac1 && eaBalOk eaBg1 && eaBalOk eaDp1
      symOk   = eaSymOk eaVac1 && eaSymOk eaBg1 && eaSymOk eaDp1
      wVac1   = measureBandAxis lab.labBasis (axisAtom 1) (-3) 4 (eaState eaVac1) neutral (staticQuad eaVac1) 0
      wDp1    = measureBandAxis lab.labBasis (axisAtom 1) (-3) 4 (eaState eaDp1)  (eaState eaBg1) (staticQuad eaDp1) 0
  App1.pure (( exactSl
             , bpX (erProbe wVac1), erProbe wDp1
             , bpX (erProbe vRep18), erProbe tRep18 ),
             balOk, symOk)

public export
stressSourceState : Ord k => AxisBasis k -> Bool -> EvolutionState k
stressSourceState ax True =
  seedEdgeFlux ax [3, 5] [4, 5] 8192 <+> seedEdgeFlux ax [4, 5] [5, 5] 8192
stressSourceState ax False =
  seedEdgeFlux ax [4, 4] [4, 5] 8192 <+> seedEdgeFlux ax [4, 5] [4, 6] 8192

export
runLabAnisotropicStress :
  GroupCoord k =>
  BlackBoxLab e box k ->
  App1 {u = Any} e (AnisotropicStressReport, Bool)
runLabAnisotropicStress lab = App1.do
  let ax = lab.labBasis
  eaQH  <- bootInjectAndRun lab 12 (seedEdgeFlux ax [0, 0] [1, 0] 8192)
  eaQV  <- bootInjectAndRun lab 12 (seedEdgeFlux ax [0, 0] [0, 1] 8192)
  eaBgH <- bootInjectAndRun lab 18 (stressSourceState ax True)
  eaBgV <- bootInjectAndRun lab 18 (stressSourceState ax False)
  (mH, balPH, antiPH, symPH) <- runLabExcitation lab 18 (stressSourceState ax True)  (eaState eaBgH)
  (mV, balPV, antiPV, symPV) <- runLabExcitation lab 18 (stressSourceState ax False) (eaState eaBgV)
  let qH     = loadQuadrupoleAxes ax (axisAtom 0) (axisAtom 1) (loadBox (eaState eaQH))
      qV     = loadQuadrupoleAxes ax (axisAtom 0) (axisAtom 1) (loadBox (eaState eaQV))
      symOk  = eaSymOk eaQH && eaSymOk eaQV && eaSymOk eaBgH && eaSymOk eaBgV &&
               antiPH && symPH && antiPV && symPV
      balOk  = eaBalOk eaQH && eaBalOk eaQV && eaBalOk eaBgH && eaBalOk eaBgV && balPH && balPV
      netTot = eaNetSum eaQH + eaNetSum eaQV + eaNetSum eaBgH + eaNetSum eaBgV + qsNetSum (erQuad mH) + qsNetSum (erQuad mV)
  App1.pure (( qH, qV
             , erProbe mH
             , erProbe mV
             , symOk, netTot ),
             balOk)

public export
LoadCoreMetrics : Type
LoadCoreMetrics =
  ( (Nat, BoxInt, Bool, Bool, Bool)
  , (SelfTrapReport, SelfTrapReport)
  , (ExcitationReport, ExcitationReport, ExcitationReport)
  , (TwoBodyReport, CausalLightConeReport, AnisotropicStressReport) )

public export
lcWork : LoadCoreMetrics -> Nat
lcWork ((w, _, _, _, _), _, _, _) = w

public export
lcNetSum : LoadCoreMetrics -> BoxInt
lcNetSum ((_, n, _, _, _), _, _, _) = n

public export
lcAntiOk, lcSymOk, lcBalOk : LoadCoreMetrics -> Bool
lcAntiOk ((_, _, a, _, _), _, _, _) = a
lcSymOk  ((_, _, _, s, _), _, _, _) = s
lcBalOk  ((_, _, _, _, b), _, _, _) = b

public export
lcSep, lcTrap : LoadCoreMetrics -> SelfTrapReport
lcSep  (_, (s, _), _, _) = s
lcTrap (_, (_, t), _, _) = t

public export
lcVac, lcTop, lcBot : LoadCoreMetrics -> ExcitationReport
lcVac (_, _, (v, _, _), _) = v
lcTop (_, _, (_, t, _), _) = t
lcBot (_, _, (_, _, b), _) = b

public export
lcTwoBody : LoadCoreMetrics -> TwoBodyReport
lcTwoBody (_, _, _, (tb, _, _)) = tb

public export
lcLightCone : LoadCoreMetrics -> CausalLightConeReport
lcLightCone (_, _, _, (_, lc, _)) = lc

public export
lcAniso : LoadCoreMetrics -> AnisotropicStressReport
lcAniso (_, _, _, (_, _, as)) = as

export
runLabCoreSuite :
  GroupCoord k =>
  BlackBoxLab e box k ->
  App1 {u = Any} e LoadCoreMetrics
runLabCoreSuite lab = App1.do
  let ax        = lab.labBasis
      dpTopSeed = seedBoundDipole ax [4, 5] [4, 6] 8192
      dpBotSeed = seedBoundDipole ax [4, -4] [4, -5] 8192
  (sepRep,  (antiSep,  symSep,  balSep))  <- runLabSelfTrap lab [0, -1] [0, 2]
  (trapRep, (antiTrap, symTrap, balTrap)) <- runLabSelfTrap lab [0, 0]  [0, 1]
  eaBgTop <- bootInjectAndRun lab 18 dpTopSeed
  eaBgBot <- bootInjectAndRun lab 18 dpBotSeed
  (vRep, balV, antiV, symV) <- runLabExcitation lab 18 neutral   neutral
  (tRep, balT, antiT, symT) <- runLabExcitation lab 18 dpTopSeed (eaState eaBgTop)
  (bRep, balB, antiB, symB) <- runLabExcitation lab 18 dpBotSeed (eaState eaBgBot)
  (b2Bot, b2Top, net2B, (anti2B, sym2B, bal2B)) <- runLabTwoBody lab True
  (b1Bot, _,     net1B, (anti1B, sym1B, bal1B)) <- runLabTwoBody lab False
  (coneRep, balLC, symLC) <- runLabLightCone lab vRep tRep
  (asRep, balAS)          <- runLabAnisotropicStress lab
  let tbRep = ( erProbe b2Bot, erProbe b2Top, erProbe b1Bot, bpSy (erProbe b1Bot)
              , mkQuadSummary (qsInitQ (erQuad b2Bot)) (qsFinalQ (erQuad b2Bot)) (qsMaxQ (erQuad b2Bot)) net2B )
  let (_, _, _, _, asSymLoadOk, asNetSum) = asRep
  let totalAbsNet = sum $ map abs [ qsNetSum (erQuad vRep), qsNetSum (erQuad tRep), qsNetSum (erQuad bRep)
                                  , net2B, net1B
                                  , qsNetSum (fst sepRep), qsNetSum (fst trapRep), asNetSum ]
  let antiAll     = all id [antiSep, antiTrap, antiV, antiT, antiB, anti2B, anti1B]
  let symAll      = all id [symSep, symTrap, symV, symT, symB, sym2B, sym1B, symLC, asSymLoadOk]
  let balAll      = all id [balSep, balTrap, balV, balT, balB, bal2B, bal1B, balLC, balAS, eaBalOk eaBgTop, eaBalOk eaBgBot]
  App1.pure ((erWork tRep + snd (snd trapRep), totalAbsNet, antiAll, symAll, balAll), (sepRep, trapRep), (vRep, tRep, bRep), (tbRep, coneRep, asRep))

public export
selfTrapCriteriaOk : SelfTrapReport -> SelfTrapReport -> Bool
selfTrapCriteriaOk (sepQ, sepShare, _) (trapQ, trapShare, _) =
  isConservedMonoQuad sepQ &&
  isConservedMonoQuad trapQ &&
  (qsFinalQ sepQ * 100 >= qsInitQ sepQ * 95) &&
  (qsFinalQ trapQ * 100 >= qsInitQ trapQ * 95) &&
  propGe trapShare (MkProportion 85 100) &&
  propGt trapShare (addProportion sepShare (MkProportion 1 4))

public export
twoBodyCriteriaOk : TwoBodyReport -> Bool
twoBodyCriteriaOk (bot, top, sng, sngSy, q) =
  isConservedMonoQuad q &&
  propGt (bpY bot) (addProportion (bpY sng) (MkProportion 1 25)) &&
  (addProportion (bpY bot) (bpY top) == MkProportion 1 1) &&
  (abs (bpSy bot) > abs sngSy + 1000000) &&
  (bpSy top == negate (bpSy bot)) &&
  (sngSy < 0) &&
  (qsFinalQ q * 100 >= qsInitQ q * 95)

public export
lightConeCriteriaOk : CausalLightConeReport -> Bool
lightConeCriteriaOk (slExact, eVacX, eDp, lVacX, lDp) =
  slExact &&
  (bpX eDp == eVacX) &&
  (bpSy eDp == 0) &&
  propLt (bpX lDp) lVacX &&
  propGt (bpY lDp) (MkProportion 53 100) &&
  (bpSy lDp > 200000)

public export
anisotropicStressCriteriaOk : AnisotropicStressReport -> Bool
anisotropicStressCriteriaOk (qH, qV, pH, pV, symOk, net) =
  symOk &&
  (net == 0) &&
  (qH > 50000000) &&
  (qV < -50000000) &&
  propLt (bpX pH) (bpX pV) &&
  propGt (bpY pH) (addProportion (bpY pV) (MkProportion 1 4)) &&
  (abs (bpSy pH - bpSy pV) > 1000000)

public export
deflection4BCriteriaOk : LoadCoreMetrics -> Bool
deflection4BCriteriaOk m =
  let symSum = addProportion (bpY (erProbe (lcTop m))) (bpY (erProbe (lcBot m)))
  in isConservedMonoQuad (erQuad (lcVac m)) &&
     isConservedMonoQuad (erQuad (lcTop m)) &&
     isConservedMonoQuad (erQuad (lcBot m)) &&
     (qsFinalQ (erQuad (lcVac m)) * 100 >= qsInitQ (erQuad (lcVac m)) * 92) &&
     (qsFinalQ (erQuad (lcTop m)) * 100 >= qsInitQ (erQuad (lcTop m)) * 97) &&
     (bpY (erProbe (lcVac m)) == MkProportion 1 2) &&
     (bpSy (erProbe (lcVac m)) == 0) &&
     propLt (addProportion (bpX (erProbe (lcTop m))) (MkProportion 1 20)) (bpX (erProbe (lcVac m))) &&
     propGt (bpY (erProbe (lcTop m))) (MkProportion 53 100) &&
     (bpSy (erProbe (lcTop m)) > 200000) &&
     (bpX (erProbe (lcBot m)) == bpX (erProbe (lcTop m))) &&
     propLt (bpY (erProbe (lcBot m))) (MkProportion 1 2) &&
     (bpSy (erProbe (lcBot m)) == negate (bpSy (erProbe (lcTop m)))) &&
     (symSum == MkProportion 1 1) &&
     (qsFinalQ (erQuad (lcBot m)) == qsFinalQ (erQuad (lcTop m)))

public export
loadCoreCriteriaOk : LoadCoreMetrics -> Bool
loadCoreCriteriaOk c =
  lcAntiOk c &&
  lcSymOk c &&
  lcBalOk c &&
  (lcNetSum c == 0) &&
  selfTrapCriteriaOk (lcSep c) (lcTrap c) &&
  deflection4BCriteriaOk c &&
  twoBodyCriteriaOk (lcTwoBody c) &&
  lightConeCriteriaOk (lcLightCone c) &&
  anisotropicStressCriteriaOk (lcAniso c) &&
  (lcWork c > 0)

public export
sameExcitationTrajectory : ExcitationReport -> ExcitationReport -> Bool
sameExcitationTrajectory a b = erProbe a == erProbe b && erQuad a == erQuad b

public export
coreQuadranceMonoOk : LoadCoreMetrics -> Bool
coreQuadranceMonoOk c =
  let (_, _, _, _, tbQ) = lcTwoBody c
  in all isConservedMonoQuad
       [ fst (lcSep c), fst (lcTrap c), erQuad (lcVac c), erQuad (lcTop c), erQuad (lcBot c), tbQ ]

public export
ParityCheck : Type
ParityCheck = (Bool, Bool, Nat, Nat)

export
runUniversalParityCheck :
  (amp : BoxInt) ->
  (steps : Nat) ->
  App1 {u = Any} e ParityCheck
runUniversalParityCheck amp steps = App1.do
  let dpA = seedBoundDipole (spaceBasis {n = 3}) [4, 5, 0] [4, 6, 0] amp
      dpB = seedBoundDipole (recBoxBasis 3)     [4, 5, 0] [4, 6, 0] amp
      exA = if amp <= 1
              then seedBoundDipole {n = 3} (spaceBasis {n = 3}) [0, 0, 0] [1, 0, 0] 1
              else seedDirectedPulse (spaceBasis {n = 3}) [0, 0, 0] (FS FZ) 512
      exB = if amp <= 1
              then seedBoundDipole {n = 3} (recBoxBasis 3) [0, 0, 0] [1, 0, 0] 1
              else seedDirectedPulse (recBoxBasis 3) [0, 0, 0] (FS FZ) 512
  eaBgA <- bootInjectAndRun (flatLab {n = 3}) steps dpA
  eaBgB <- bootInjectAndRun (hereditaryLab 3) steps dpB
  (wA, balA, antiA, symA) <- runLabExcitationAxis (flatLab {n = 3}) (axisAtom 1) steps exA dpA (eaState eaBgA)
  (wB, balB, antiB, symB) <- runLabExcitationAxis (hereditaryLab 3) (axisAtom 1) steps exB dpB (eaState eaBgB)
  let parOk = sameExcitationTrajectory wA wB && (qsNetSum (erQuad wA) == 0) && (qsNetSum (erQuad wB) == 0)
      flgOk = antiA && symA && balA && endAuditFlagsOk eaBgA &&
              antiB && symB && balB && endAuditFlagsOk eaBgB
  App1.pure (parOk, flgOk, erWork wA, erWork wB)

export
runParitySuite : App1 {u = Any} e (List (String, ParityCheck))
runParitySuite = App1.do
  q <- runUniversalParityCheck 1   4
  s <- runUniversalParityCheck 512 1
  App1.pure [("QuantumFlat3D (amp=1, 4 sweeps)", q), ("Unthrottled3D (amp=512, 1 sweep)", s)]

public export
parityLine : String -> ParityCheck -> String
parityLine lbl (parOk, flgOk, workA, workB) =
  "    - " ++ lbl ++ " -> parity=" ++ show parOk ++ ", flags=" ++ show flgOk ++
  ", workA=" ++ show workA ++ ", workB=" ++ show workB

public export
mkAudit4and5Lines : LoadCoreMetrics -> List (String, ParityCheck) -> Bool -> Bool -> List String
mkAudit4and5Lines cA par okA pass =
  [ "----------------------------------------------------------------"
  , "[Audit 4] Universal Parameter-Free Retarded Load, 2-Body, Light-Cone & Anisotropic Quadrupole"
  , "  * 4A Self-Trapping (amp=4096, 20 sweeps):"
  , "    - Separated Dipole (d=3) -> " ++ showSelfTrapReport (lcSep cA)
  , "    - Self-Trapped Core (d=1) -> " ++ showSelfTrapReport (lcTrap cA)
  , "  * 4B Zero-Warmup Simplex Retarded Load Deflection (18 sweeps, c=1):"
  , "    - Vacuum Control     (A) -> " ++ showExcitationReport (lcVac cA)
  , "    - Top Dipole(4,5)    (A) -> " ++ showExcitationReport (lcTop cA)
  , "    - Bot Dipole(4,-4)   (A) -> " ++ showExcitationReport (lcBot cA)
  , "  * 4D Equal-Quadrance 2-Body Mutual Deflection (Two amp=2048 pulses, 16 sweeps):"
  , "    - Equal-Pulse Pair   (A) -> " ++ showTwoBodyReport (lcTwoBody cA)
  , "  * 4E Causal Light-Cone Proof (Spacelike Exact t=2 -> Deflection t=18):"
  , "    - Light Cone Check   (A) -> " ++ showCausalLightConeReport (lcLightCone cA)
  , "  * 4F Symmetric LoadBox Anisotropic Stress & Quadrupole Polarization:"
  , "    - Anisotropic Stress (A) -> " ++ showAnisotropicStressReport (lcAniso cA)
  , "  * Criteria Check (Universal Law 4A/4B/4D/4E/4F): okA=" ++ show okA
  , "----------------------------------------------------------------"
  , "[Audit 5] Model A (`ClosedBox (Space 3)`) == Model B (`ClosedBox Configuration`) Parity Matrix"
  , "  * Universal-Law Model A == Model B Parity (anti/sym/zero-sum):"
  ] ++ map (uncurry parityLine) par ++
  let (tbBot, _, tbSingleBot, _, _) = lcTwoBody cA
      (_, _, asProbeHoriz, asProbeVert, _, _) = lcAniso cA
  in [ "  * Canonical Model A Summary: net=" ++ show (lcNetSum cA) ++
       ", dy=" ++ show (subProportion (bpY tbBot) (bpY tbSingleBot)) ++
       ", dX_4F=" ++ show (subProportion (bpX asProbeHoriz) (bpX asProbeVert)) ++
       ", workA=" ++ show (lcWork cA) ++ ", tagFreeRoundTrip=" ++ show checkTagFreePackUnpackRoundTrip
     , "  -> Audit 4 & 5 pass=" ++ show pass
     ]

public export
parityAndWorkOk : ParityCheck -> Bool
parityAndWorkOk (parOk, flgOk, workA, workB) = parOk && flgOk && (workB > workA)

public export
buildAudit4and5Report : LoadCoreMetrics -> List (String, ParityCheck) -> (Bool, List String)
buildAudit4and5Report cA par =
  let okA      = loadCoreCriteriaOk cA
      seedRoot = packEvolutionStateToRoot emptyRecBox (seedDirectedPulse (recBoxBasis 2) [0, 0] (FS FZ) 512)
      parityOk =
        all (parityAndWorkOk . snd) par &&
        checkTagFreePackUnpackRoundTrip &&
        (totalMassRecBox seedRoot == 0) &&
        (lcNetSum cA == 0) && lcAntiOk cA && lcSymOk cA && lcBalOk cA
      pass     = okA && parityOk
  in (pass, mkAudit4and5Lines cA par okA pass)

export
runAudit4and5 : Has [Console] e => App e (Bool, List String, LoadCoreMetrics)
runAudit4and5 = do
  cA  <- app1 (runLabCoreSuite (flatLab {n = 2}))
  par <- app1 runParitySuite
  let res = buildAudit4and5Report cA par
  traverse_ putStrLn (snd res)
  pure (fst res, snd res, cA)
```
