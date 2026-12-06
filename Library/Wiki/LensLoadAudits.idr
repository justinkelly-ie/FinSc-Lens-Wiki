module Wiki.LensLoadAudits

import Control.App
import Control.App.Console
import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Box
import FinScBox.RecBox
import FinScBox.TimeStream
import FinScBox.SpreadPoly
import FinScBox.Lenses
import FinScSpace
import FinScLens

%default total

--------------------------------------------------------------------------------
-- AUDITS 4 & 5: INTERACTION LOAD, 2-BODY, LIGHT-CONE, QUADRUPOLE & A==B PARITY
--------------------------------------------------------------------------------

public export
staticQuad : EndAudit k -> QuadSummary
staticQuad ea = mkQuadSummary ea.eaQuad ea.eaQuad ea.eaQuad ea.eaNetSum

export
runLabSelfTrap :
  GroupCoord k =>
  BlackBoxLab e box k ->
  StepMode ->
  App1 {u = Any} e (SelfTrapReport, (Bool, Bool, Bool))
runLabSelfTrap lab mode = App1.do
  (ea, quad, work, balOk) <- bootInjectAndRunTel lab mode 20 (seedBoundDipole lab.labBasis [0, 0] [0, 1] 4096)
  let coreShare = fieldCoreQuadranceShare lab.labBasis [-1, -1] [1, 2] ea.eaState
  App1.pure (MkSelfTrapReport quad coreShare work, (ea.eaAntiOk, ea.eaSymOk, balOk))

export
runLabExcitationAxis :
  GroupCoord k =>
  BlackBoxLab e box k ->
  (axisT : (RecBox BoxInt)) ->
  StepMode ->
  Nat ->
  EvolutionState k ->
  EvolutionState k ->
  EvolutionState k ->
  App1 {u = Any} e (ExcitationReport, Bool, Bool, Bool)
runLabExcitationAxis lab axisT mode steps excSeed extraBg bgState = App1.do
  (ea, quad, work, balOk) <- bootInjectAndRunTel lab mode steps (extraBg <+> excSeed)
  let eRep = measureBandAxis lab.labBasis axisT (-3) 4 ea.eaState bgState quad work
  App1.pure (eRep, balOk, ea.eaAntiOk, ea.eaSymOk)

export
runBgExcitationAxis :
  GroupCoord k =>
  BlackBoxLab e box k ->
  (axisT : (RecBox BoxInt)) ->
  StepMode ->
  Nat ->
  EvolutionState k ->
  EvolutionState k ->
  App1 {u = Any} e (ExcitationReport, Bool)
runBgExcitationAxis lab axisT mode steps excSeed bgSeed = App1.do
  eaBg <- bootInjectAndRun lab mode steps bgSeed
  (rep, bal, anti, sym) <- runLabExcitationAxis lab axisT mode steps excSeed bgSeed eaBg.eaState
  App1.pure (rep, endAuditFlagsOk eaBg && bal && anti && sym)

export
runLabExcitation :
  GroupCoord k =>
  BlackBoxLab e box k ->
  StepMode ->
  Nat ->
  EvolutionState k ->
  EvolutionState k ->
  App1 {u = Any} e (ExcitationReport, Bool, Bool, Bool)
runLabExcitation lab mode steps =
  runLabExcitationAxis lab (axisAtom 1) mode steps (seedDirectedPulse lab.labBasis [0, 0] (FS FZ) 512)

export
runLabTwoBody :
  GroupCoord k =>
  BlackBoxLab e box k ->
  StepMode ->
  Bool ->
  App1 {u = Any} e (ExcitationReport, ExcitationReport, BoxInt, (Bool, Bool, Bool))
runLabTwoBody lab mode bothPulses = App1.do
  let seed = seedDirectedPulse lab.labBasis [0, -3] (FS FZ) 2048 <+>
             (if bothPulses then seedDirectedPulse lab.labBasis [0, 3] (FS FZ) 2048 else neutral)
  (ea, quad, _, balOk) <- bootInjectAndRunTel lab mode 16 seed
  let botRep = measureBandAxis lab.labBasis (axisAtom 1) (-100) 0 ea.eaState neutral quad 0
      topRep = measureBandAxis lab.labBasis (axisAtom 1) 1 100 ea.eaState neutral quad 0
  App1.pure (botRep, topRep, ea.eaNetSum, (ea.eaAntiOk, ea.eaSymOk, balOk))

export
runLabLightCone :
  GroupCoord k =>
  BlackBoxLab e box k ->
  StepMode ->
  (vRep18, tRep18 : ExcitationReport) ->
  App1 {u = Any} e (CausalLightConeReport, Bool, Bool)
runLabLightCone lab mode vRep18 tRep18 = App1.do
  let dpSeed  = seedBoundDipole lab.labBasis [4, 5] [4, 6] 8192
      excSeed = seedDirectedPulse lab.labBasis [0, 0] (FS FZ) 512
  eaVac2 <- bootInjectAndRun lab mode 2 excSeed
  eaBg2  <- bootInjectAndRun lab mode 2 dpSeed
  eaDp2  <- bootInjectAndRun lab mode 2 (dpSeed <+> excSeed)
  let exactSl = bandsEqualInBox lab.labBasis [-4, -3] [4, 3] eaDp2.eaState eaBg2.eaState eaVac2.eaState
      balOk   = eaVac2.eaBalOk && eaBg2.eaBalOk && eaDp2.eaBalOk
      symOk   = eaVac2.eaSymOk && eaBg2.eaSymOk && eaDp2.eaSymOk
      wVac2   = measureBandAxis lab.labBasis (axisAtom 1) (-3) 4 eaVac2.eaState neutral (staticQuad eaVac2) 0
      wDp2    = measureBandAxis lab.labBasis (axisAtom 1) (-3) 4 eaDp2.eaState  eaBg2.eaState (staticQuad eaDp2) 0
  App1.pure (MkCausalLightConeReport
               exactSl
               wVac2.excProbe.probeX wDp2.excProbe
               vRep18.excProbe.probeX tRep18.excProbe,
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
  StepMode ->
  App1 {u = Any} e (AnisotropicStressReport, Bool)
runLabAnisotropicStress lab mode = App1.do
  let ax = lab.labBasis
  eaQH  <- bootInjectAndRun lab mode 12 (seedEdgeFlux ax [0, 0] [1, 0] 8192)
  eaQV  <- bootInjectAndRun lab mode 12 (seedEdgeFlux ax [0, 0] [0, 1] 8192)
  eaBgH <- bootInjectAndRun lab mode 18 (stressSourceState ax True)
  eaBgV <- bootInjectAndRun lab mode 18 (stressSourceState ax False)
  (mH, balPH, antiPH, symPH) <- runLabExcitation lab mode 18 (stressSourceState ax True)  eaBgH.eaState
  (mV, balPV, antiPV, symPV) <- runLabExcitation lab mode 18 (stressSourceState ax False) eaBgV.eaState
  let qH     = loadQuadrupoleAxes ax (axisAtom 0) (axisAtom 1) (loadBox eaQH.eaState)
      qV     = loadQuadrupoleAxes ax (axisAtom 0) (axisAtom 1) (loadBox eaQV.eaState)
      symOk  = eaQH.eaSymOk && eaQV.eaSymOk && eaBgH.eaSymOk && eaBgV.eaSymOk &&
               antiPH && symPH && antiPV && symPV
      balOk  = eaQH.eaBalOk && eaQV.eaBalOk && eaBgH.eaBalOk && eaBgV.eaBalOk && balPH && balPV
      netTot = eaQH.eaNetSum + eaQV.eaNetSum + eaBgH.eaNetSum + eaBgV.eaNetSum + qsNetSum mH.excQuad + qsNetSum mV.excQuad
  App1.pure (MkAnisotropicStressReport
               qH qV
               mH.excProbe
               mV.excProbe
               symOk netTot,
             balOk)

public export
record LoadCoreMetrics where
  constructor MkLoadCoreMetrics
  lcWork      : Nat
  lcNetSum    : BoxInt
  lcAntiOk    : Bool
  lcSymOk     : Bool
  lcBalOk     : Bool
  lcLin       : SelfTrapReport
  lcTrap      : SelfTrapReport
  lcVac       : ExcitationReport
  lcTop       : ExcitationReport
  lcBot       : ExcitationReport
  lcTwoBody   : TwoBodyReport
  lcLightCone : CausalLightConeReport
  lcAniso     : AnisotropicStressReport

public export
Eq LoadCoreMetrics where
  a == b =
    a.lcWork == b.lcWork &&
    a.lcNetSum == b.lcNetSum &&
    a.lcAntiOk == b.lcAntiOk &&
    a.lcSymOk == b.lcSymOk &&
    a.lcBalOk == b.lcBalOk &&
    a.lcLin == b.lcLin &&
    a.lcTrap == b.lcTrap &&
    a.lcVac == b.lcVac &&
    a.lcTop == b.lcTop &&
    a.lcBot == b.lcBot &&
    a.lcTwoBody == b.lcTwoBody &&
    a.lcLightCone == b.lcLightCone &&
    a.lcAniso == b.lcAniso

public export
Show LoadCoreMetrics where
  show c =
    "LoadCoreMetrics(work=" ++ show c.lcWork ++
    ", net=" ++ show c.lcNetSum ++
    ", anti=" ++ show c.lcAntiOk ++
    ", sym=" ++ show c.lcSymOk ++
    ", bal=" ++ show c.lcBalOk ++ ")"

export
runLabCoreSuite :
  GroupCoord k =>
  BlackBoxLab e box k ->
  StepMode ->
  App1 {u = Any} e LoadCoreMetrics
runLabCoreSuite lab mode = App1.do
  let ax        = lab.labBasis
      dpTopSeed = seedBoundDipole ax [4, 5] [4, 6] 8192
      dpBotSeed = seedBoundDipole ax [4, -4] [4, -5] 8192
  (linRep, (antiLin, symLin, balLin))     <- runLabSelfTrap lab ModeLinear
  (trapRep, (antiTrap, symTrap, balTrap)) <- runLabSelfTrap lab mode
  eaBgTop <- bootInjectAndRun lab mode 18 dpTopSeed
  eaBgBot <- bootInjectAndRun lab mode 18 dpBotSeed
  (vRep, balV, antiV, symV) <- runLabExcitation lab mode 18 neutral   neutral
  (tRep, balT, antiT, symT) <- runLabExcitation lab mode 18 dpTopSeed eaBgTop.eaState
  (bRep, balB, antiB, symB) <- runLabExcitation lab mode 18 dpBotSeed eaBgBot.eaState
  (b2Bot, b2Top, net2B, (anti2B, sym2B, bal2B)) <- runLabTwoBody lab mode       True
  (b1Bot, _,     net1B, (anti1B, sym1B, bal1B)) <- runLabTwoBody lab mode       False
  (blBot, _,     net2L, (anti2L, sym2L, bal2L)) <- runLabTwoBody lab ModeLinear True
  (coneRep, balLC, symLC) <- runLabLightCone lab mode vRep tRep
  (asRep, balAS)          <- runLabAnisotropicStress lab mode
  let tbRep = MkTwoBodyReport b2Bot.excProbe b2Top.excProbe b1Bot.excProbe blBot.excProbe.probeSy
                              (mkQuadSummary (qsInitQ b2Bot.excQuad) (qsFinalQ b2Bot.excQuad) (qsMaxQ b2Bot.excQuad) net2B)
  let totalAbsNet = sum $ map abs [ qsNetSum vRep.excQuad, qsNetSum tRep.excQuad, qsNetSum bRep.excQuad
                                  , net2B, net1B, net2L
                                  , qsNetSum linRep.stQuad, qsNetSum trapRep.stQuad, asRep.asNetSum ]
  let antiAll     = all id [antiLin, antiTrap, antiV, antiT, antiB, anti2B, anti1B, anti2L]
  let symAll      = all id [symLin, symTrap, symV, symT, symB, sym2B, sym2L, sym1B, symLC, asRep.asSymLoadOk]
  let balAll      = all id [balLin, balTrap, balV, balT, balB, bal2B, bal1B, bal2L, balLC, balAS, eaBgTop.eaBalOk, eaBgBot.eaBalOk]
  App1.pure (MkLoadCoreMetrics (tRep.activeWorkSteps + trapRep.workSteps) totalAbsNet antiAll symAll balAll
                               linRep trapRep vRep tRep bRep tbRep coneRep asRep)

public export
selfTrapCriteriaOk : SelfTrapReport -> SelfTrapReport -> Bool
selfTrapCriteriaOk linRep trapRep =
  isConservedMonoQuad linRep.stQuad &&
  isConservedMonoQuad trapRep.stQuad &&
  (qsFinalQ linRep.stQuad * 100 >= qsInitQ linRep.stQuad * 95) &&
  (qsFinalQ trapRep.stQuad * 100 >= qsInitQ trapRep.stQuad * 95) &&
  propGe trapRep.coreShare (MkProportion 85 100) &&
  propGt trapRep.coreShare (addProportion linRep.coreShare (MkProportion 1 4))

public export
twoBodyCriteriaOk : TwoBodyReport -> Bool
twoBodyCriteriaOk tb =
  isConservedMonoQuad tb.tbQuad &&
  propGt tb.tbBot.probeY (addProportion tb.tbSingleBot.probeY (MkProportion 1 25)) &&
  (addProportion tb.tbBot.probeY tb.tbTop.probeY == MkProportion 1 1) &&
  (tb.tbBot.probeSy > 250000) &&
  (tb.tbTop.probeSy == negate tb.tbBot.probeSy) &&
  (tb.tbSingleBot.probeSy < 0) &&
  (tb.tbLinearBotSy < 0) &&
  (qsFinalQ tb.tbQuad * 100 >= qsInitQ tb.tbQuad * 95)

public export
lightConeCriteriaOk : CausalLightConeReport -> Bool
lightConeCriteriaOk lc =
  lc.clSpacelikeExact &&
  (lc.clEarlyDp.probeX == lc.clEarlyVacX) &&
  (lc.clEarlyDp.probeSy == 0) &&
  propLt lc.clLateDp.probeX lc.clLateVacX &&
  propGt lc.clLateDp.probeY (MkProportion 53 100) &&
  (lc.clLateDp.probeSy > 200000)

public export
anisotropicStressCriteriaOk : AnisotropicStressReport -> Bool
anisotropicStressCriteriaOk a =
  a.asSymLoadOk &&
  (a.asNetSum == 0) &&
  (a.asQuadHoriz > 100000000) &&
  (a.asQuadVert < -100000000) &&
  propLt (addProportion a.asProbeHoriz.probeX (MkProportion 1 50)) a.asProbeVert.probeX &&
  propGt a.asProbeHoriz.probeY a.asProbeVert.probeY &&
  (a.asProbeHoriz.probeSy > a.asProbeVert.probeSy + 100000)

public export
deflection4BCriteriaOk : LoadCoreMetrics -> Bool
deflection4BCriteriaOk m =
  let symSum = addProportion m.lcTop.excProbe.probeY m.lcBot.excProbe.probeY
  in isConservedMonoQuad m.lcVac.excQuad &&
     isConservedMonoQuad m.lcTop.excQuad &&
     isConservedMonoQuad m.lcBot.excQuad &&
     (qsFinalQ m.lcVac.excQuad * 100 >= qsInitQ m.lcVac.excQuad * 92) &&
     (qsFinalQ m.lcTop.excQuad * 100 >= qsInitQ m.lcTop.excQuad * 97) &&
     (m.lcVac.excProbe.probeY == MkProportion 1 2) &&
     (m.lcVac.excProbe.probeSy == 0) &&
     propLt (addProportion m.lcTop.excProbe.probeX (MkProportion 1 20)) m.lcVac.excProbe.probeX &&
     propGt m.lcTop.excProbe.probeY (MkProportion 53 100) &&
     (m.lcTop.excProbe.probeSy > 200000) &&
     (m.lcBot.excProbe.probeX == m.lcTop.excProbe.probeX) &&
     propLt m.lcBot.excProbe.probeY (MkProportion 1 2) &&
     (m.lcBot.excProbe.probeSy == negate m.lcTop.excProbe.probeSy) &&
     (symSum == MkProportion 1 1) &&
     (qsFinalQ m.lcBot.excQuad == qsFinalQ m.lcTop.excQuad)

public export
loadCoreCriteriaOk : LoadCoreMetrics -> Bool
loadCoreCriteriaOk c =
  c.lcAntiOk &&
  c.lcSymOk &&
  c.lcBalOk &&
  (c.lcNetSum == 0) &&
  selfTrapCriteriaOk c.lcLin c.lcTrap &&
  deflection4BCriteriaOk c &&
  twoBodyCriteriaOk c.lcTwoBody &&
  lightConeCriteriaOk c.lcLightCone &&
  anisotropicStressCriteriaOk c.lcAniso &&
  (c.lcWork > 0)

public export
sameExcitationTrajectory : ExcitationReport -> ExcitationReport -> Bool
sameExcitationTrajectory a b = a.excProbe == b.excProbe && a.excQuad == b.excQuad

public export
coreQuadranceMonoOk : LoadCoreMetrics -> Bool
coreQuadranceMonoOk c =
  all isConservedMonoQuad
    [ c.lcLin.stQuad, c.lcTrap.stQuad, c.lcVac.excQuad, c.lcTop.excQuad, c.lcBot.excQuad, c.lcTwoBody.tbQuad ]

public export
record ModeParityReport where
  constructor MkModeParityReport
  mpParityOk : Bool
  mpFlagsOk  : Bool
  mpWorkA    : Nat
  mpWorkB    : Nat

public export
Eq ModeParityReport where
  a == b =
    a.mpParityOk == b.mpParityOk &&
    a.mpFlagsOk == b.mpFlagsOk &&
    a.mpWorkA == b.mpWorkA &&
    a.mpWorkB == b.mpWorkB

public export
Show ModeParityReport where
  show m =
    "ModeParityReport(parity=" ++ show m.mpParityOk ++
    ", flags=" ++ show m.mpFlagsOk ++
    ", workA=" ++ show m.mpWorkA ++
    ", workB=" ++ show m.mpWorkB ++ ")"

public export
mkParityReport :
  EndAudit (Space 2) ->
  (ExcitationReport, Bool, Bool, Bool) ->
  EndAudit (RecBox BoxInt) ->
  (ExcitationReport, Bool, Bool, Bool) ->
  ModeParityReport
mkParityReport bgA (wA, balA, antiA, symA) bgB (wB, balB, antiB, symB) =
  let parOk = sameExcitationTrajectory wA wB && (qsNetSum wA.excQuad == 0) && (qsNetSum wB.excQuad == 0)
      flgOk = antiA && symA && balA && endAuditFlagsOk bgA &&
              antiB && symB && balB && endAuditFlagsOk bgB
  in MkModeParityReport parOk flgOk wA.activeWorkSteps wB.activeWorkSteps

export
runModeParityCheck :
  StepMode ->
  Nat ->
  App1 {u = Any} e ModeParityReport
runModeParityCheck mode steps = App1.do
  let dpA = seedBoundDipole (spaceBasis {n = 2}) [4, 5] [4, 6] 8192
      dpB = seedBoundDipole (recBoxBasis 2) [4, 5] [4, 6] 8192
  eaBgA <- bootInjectAndRun (flatLab {n = 2}) mode steps dpA
  eaBgB <- bootInjectAndRun (hereditaryLab 2) mode steps dpB
  resA  <- runLabExcitation (flatLab {n = 2}) mode steps dpA eaBgA.eaState
  resB  <- runLabExcitation (hereditaryLab 2) mode steps dpB eaBgB.eaState
  App1.pure (mkParityReport eaBgA resA eaBgB resB)

export
runParitySuite : App1 {u = Any} e (List (String, ModeParityReport))
runParitySuite = App1.do
  s <- runModeParityCheck (ModeFactor 1 4) 4
  b <- runModeParityCheck (ModeFactor 2 2) 4
  p <- runModeParityCheck (ModeFactor 4 1) 4
  App1.pure [("ModeSpread  (1,4)", s), ("ModeBalanced(2,2)", b), ("ModePaced   (4,1)", p)]

public export
modeLine : String -> ModeParityReport -> String
modeLine lbl m =
  "    - " ++ lbl ++ " -> parity=" ++ show m.mpParityOk ++ ", flags=" ++ show m.mpFlagsOk ++
  ", workA=" ++ show m.mpWorkA ++ ", workB=" ++ show m.mpWorkB

public export
mkAudit4and5Lines : LoadCoreMetrics -> List (String, ModeParityReport) -> Bool -> Bool -> List String
mkAudit4and5Lines cA par okA pass =
  [ "----------------------------------------------------------------"
  , "[Audit 4] Causal 1-Hop Interaction Load, 2-Body, Light-Cone & Anisotropic Quadrupole"
  , "  * 4A Self-Trapping (+4096/-4096 at (0,0)/(0,1), 20 sweeps):"
  , "    - Linear Dispersion  (A) -> " ++ show cA.lcLin
  , "    - Self-Trapped Core  (A) -> " ++ show cA.lcTrap
  , "  * 4B Zero-Warmup Causal 1-Hop Load Deflection (18 sweeps, decay 7/32, c=1):"
  , "    - Vacuum Control     (A) -> " ++ show cA.lcVac
  , "    - Top Dipole(4,5)    (A) -> " ++ show cA.lcTop
  , "    - Bot Dipole(4,-4)   (A) -> " ++ show cA.lcBot
  , "  * 4D Equal-Quadrance 2-Body Mutual Deflection (Two amp=2048 pulses, 16 sweeps):"
  , "    - Equal-Pulse Pair   (A) -> " ++ show cA.lcTwoBody
  , "  * 4E Causal Light-Cone Proof (Spacelike Exact t=2 -> Deflection t=18):"
  , "    - Light Cone Check   (A) -> " ++ show cA.lcLightCone
  , "  * 4F Symmetric LoadBox Anisotropic Stress & Quadrupole Polarization:"
  , "    - Anisotropic Stress (A) -> " ++ show cA.lcAniso
  , "  * Criteria Check (Canonical ModeSpread 4A/4B/4D/4E/4F): okA=" ++ show okA
  , "----------------------------------------------------------------"
  , "[Audit 5] Model A (`ClosedBox (Space 2)`) == Model B (`ClosedBox Configuration`) Parity Matrix (4-Sweep)"
  , "  * Multi-Mode Model A == Model B Parity (4 sweeps, anti/sym/zero-sum):"
  ] ++ map (uncurry modeLine) par ++
  [ "  * Canonical Model A Summary: net=" ++ show cA.lcNetSum ++
    ", dy=" ++ show (subProportion cA.lcTwoBody.tbBot.probeY cA.lcTwoBody.tbSingleBot.probeY) ++
    ", dX_4F=" ++ show (subProportion cA.lcAniso.asProbeHoriz.probeX cA.lcAniso.asProbeVert.probeX) ++
    ", workA=" ++ show cA.lcWork ++ ", tagFreeRoundTrip=" ++ show checkTagFreePackUnpackRoundTrip
  , "  -> Audit 4 & 5 pass=" ++ show pass
  ]

public export
modeParityAndWorkOk : ModeParityReport -> Bool
modeParityAndWorkOk m = m.mpParityOk && m.mpFlagsOk && (m.mpWorkB > m.mpWorkA)

public export
buildAudit4and5Report : LoadCoreMetrics -> List (String, ModeParityReport) -> (Bool, List String)
buildAudit4and5Report cA par =
  let okA      = loadCoreCriteriaOk cA
      seedRoot = packEvolutionStateToRoot emptyRecBox (seedDirectedPulse (recBoxBasis 2) [0, 0] (FS FZ) 512)
      parityOk =
        all (modeParityAndWorkOk . snd) par &&
        checkTagFreePackUnpackRoundTrip &&
        (totalMassRecBox seedRoot == 0) &&
        (cA.lcNetSum == 0) && cA.lcAntiOk && cA.lcSymOk && cA.lcBalOk
      pass     = okA && parityOk
  in (pass, mkAudit4and5Lines cA par okA pass)

export
runAudit4and5 : Has [Console] e => App e (Bool, List String, LoadCoreMetrics)
runAudit4and5 = do
  cA  <- app1 (runLabCoreSuite (flatLab {n = 2}) (ModeFactor 1 4))
  par <- app1 runParitySuite
  let res = buildAudit4and5Report cA par
  traverse_ putStrLn (snd res)
  pure (fst res, snd res, cA)
