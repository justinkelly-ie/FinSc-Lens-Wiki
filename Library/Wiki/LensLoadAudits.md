```idris
module Wiki.LensLoadAudits

import Control.App
import Control.App.Console
import FinScBox
import FinScSpaceTime
import FinScLens

%default total

--------------------------------------------------------------------------------
-- AUDITS 4 & 5: INTERACTION LOAD, 2-BODY, LIGHT-CONE, QUADRUPOLE & UNIVERSE AUDIT
--------------------------------------------------------------------------------

public export
ExcitationReport : Type
ExcitationReport = (BandProbe, QuadSummary, Nat)

public export
erProbe : ExcitationReport -> BandProbe
erProbe (p, _, _) = p

public export
erQuad : ExcitationReport -> QuadSummary
erQuad (_, q, _) = q

public export
erWork : ExcitationReport -> Nat
erWork (_, _, w) = w

public export
showExcitationReport : ExcitationReport -> String
showExcitationReport (p, q, w) =
  "Excitation(probe=" ++ showBandProbe p ++ ", quad=" ++ show q ++ ", work=" ++ show w ++ ")"

public export
SelfTrapReport : Type
SelfTrapReport = (QuadSummary, Proportion, Nat)

public export
showSelfTrapReport : SelfTrapReport -> String
showSelfTrapReport (q, sh, w) =
  "SelfTrap(quad=" ++ show q ++ ", coreShare=" ++ show sh ++ ", work=" ++ show w ++ ")"

public export
TwoBodyReport : Type
TwoBodyReport = (BandProbe, BandProbe, BandProbe, BoxInt, QuadSummary)

public export
showTwoBodyReport : TwoBodyReport -> String
showTwoBodyReport (b, t, s, l, q) =
  "TwoBody(bot=" ++ showBandProbe b ++ ", top=" ++ showBandProbe t ++
  ", singleBot=" ++ showBandProbe s ++ ", linBotSy=" ++ show l ++ ", quad=" ++ show q ++ ")"

public export
CausalLightConeReport : Type
CausalLightConeReport = (Bool, Proportion, BandProbe, Proportion, BandProbe)

public export
showCausalLightConeReport : CausalLightConeReport -> String
showCausalLightConeReport (ex, ev, ed, lv, ld) =
  "LightCone(spacelikeExact=" ++ show ex ++ ", earlyVacX=" ++ show ev ++
  ", earlyDp=" ++ showBandProbe ed ++ ", lateVacX=" ++ show lv ++ ", lateDp=" ++ showBandProbe ld ++ ")"

public export
AnisotropicStressReport : Type
AnisotropicStressReport = (BoxInt, BoxInt, BandProbe, BandProbe, Bool, BoxInt)

public export
showAnisotropicStressReport : AnisotropicStressReport -> String
showAnisotropicStressReport (qH, qV, pH, pV, sym, net) =
  "AnisoStress(qH=" ++ show qH ++ ", qV=" ++ show qV ++
  ", probeH=" ++ showBandProbe pH ++ ", probeV=" ++ showBandProbe pV ++
  ", symLoad=" ++ show sym ++ ", net=" ++ show net ++ ")"

public export
staticQuad : EndAudit -> QuadSummary
staticQuad ea = mkQuadSummary (eaQuad ea) (eaQuad ea) (eaQuad ea) (eaNetSum ea)

export
runLabSelfTrap :
  (posA, posB : Space 2) ->
  App1 {u = Any} e (SelfTrapReport, (Bool, Bool, Bool))
runLabSelfTrap posA posB = App1.do
  (ea, quad, _, balOk) <- bootInjectAndRunTel 2 8 (seedBoundDipole posA posB 4096)
  let coreShare = fieldCoreQuadranceShare [-1, -1] [1, 2] (eaState ea)
  App1.pure ((quad, coreShare, 8), (eaAntiOk ea, eaSymOk ea, balOk))

export
runLabExcitationAxis :
  (axisT : Configuration) ->
  Nat ->
  EvolutionState ->
  EvolutionState ->
  EvolutionState ->
  App1 {u = Any} e (ExcitationReport, Bool, Bool, Bool)
runLabExcitationAxis axisT steps excSeed extraBg bgState = App1.do
  (ea, quad, work, balOk) <- bootInjectAndRunTel 2 steps (extraBg <+> excSeed)
  let eRep : ExcitationReport
      eRep = (measureBandAxis axisT (-3) 4 (eaState ea) bgState, quad, work)
  App1.pure (eRep, balOk, eaAntiOk ea, eaSymOk ea)

export
runLabExcitation :
  Nat ->
  EvolutionState ->
  EvolutionState ->
  App1 {u = Any} e (ExcitationReport, Bool, Bool, Bool)
runLabExcitation steps =
  runLabExcitationAxis (axisAtom 1) steps (seedDirectedPulse [0, 0] (FS FZ) 512)

export
runLabTwoBody :
  Bool ->
  App1 {u = Any} e (ExcitationReport, ExcitationReport, BoxInt, (Bool, Bool, Bool))
runLabTwoBody bothPulses = App1.do
  let seed = seedDirectedPulse [0, -2] (FS FZ) 2048 <+>
             (if bothPulses then seedDirectedPulse [0, 2] (FS FZ) 2048 else neutral)
  (ea, quad, _, balOk) <- bootInjectAndRunTel 2 6 seed
  let botRep : ExcitationReport
      botRep = (measureBandAxis (axisAtom 1) (-100) 0 (eaState ea) neutral, quad, 0)
      topRep : ExcitationReport
      topRep = (measureBandAxis (axisAtom 1) 1 100 (eaState ea) neutral, quad, 0)
  App1.pure (botRep, topRep, eaNetSum ea, (eaAntiOk ea, eaSymOk ea, balOk))

export
runLabLightCone :
  (vRep6, tRep6 : ExcitationReport) ->
  App1 {u = Any} e (CausalLightConeReport, Bool, Bool)
runLabLightCone vRep6 tRep6 = App1.do
  let dpSeed  = seedBoundDipole [4, 5] [4, 6] 8192
      excSeed = seedDirectedPulse [0, 0] (FS FZ) 512
  eaVac1 <- bootInjectAndRun 2 1 excSeed
  eaBg1  <- bootInjectAndRun 2 1 dpSeed
  eaDp1  <- bootInjectAndRun 2 1 (dpSeed <+> excSeed)
  let exactSl = bandsEqualInBox [-4, -3] [4, 3] (eaState eaDp1) (eaState eaBg1) (eaState eaVac1)
      balOk   = eaBalOk eaVac1 && eaBalOk eaBg1 && eaBalOk eaDp1
      symOk   = eaSymOk eaVac1 && eaSymOk eaBg1 && eaSymOk eaDp1
      wVac1   = measureBandAxis (axisAtom 1) (-3) 4 (eaState eaVac1) neutral
      wDp1    = measureBandAxis (axisAtom 1) (-3) 4 (eaState eaDp1)  (eaState eaBg1)
  App1.pure (( exactSl
             , bpX wVac1, wDp1
             , bpX (erProbe vRep6), erProbe tRep6 ),
             balOk, symOk)

public export
stressSourceState : Bool -> EvolutionState
stressSourceState True =
  seedEdgeFlux [0, 3] [1, 3] 8192 <+> seedEdgeFlux [1, 3] [2, 3] 8192
stressSourceState False =
  seedEdgeFlux [1, 2] [1, 3] 8192 <+> seedEdgeFlux [1, 3] [1, 4] 8192

export
runLabAnisotropicStress : App1 {u = Any} e (AnisotropicStressReport, Bool)
runLabAnisotropicStress = App1.do
  eaQH  <- bootInjectAndRun 2 2 (seedEdgeFlux [0, 0] [1, 0] 8192)
  eaQV  <- bootInjectAndRun 2 2 (seedEdgeFlux [0, 0] [0, 1] 8192)
  eaBgH <- bootInjectAndRun 2 6 (stressSourceState True)
  eaBgV <- bootInjectAndRun 2 6 (stressSourceState False)
  (mH, balPH, antiPH, symPH) <- runLabExcitation 6 (stressSourceState True)  (eaState eaBgH)
  (mV, balPV, antiPV, symPV) <- runLabExcitation 6 (stressSourceState False) (eaState eaBgV)
  let qH     = loadQuadrupoleAxes (axisAtom 0) (axisAtom 1) (loadBox (eaState eaQH))
      qV     = loadQuadrupoleAxes (axisAtom 0) (axisAtom 1) (loadBox (eaState eaQV))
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
runLabCoreSuite : App1 {u = Any} e LoadCoreMetrics
runLabCoreSuite = App1.do
  let dpTopSeed = seedBoundDipole [1, 3]  [1, 4]  8192
      dpBotSeed = seedBoundDipole [1, -2] [1, -3] 8192
  (sepRep,  (antiSep,  symSep,  balSep))  <- runLabSelfTrap [0, -2] [0, 3]
  (trapRep, (antiTrap, symTrap, balTrap)) <- runLabSelfTrap [0, 0]  [0, 1]
  eaBgTop <- bootInjectAndRun 2 6 dpTopSeed
  eaBgBot <- bootInjectAndRun 2 6 dpBotSeed
  (vRep, balV, antiV, symV) <- runLabExcitation 6 neutral   neutral
  (tRep, balT, antiT, symT) <- runLabExcitation 6 dpTopSeed (eaState eaBgTop)
  (bRep, balB, antiB, symB) <- runLabExcitation 6 dpBotSeed (eaState eaBgBot)
  (b2Bot, b2Top, net2B, (anti2B, sym2B, bal2B)) <- runLabTwoBody True
  (b1Bot, _,     net1B, (anti1B, sym1B, bal1B)) <- runLabTwoBody False
  (coneRep, balLC, symLC) <- runLabLightCone vRep tRep
  (asRep, balAS)          <- runLabAnisotropicStress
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
  propGt trapShare sepShare

public export
twoBodyCriteriaOk : TwoBodyReport -> Bool
twoBodyCriteriaOk (bot, top, sng, sngSy, q) =
  isConservedMonoQuad q &&
  (addProportion (bpY bot) (bpY top) == MkProportion 1 1) &&
  (bpSy top == negate (bpSy bot)) &&
  (bpY bot /= bpY sng) &&
  (bpSy bot /= sngSy)

public export
lightConeCriteriaOk : CausalLightConeReport -> Bool
lightConeCriteriaOk (slExact, eVacX, eDp, lVacX, lDp) =
  slExact &&
  (bpX eDp == eVacX) &&
  (bpSy eDp == 0) &&
  (bpX lDp /= lVacX) &&
  propGt (bpY lDp) (MkProportion 1 2) &&
  (bpSy lDp > 0)

public export
anisotropicStressCriteriaOk : AnisotropicStressReport -> Bool
anisotropicStressCriteriaOk (qH, qV, pH, pV, symOk, net) =
  symOk &&
  (net == 0) &&
  (qH > 0) &&
  (qV < 0) &&
  (pH /= pV)

public export
deflection4BCriteriaOk : LoadCoreMetrics -> Bool
deflection4BCriteriaOk m =
  let symSum = addProportion (bpY (erProbe (lcTop m))) (bpY (erProbe (lcBot m)))
  in isConservedMonoQuad (erQuad (lcVac m)) &&
     isConservedMonoQuad (erQuad (lcTop m)) &&
     isConservedMonoQuad (erQuad (lcBot m)) &&
     (bpY (erProbe (lcVac m)) == MkProportion 1 2) &&
     (bpSy (erProbe (lcVac m)) == 0) &&
     (bpX (erProbe (lcTop m)) /= bpX (erProbe (lcVac m))) &&
     propGt (bpY (erProbe (lcTop m))) (MkProportion 1 2) &&
     (bpSy (erProbe (lcTop m)) > 0) &&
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
coreQuadranceMonoOk : LoadCoreMetrics -> Bool
coreQuadranceMonoOk c =
  let (_, _, _, _, tbQ) = lcTwoBody c
  in all isConservedMonoQuad
       [ fst (lcSep c), fst (lcTrap c), erQuad (lcVac c), erQuad (lcTop c), erQuad (lcBot c), tbQ ]

public export
mkAudit4and5Lines : LoadCoreMetrics -> Bool -> Bool -> Bool -> List String
mkAudit4and5Lines c okA epochOk pass =
  let (tbBot, _, tbSingleBot, _, _) = lcTwoBody c
      (_, _, asProbeHoriz, asProbeVert, _, _) = lcAniso c
  in [ "----------------------------------------------------------------"
     , "[Audit 4] Universal Parameter-Free Retarded Load, 2-Body, Light-Cone & Anisotropic Quadrupole"
     , "  * 4A Self-Trapping (amp=4096, 8 sweeps):"
     , "    - Separated Dipole (d=5) -> " ++ showSelfTrapReport (lcSep c)
     , "    - Self-Trapped Core (d=1) -> " ++ showSelfTrapReport (lcTrap c)
     , "  * 4B Zero-Warmup Simplex Retarded Load Deflection (6 sweeps, c=1):"
     , "    - Vacuum Control          -> " ++ showExcitationReport (lcVac c)
     , "    - Top Dipole(1,3/1,4)     -> " ++ showExcitationReport (lcTop c)
     , "    - Bot Dipole(1,-2/1,-3)   -> " ++ showExcitationReport (lcBot c)
     , "  * 4D Equal-Quadrance 2-Body Mutual Deflection (Two amp=2048 pulses, 6 sweeps):"
     , "    - Equal-Pulse Pair        -> " ++ showTwoBodyReport (lcTwoBody c)
     , "  * 4E Causal Light-Cone Proof (Spacelike Exact t=1 -> Deflection t=6):"
     , "    - Light Cone Check        -> " ++ showCausalLightConeReport (lcLightCone c)
     , "  * 4F Symmetric LoadBox Anisotropic Stress & Quadrupole Polarization:"
     , "    - Anisotropic Stress      -> " ++ showAnisotropicStressReport (lcAniso c)
     , "  * Criteria Check (Universal Law 4A/4B/4D/4E/4F): ok=" ++ show okA
     , "----------------------------------------------------------------"
     , "[Audit 5] 5-Component Zero-Tag Universe & Bound-Matter Residue Audit"
     , "  * Tag-free 5-component round-trip: " ++ show checkTagFreePackUnpackRoundTrip
     , "  * 0D -> 3+1D self-bounded epoch (amp=100) & Quantum Floor (amp=1): ok=" ++ show epochOk
     , "  * Canonical Universe Summary: net=" ++ show (lcNetSum c) ++
       ", dy=" ++ show (subProportion (bpY tbBot) (bpY tbSingleBot)) ++
       ", dX_4F=" ++ show (subProportion (bpX asProbeHoriz) (bpX asProbeVert)) ++
       ", work=" ++ show (lcWork c)
     , "  -> Audit 4 & 5 pass=" ++ show pass
     ]

export
runAudit4and5 : Has [Console] e => App e (Bool, List String)
runAudit4and5 = do
  c     <- app1 runLabCoreSuite
  ep1   <- app1 (runUniverseEpoch0D 1)
  ep100 <- app1 (runUniverseEpoch0D 100)
  let okA     = loadCoreCriteriaOk c
      epochOk = isValidEndAudit ep1 &&
                isValidEndAudit ep100 &&
                (eaMatterQuad ep1 == 0) &&
                (eaMatterQuad ep100 > 0) &&
                (eaQuad ep100 <= 40000)
      pass    = okA && epochOk && checkTagFreePackUnpackRoundTrip &&
                (lcNetSum c == 0) && lcAntiOk c && lcSymOk c && lcBalOk c
      lns     = mkAudit4and5Lines c okA epochOk pass
  traverse_ putStrLn lns
  pure (pass, lns)
```
