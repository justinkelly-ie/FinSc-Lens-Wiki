```idris

module Wiki.LensBoundaryAudits

import Control.App
import Control.App.Console
import FinScBox
import FinScSpaceTime
import FinScLens

%default total

--------------------------------------------------------------------------------
-- 1. PROBE FIXTURES & AUDIT BOUNDARY HARNESSES (`(5, 0)` / `(30, 30)` PROBES)
--------------------------------------------------------------------------------

||| Canonical triad `(+2, +2, -1)` at axes `1, 2, 3` used as a non-trivial boundary probe payload.
public export
protonRecBox : Configuration
protonRecBox =
  singletonRecBox (scalarKeyRecBox 1) 2 <+>
  singletonRecBox (scalarKeyRecBox 2) 2 <+>
  singletonRecBox (scalarKeyRecBox 3) (-1)

public export
protonSettingText : String
protonSettingText = "{{[]:[1]}:[2], {[]:[2]}:[2], {[]:[3]}:[-1]}"

export
runFlatGuardedSplitBoundary :
  Has [Exception UniverseErr] e =>
  String -> BoxInt -> BoxInt -> App e CloseOutcome
runFlatGuardedSplitBoundary settingTxt wA wB = do
  Element _ _ <- validateAndDecodeSetting settingTxt
  Element _ _ <- requireBalancedSplit wA wB
  let p50 : Space 2
      p50 = [5, 0]
  st <- app1 $ App1.do
    u0 <- bootFlatWith (spaceBasis {n = 2})
    u1 <- splitFlatFromVacuum p50 p50 wA u0
    closeClosed0D u1
  pure (classifyFlatClose st)

export
requireNaturalCompletion :
  Has [Exception UniverseErr] e =>
  HorizonObservationReport -> App e HorizonObservationReport
requireNaturalCompletion rep@(tm, _, cyc, _, rsn) =
  case rsn of
    YieldExhausted     => throw (HorizonFrozenError tm rsn cyc)
    StepHorizonReached => throw (HorizonFrozenError tm rsn cyc)
    NaturalCompletion  => pure rep

export
runFlatHorizonProbe :
  Has [Exception UniverseErr] e =>
  HorizonSpec -> App e HorizonObservationReport
runFlatHorizonProbe spec = do
  Element validSpec _ <- requireValidHorizon spec
  let p50 : Space 2
      p50 = [5, 0]
      p30 : Space 2
      p30 = [30, 30]
  rep <- app1 $ App1.do
    u0  <- bootFlatWith (spaceBasis {n = 2})
    u1  <- splitFlatFromVacuum p50 p30 (MkBoxInt 14) u0
    obs <- observeClosedPure
             (\st =>
                let baseWork     = weightMagnitude (lookupNestedBox p50 p50 (polarityBox st))
                    workPerCycle = if baseWork == 0 then 0 else baseWork + 2 * validSpec.retroDepth
                in observeHorizonFreeze validSpec workPerCycle)
             u1
    let MkPureObs u2 rep _ = obs
    _ <- closeClosed0D u2
    App1.pure rep
  requireNaturalCompletion rep

export
runHereditaryGuardedSplitBoundary :
  Has [Exception UniverseErr] e =>
  String -> BoxInt -> BoxInt -> App e CloseOutcome
runHereditaryGuardedSplitBoundary settingTxt wA wB = do
  Element payload _ <- validateAndDecodeSetting settingTxt
  Element _ _       <- requireBalancedSplit wA wB
  let p50 = mkRecBoxCoord [5, 0]
  root <- app1 $ App1.do
    u0 <- bootHereditary0D
    u1 <- splitHereditaryFromVacuum p50 p50 payload u0
    closeClosed0D u1
  pure (classifyHereditaryClose root)

export
runHereditaryHorizonProbe :
  Has [Exception UniverseErr] e =>
  HorizonSpec -> Configuration -> App e HorizonObservationReport
runHereditaryHorizonProbe spec crossingPayload = do
  Element validSpec _ <- requireValidHorizon spec
  let p50  = mkRecBoxCoord [5, 0]
      p30  = mkRecBoxCoord [30, 30]
      lens = MkExternalLens
               (lookupLocalizedAt p50)
               (blackShift validSpec.retroDepth)
               emptyRecBox
               (\zoomed =>
                  let workPerCycle = swWorkSteps (streamPeelWorkRecBox zoomed)
                  in observeHorizonFreeze validSpec workPerCycle)
  rep <- app1 $ App1.do
    u0  <- bootHereditary0D
    u1  <- splitHereditaryFromVacuum p50 p30 crossingPayload u0
    obs <- observeClosedLens lens u1
    let MkPureObs u2 rep _ = obs
    _ <- closeClosed0D u2
    App1.pure rep
  requireNaturalCompletion rep

--------------------------------------------------------------------------------
-- 2. AUDIT 1: 0D ROOT CONSERVATION & BOUNDARY `Dec`/`Subset` EXCEPTION GUARD
--------------------------------------------------------------------------------

export
catchUniverseErr : App (UniverseErr :: e) a -> (UniverseErr -> Bool) -> App e Bool
catchUniverseErr act onErr =
  handle act (\_ => pure False) (\err => pure (onErr err))

export
runAudit1 : Has [Console] e => App e (Bool, List String)
runAudit1 = do
  let h = "----------------------------------------------------------------"
  let t = "[Audit 1] 0D Root Conservation & Boundary Exception Guard"
  outA <- handle (the (App (UniverseErr :: e) (Either UniverseErr CloseOutcome))
                    (Right <$> runFlatGuardedSplitBoundary protonSettingText 5 (-5)))
                 pure
                 (pure . Left)
  outB <- handle (the (App (UniverseErr :: e) (Either UniverseErr CloseOutcome))
                    (Right <$> runHereditaryGuardedSplitBoundary protonSettingText 1 (-1)))
                 pure
                 (pure . Left)
  let collapseOk = (outA == Right CleanVacuumCollapse) && (outB == Right CleanVacuumCollapse)
  let renderRes  = either (\err => "UNEXPECTED_ERR:" ++ show err) show

  caughtBadText <- catchUniverseErr
                     (validateAndDecodeSetting "{broken_multiset")
                     (\case InvalidMultisetTextError _ => True; _ => False)

  caughtUnbalanced <- catchUniverseErr
                        (runHereditaryGuardedSplitBoundary protonSettingText 3 0)
                        (\case UnbalancedVacuumSplitError net => net == 3; _ => False)

  caughtOpenHorizon <- catchUniverseErr
                         (runFlatHorizonProbe (MkHorizonSpec OpenFuture 0 10))
                         (\case InvalidHorizonSpecError _ => True; _ => False)

  let specTxt = encodeZoomSpec (blackShift 2) (redShift 1) protonRecBox
  zoomSpecOk <- handle (the (App (UniverseErr :: e) Bool)
                            (do ((sS, tS), unzoomed, zoomed) <- loadZoomSpec specTxt
                                pure ((sS == blackShift 2) &&
                                      (tS == redShift 1) &&
                                      (unzoomed == protonRecBox) &&
                                      (zoomed == applyZoom sS tS protonRecBox) &&
                                      (invertZoom sS tS zoomed == protonRecBox))))
                       pure
                       (\_ => pure False)

  caughtBadZoomSpec <- catchUniverseErr
                         (loadZoomSpec protonSettingText)
                         (\case InvalidMultisetTextError _ => True; _ => False)

  let flatSeed = seedBoundDipole (spaceBasis {n = 2}) [0, 0] [0, 1] 10
      flatTxt  = closeOutcomeText (classifyFlatCloseWith (spaceBasis {n = 2}) flatSeed)
  flatSpecOk <- handle (the (App (UniverseErr :: e) Bool)
                            (do Element root _ <- validateAndDecodeSetting flatTxt
                                let st = rootEvolutionState root
                                pure ((stateQuadrance st == 400) && (stateNetSum st == 0))))
                       pure
                       (\_ => pure False)

  let pass = collapseOk && caughtBadText && caughtUnbalanced && caughtOpenHorizon && zoomSpecOk && caughtBadZoomSpec && flatSpecOk
  let lines = [ h
              , t
              , "  * Coincident 0D collapse (Flat vs Hereditary): " ++ renderRes outA ++ " | " ++ renderRes outB
              , "  * Boundary Dec guard caught InvalidMultisetTextError : " ++ show caughtBadText
              , "  * Boundary Zero-Sum guard caught UnbalancedSplitError : " ++ show caughtUnbalanced
              , "  * Boundary Horizon Dec guard caught InvalidHorizonSpecError: " ++ show caughtOpenHorizon
              , "  * Boundary Zoom-Spec codec round-trip & malformed rejection: " ++ show (zoomSpecOk && caughtBadZoomSpec)
              , "  * Boundary Model-A canonical close spec round-trip: " ++ show flatSpecOk
              , "  -> Audit 1 pass=" ++ show pass
              ]
  traverse_ putStrLn lines
  pure (pass, lines)

--------------------------------------------------------------------------------
-- 3. AUDIT 3: OBSERVER = TIME HORIZON & NON-INTERFERING EXTERNAL LENSES
--------------------------------------------------------------------------------

export
probeFrozenCycles :
  App (UniverseErr :: e) HorizonObservationReport -> App e (Nat, String)
probeFrozenCycles act =
  handle act
    (\rep@(_, _, cyc, _, _) => pure (cyc, "COMPLETED:" ++ show rep))
    (\err => case err of
               HorizonFrozenError tm rsn cyc =>
                 pure (cyc, "CAUGHT " ++ show (HorizonFrozenError tm rsn cyc))
               other => pure (0, "OTHER:" ++ show other))

export
stepAndObserveZoom :
  Bool ->
  Bool ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (Res Bool (\_ => ClosedBox () Configuration))
stepAndObserveZoom False _ u = App1.do
  u1 <- stepHereditaryWith 2 (canonDynamicsParams (ModeFactor 1 4)) u
  App1.pure1 (True # u1)
stepAndObserveZoom True True u = App1.do
  u1   <- stepHereditaryWith 2 (canonDynamicsParams (ModeFactor 1 4)) u
  obsW <- observeClosedLens (zoomedRecBoxLens (blackShift 1) (redShift 1) (/= emptyRecBox)) u1
  let MkPureObs u2 _ _ = obsW
  App1.pure1 (True # u2)
stepAndObserveZoom True False u = App1.do
  u1   <- stepHereditaryWith 2 (canonDynamicsParams (ModeFactor 1 4)) u
  obsS <- observeClosedLens (zoomedRecBoxLens (blackShift 2) emptyRecBox (/= emptyRecBox)) u1
  let MkPureObs u2 sOk _ = obsS
  obsT <- observeClosedLens (zoomedRecBoxLens emptyRecBox (blackShift 1) (/= emptyRecBox)) u2
  let MkPureObs u3 tOk _ = obsT
  obsR <- observeClosedLens (zoomedRecBoxLens (redShift 1) (redShift 1) renderRecBox) u3
  let MkPureObs u4 txt _ = obsR
  App1.pure1 ((sOk && tOk && txt /= "" && txt /= "[]") # u4)

export
driveHereditaryRef :
  Bool ->
  Nat ->
  Nat ->
  (1 u : ClosedBox () Configuration) ->
  Bool ->
  App1 {u = Any} e (String, Bool)
driveHereditaryRef _ Z Z u snapsOk = App1.do
  r <- closeClosed0D u
  App1.pure (closeOutcomeText (classifyHereditaryClose r), snapsOk)
driveHereditaryRef observeZooms Z (S lrem) u snapsOk = App1.do
  (ok1 # u1) <- stepAndObserveZoom observeZooms False u
  driveHereditaryRef observeZooms Z lrem u1 (snapsOk && ok1)
driveHereditaryRef observeZooms (S wrem) live u snapsOk = App1.do
  (_ # u1) <- stepAndObserveZoom observeZooms True u
  case wrem of
    Z => case live of
           Z   => driveHereditaryRef observeZooms Z Z u1 snapsOk
           S _ => App1.do
             uw <- injectHereditaryState (seedDirectedPulse (recBoxBasis 2) [0, 0] (FS FZ) 512) u1
             driveHereditaryRef observeZooms Z live uw snapsOk
    S _ => driveHereditaryRef observeZooms wrem live u1 snapsOk

export
runHereditaryRef : Bool -> App1 {u = Any} e (String, Bool)
runHereditaryRef observeZooms = App1.do
  u0 <- bootHereditary0D
  u1 <- injectHereditaryState (seedBoundDipole (recBoxBasis 2) [4, 5] [4, 6] 8192) u0
  driveHereditaryRef observeZooms 3 3 u1 True

export
runAudit3 : Has [Console] e => App e (Bool, List String)
runAudit3 = do
  let h = "----------------------------------------------------------------"
  let t = "[Audit 3] Horizon Cutoffs (`RetroTime 0` vs `RetroTime 2`) & Non-Interfering Lenses"
  let coarseSpec = mkPolyBoundHorizonSpec 10 0
  let deepUVSpec = mkPolyBoundHorizonSpec 10 2
  (cA0, msgA0) <- probeFrozenCycles (the (App (UniverseErr :: e) HorizonObservationReport) (runFlatHorizonProbe coarseSpec))
  (cA2, msgA2) <- probeFrozenCycles (the (App (UniverseErr :: e) HorizonObservationReport) (runFlatHorizonProbe deepUVSpec))
  (cB0, msgB0) <- probeFrozenCycles (the (App (UniverseErr :: e) HorizonObservationReport) (runHereditaryHorizonProbe coarseSpec protonRecBox))
  (cB2, msgB2) <- probeFrozenCycles (the (App (UniverseErr :: e) HorizonObservationReport) (runHereditaryHorizonProbe deepUVSpec protonRecBox))
  (unobsTxt, _)           <- app1 (runHereditaryRef False)
  (obsTxt, zoomSnapsOk) <- app1 (runHereditaryRef True)
  let nonInterfering = (unobsTxt == obsTxt) && (unobsTxt /= "[]") && zoomSnapsOk
  let okA = cA0 > cA2 && cA2 > 0
  let okB = cB0 > cB2 && cB2 > 0
  let pass = okA && okB && nonInterfering
  let lines = [ h
              , t
              , "  * Model A Coarse (RetroTime 0): " ++ msgA0
              , "  * Model A DeepUV (RetroTime 2): " ++ msgA2
              , "  * Model B Coarse (RetroTime 0): " ++ msgB0
              , "  * Model B DeepUV (RetroTime 2): " ++ msgB2
              , "  * Non-interference (unobserved == space/time-zoomed observed, QTT 0 Refl): " ++ show nonInterfering
              , "  -> Audit 3 pass=" ++ show pass
              ]
  traverse_ putStrLn lines
  pure (pass, lines)
```