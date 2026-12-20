module Wiki.Main

import Control.App
import Control.App.Console
import Data.List
import FinScBox
import FinScSpaceTime
import FinScLens
import System
import Wiki.LensSterlingSpec
import Wiki.LensHorizonSpec
import Wiki.LensBoundaryAudits
import Wiki.LensLoadAudits
import Wiki.LensRelicAudits
import Wiki.LensFrameAudits

%default total

runLensExperimentSuite : Has [Console] e => Bool -> App e Bool
runLensExperimentSuite quickOnly = do
  putStrLn "========================================================"
  putStrLn "  FINSC-LENS HORIZONS, LAB & MULTI-OBSERVER WIKI SUITE  "
  putStrLn "========================================================"
  putStrLn "  [LensSterlingSpec]  All FinSc-Lens Sterling definitions verified at QTT 0."
  let hOk = checkLensHorizonAndReadoutSuite
  putStrLn ("  [LensHorizonSpec]   Horizon freeze, Goh factors, Proportion & EndAudit verified: " ++ show hOk)
  (p1, _) <- runAudit1
  (p3, _) <- runAudit3
  (p10, _) <- runStarCurvatureAudit
  if quickOnly
    then pure (hOk && p1 && p3 && p10)
    else do
      (p4, _, cA) <- runAudit4and5
      (p6, _)     <- runAudit6 cA
      (p7, _)     <- runAudit7
      (p8, _)     <- runAudit8
      (p9, _)     <- runFrameAudit
      pure (hOk && p1 && p3 && p10 && p4 && p6 && p7 && p8 && p9)

covering
main : IO ()
main = do
  args <- getArgs
  let quickOnly = elem "--quick" args
  ok <- run (runLensExperimentSuite quickOnly)
  if ok
    then putStrLn "✨ ALL FINSC-LENS SPECIFICATIONS & MULTI-OBSERVER EXPERIMENTS PASSED ✨"
    else do
      putStrLn "❌ FINSC-LENS SUITE FAILED"
      exitFailure
