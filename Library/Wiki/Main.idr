module Wiki.Main

import System
import Wiki.LensSterlingSpec
import Wiki.LensHorizonSpec

%default total

main : IO ()
main = do
  putStrLn "========================================================"
  putStrLn "  FINSC-LENS HORIZONS & STERLING WIKI SUITE             "
  putStrLn "========================================================"
  putStrLn "  [LensSterlingSpec]  All FinSc-Lens Sterling definitions verified at QTT 0."
  if checkLensHorizonAndReadoutSuite
    then do
      putStrLn "  [LensHorizonSpec]   Horizon freeze, Goh factors & Proportion readouts verified."
      putStrLn "✨ ALL FINSC-LENS SPECIFICATIONS & STERLING AUDITS PASSED ✨"
    else do
      putStrLn "❌ FINSC-LENS SUITE FAILED"
      exitFailure
