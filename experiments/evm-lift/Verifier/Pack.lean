import Lean
import PccPack
open Lean PCC.Producer

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Model}] {}
  let producer ← importModules #[{module := `Certificate}] {}
  let (_, r) ← (pack base producer none (mkConst `Deployment.lifecycle)).run {}
  IO.FS.writeFile "property.expr" ("predicate-v1 storage:0 wallet:signer\n" ++ String.intercalate "\n" r.rows.toList ++ "\n")
  let (idx, t) ← (pack base producer none (mkConst `Payment.evaluate)).run {}
  let (_, q) ← (pack base producer none (mkConst `Deployment.certificate)).run t
  IO.FS.writeFile "proof.expr" (s!"lifecycle-v1 {idx}\n" ++ String.intercalate "\n" q.rows.toList ++ "\n")
