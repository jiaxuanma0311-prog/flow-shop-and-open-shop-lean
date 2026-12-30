import Lean
import Lean.Replay

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [manifest, entry] := args | throw (IO.userError "Expected modules.txt and roots.txt")
  let mut own : NameSet := {}
  for line in (← IO.FS.lines manifest) do
    unless line.trim.isEmpty do own := own.insert line.trim.toName
  let mut roots : Array Import := #[]
  for line in (← IO.FS.lines entry) do
    unless line.trim.isEmpty do roots := roots.push {module := line.trim.toName}
  let src ← importModules roots {}
  let mut direct : NameSet := {}
  let mut modules := #[]
  for m in src.header.moduleNames do
    if own.contains m then
      modules := modules.push m
      let some idx := src.getModuleIdx? m | throw (IO.userError s!"Missing {m}")
      for dep in src.header.moduleData[idx.toNat]!.imports do
        if !own.contains dep.module then
          direct := direct.insert dep.module
  unless modules.size == own.toList.length do throw (IO.userError "Source closure mismatch")
  let imports := direct.toList.toArray.map fun n => ({module := n} : Import)
  let mut fresh ← importModules imports {}
  let mut seen : NameSet := {}
  for m in modules do
    if (fresh.getModuleIdx? m).isSome then throw (IO.userError s!"Project module {m} already imported")
  IO.println s!"Fresh kernel environment. {modules.size} project modules, {imports.size} external inputs"
  let mut count := 0
  let mut total := 0
  for m in modules do
    let some idx := src.getModuleIdx? m | throw (IO.userError s!"Missing module {m}")
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in src.header.moduleData[idx.toNat]!.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"Project axiom {ci.name}")
      if let some previous := fresh.toKernelEnv.find? ci.name then
        unless seen.contains ci.name do throw (IO.userError s!"External collision {ci.name}")

        unless previous.type == ci.type do throw (IO.userError s!"Inconsistent type {ci.name}")
        continue
      decls := decls.insert ci.name ci
      seen := seen.insert ci.name
    -- Start a new module with the checked kernel constants accumulated so
    -- far. Lean's per-module index of private names must be fresh.
    fresh := Environment.ofKernelEnv fresh.toKernelEnv
    try
      fresh ← Environment.replay decls fresh
    catch e =>
      throw (IO.userError s!"Kernel rejection in {m} at step {count+1}\n{e}")
    count := count + 1
    total := total + decls.size
    if count % 50 == 0 then
      IO.println s!"{count}/{modules.size}  {m}  {total} declarations"
      (← IO.getStdout).flush
  for n in [`FinalT1.complete, `FinalT1.theorem1, `FinalT1.corollary1, `JS.theorem3, `JS.Code.count_exact, `FinalT4.theorem4_full, `FinalT2.Results.theorem2, `FinalT2.Results.corollary2, `FinalT2.checked, `FinalT2.ordinal, `FinalT2.Results.detailed, `FinalT2.paperStatement] do
    unless (fresh.toKernelEnv.find? n).any (·.isTheorem) do throw (IO.userError s!"Missing theorem {n}")
  IO.println s!"Replayed {total} safe declarations in {count} modules. Verified the six result entry points and supplementary declarations."



