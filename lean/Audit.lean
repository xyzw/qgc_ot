import GCOT
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Audit.lean` after building GCOT.
Check the umbrella import against the sources and inspect the dependencies of
every project declaration, including private and generated ones.
-/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut mods : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  for path in ← System.FilePath.walkDir "GCOT" do
    if path.extension == some "lean" then
      let name := (path.withExtension "").components.foldl Name.str Name.anonymous
      unless env.header.moduleNames.contains name do
        throwError "Missing module {name} in GCOT.lean"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`GCOT).isPrefixOf mod then
      mods := mods + 1
      for ci in data.constants do
        decls := decls + 1
        if ci.isTheorem then thms := thms + 1
        for ax in ← collectAxioms ci.name do
          unless allowed.contains ax do
            throwError "{ci.name} in {mod} depends on {ax}"
          found := found.insert ax
  if mods == 0 || thms == 0 then throwError "No GCOT theorems found"
  logInfo m!"Checked {mods} modules including GCOT, {decls} declarations, {thms} theorems. Axioms used {found.toList}."

