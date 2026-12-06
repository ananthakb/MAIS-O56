import MAIS05
import MAIS05Research

/-!
# Source locations of the blueprint's Lean declarations

Run from the repository root, after `leanblueprint web` has written `blueprint/lean_decls`:

    lake env lean scripts/DeclLocations.lean

For every name in `blueprint/lean_decls` it writes `name<TAB>module<TAB>line` to
`blueprint/decl_locations.tsv`, using the declaration ranges stored in the environment.  The
blueprint post-processor uses it to link each `\lean{…}` name to its exact source line.  A name
that is not found gets empty module and line fields (`lake exe checkdecls` reports those).
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names ← IO.FS.lines "blueprint/lean_decls"
  let mut out := ""
  let mut missing : Nat := 0
  for raw in names do
    let s := raw.trimAscii.toString
    if s.isEmpty then continue
    let n := s.toName
    match env.getModuleIdxFor? n with
    | none =>
      missing := missing + 1
      out := out ++ s!"{s}\t\t\n"
    | some idx =>
      let mod := env.header.moduleNames[idx.toNat]!
      let line := match ← findDeclarationRanges? n with
        | some r => toString r.range.pos.line
        | none => ""
      out := out ++ s!"{s}\t{mod}\t{line}\n"
  IO.FS.writeFile "blueprint/decl_locations.tsv" out
  logInfo s!"decl_locations.tsv: {names.size} names, {missing} not found"
