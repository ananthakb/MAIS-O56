import MAIS05
import MAIS05Research

/-!
Dump the declarations of the library and the constants each one refers to (in its type and,
for definitions, theorems and structures, its value), as JSON lines. `blueprint/gen.py` reads
this to compute the `\uses` edges of the blueprint, and to check that every `\lean{…}` name of
the blueprint exists.

Run (from the repository root): `lake env lean blueprint/DumpDeps.lean > blueprint/deps.jsonl`
-/

open Lean Elab Command

elab "#dump_deps" : command => do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`MAIS05).isPrefixOf mod || (`MAIS05Research).isPrefixOf mod do continue
    for n in data.constNames do
      let some ci := env.find? n | continue
      let kind := match ci with
        | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "structure"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .opaqueInfo _ => "opaque"
        | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
      let mut uses := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then uses := uses ++ v.getUsedConstants
      if let .inductInfo iv := ci then uses := uses ++ iv.ctors.toArray
      let fields := if isStructure env n then
          (getStructureFieldsFlattened env n (includeSubobjectFields := false)).map
            fun f => (n ++ f).toString
        else #[]
      let js := Json.mkObj [("name", toJson n.toString), ("module", toJson mod.toString),
        ("kind", toJson kind), ("uses", toJson (uses.map (·.toString))),
        ("fields", toJson fields)]
      IO.println js.compress

#dump_deps
