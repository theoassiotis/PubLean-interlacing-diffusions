import Lake.CLI.Check

open Lean

/-- Primitive targets from Lake Check in Lean 4.35.0. -/
private def primitiveTargets : Array Name := #[
  "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char", "optParam", "autoParam", "semiOutParam", "outParam"
].map String.toName

def main (args : List String) : IO Unit := do
  let [cfg, c, s] := args | throw <| IO.userError "expected configuration, challenge and solution"
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile cfg)
  let config : Lake.Check.Config ← IO.ofExcept <| fromJson? json
  let names := config.theorem_names.map String.toName
  let holes := (config.definition_names.getD #[]).map String.toName
  let axioms := config.permitted_axioms.map String.toName
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk c .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk s .read)
  IO.ofExcept <| Lake.Check.compareAt challenge solution (names ++ axioms) holes primitiveTargets
  IO.println s!"Lake comparison accepted {names.size} exact statements and their dependencies."
  IO.ofExcept <| Lake.Check.checkAxioms solution names holes axioms
  IO.println s!"Lake permitted-axiom check accepted all named solution closures: {axioms}"
