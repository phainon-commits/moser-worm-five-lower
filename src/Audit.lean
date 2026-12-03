import GlobalStrict
import Lean.Util.CollectAxioms

open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Later
open FifthStrict FifthStrict.SemanticRoute FifthStrict.TerminalCutArea.Registry
open Lean Elab Command

example : mu4 ≤ mu5 := GlobalStrict.fifth_worm_monotone

example : ∀ (start : Ledger),
    (∀ (g j : Nat) (row : Row) (b : Box), Partition.partGroups[g]? = some row →
      row.cuts[j]? = some b → ¬Known b → Enters start b) →
    Carries start frozen → RemainingGeometry → mu4 < mu5 :=
  GlobalStrict.fifth_worm_strict_of_route

example : FifthStrict.mu4 < FifthStrict.mu5 :=
  GlobalStrict.fifth_worm_strict

#print axioms FifthStrict.GlobalStrict.fifth_worm_strict
#print axioms FifthStrict.GlobalStrict.fifth_worm_monotone
#print axioms FifthStrict.GlobalStrict.fifth_worm_strict_of_route
run_cmd
  for target in [``FifthStrict.GlobalStrict.fifth_worm_strict,
                 ``FifthStrict.GlobalStrict.fifth_worm_monotone,
                 ``FifthStrict.GlobalStrict.fifth_worm_strict_of_route] do
    let deps ← collectAxioms target
    for dep in deps do
      let n := dep.toString
      unless n == "propext" || n == "Classical.choice" || n == "Quot.sound" ||
          n.contains "._native.native_decide.ax_" do
        throwError m!"unrecognized dependency {target}: {dep}"
      logInfo m!"{target}: {dep}"


