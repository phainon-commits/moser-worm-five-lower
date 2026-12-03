import Cloud.Entry.LandingKeys
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem castRoot {id : Nat} {b c : Box} (h : AngleRoots.atRoot id = some b)
    (hc : AngleRoots.atRoot id = some c)
    (enters : SemanticRoute.Enters reachableHybrid c) :
    SemanticRoute.Enters reachableHybrid b := by
  have eq : b = c := Option.some.inj (h.symm.trans hc)
  simpa only [eq] using enters

theorem groupLength : Partition.partGroups.length = 32 := by decide +kernel

theorem cutLengths :
    Partition.partGroups.all (fun r => decide (r.cuts.size = 32)) = true := by
  decide +kernel

theorem bounds {g j : Nat} {r : Row} {b : Box}
    (hg : Partition.partGroups[g]? = some r) (hj : r.cuts[j]? = some b) :
    g < 32 ∧ j < 32 := by
  have rowlen : r.cuts.size = 32 :=
    of_decide_eq_true ((List.all_eq_true.mp cutLengths) _ (List.mem_of_getElem? hg))
  constructor
  · by_contra! h
    have noneAt : Partition.partGroups[g]? = none :=
      List.getElem?_eq_none (by simpa only [groupLength] using h)
    rw [noneAt] at hg
    contradiction
  · by_contra! h
    have noneAt : r.cuts[j]? = none := Array.getElem?_eq_none (by simpa only [rowlen] using h)
    rw [noneAt] at hj
    contradiction

theorem locate {g j : Nat} {r : Row} {b : Box} (bound : j < 32)
    (hg : Partition.partGroups[g]? = some r) (hj : r.cuts[j]? = some b) :
    AngleRoots.atRoot (32*g+j) = some b := by
  have div : (32*g+j)/32 = g := by omega
  have modEq : (32*g+j)%32 = j := by omega
  simp [AngleRoots.atRoot, div, modEq, hg, hj]
end FifthStrict.CloudEntry
