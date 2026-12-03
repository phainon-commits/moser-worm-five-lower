import Mathlib.Tactic.IntervalCases
import Cloud.Entry.RootsGroup00
import Cloud.Entry.RootsGroup01
import Cloud.Entry.RootsGroup02
import Cloud.Entry.RootsGroup03
import Cloud.Entry.RootsGroup04
import Cloud.Entry.RootsGroup05
import Cloud.Entry.RootsGroup06
import Cloud.Entry.RootsGroup07
import Cloud.Entry.RootsGroup08
import Cloud.Entry.RootsGroup09
import Cloud.Entry.RootsGroup10
import Cloud.Entry.RootsGroup11
import Cloud.Entry.RootsGroup12
import Cloud.Entry.RootsGroup13
import Cloud.Entry.RootsGroup14
import Cloud.Entry.RootsGroup15
import Cloud.Entry.RootsGroup16
import Cloud.Entry.RootsGroup17
import Cloud.Entry.RootsGroup18
import Cloud.Entry.RootsGroup19
import Cloud.Entry.RootsGroup20
import Cloud.Entry.RootsGroup21
import Cloud.Entry.RootsGroup22
import Cloud.Entry.RootsGroup23
import Cloud.Entry.RootsGroup24
import Cloud.Entry.RootsGroup25
import Cloud.Entry.RootsGroup26
import Cloud.Entry.RootsGroup27
import Cloud.Entry.RootsGroup28
import Cloud.Entry.RootsGroup29
import Cloud.Entry.RootsGroup30
import Cloud.Entry.RootsGroup31
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rootsAll (g j : Nat) (r : Row) (b : Box)
    (hg : Partition.partGroups[g]? = some r) (hj : r.cuts[j]? = some b) :
    SemanticRoute.Enters reachableHybrid b := by
  obtain ⟨bg,bj⟩ := bounds hg hj
  have source := locate bj hg hj
  interval_cases g
  · exact rootsGroup00 j bj b source
  · exact rootsGroup01 j bj b source
  · exact rootsGroup02 j bj b source
  · exact rootsGroup03 j bj b source
  · exact rootsGroup04 j bj b source
  · exact rootsGroup05 j bj b source
  · exact rootsGroup06 j bj b source
  · exact rootsGroup07 j bj b source
  · exact rootsGroup08 j bj b source
  · exact rootsGroup09 j bj b source
  · exact rootsGroup10 j bj b source
  · exact rootsGroup11 j bj b source
  · exact rootsGroup12 j bj b source
  · exact rootsGroup13 j bj b source
  · exact rootsGroup14 j bj b source
  · exact rootsGroup15 j bj b source
  · exact rootsGroup16 j bj b source
  · exact rootsGroup17 j bj b source
  · exact rootsGroup18 j bj b source
  · exact rootsGroup19 j bj b source
  · exact rootsGroup20 j bj b source
  · exact rootsGroup21 j bj b source
  · exact rootsGroup22 j bj b source
  · exact rootsGroup23 j bj b source
  · exact rootsGroup24 j bj b source
  · exact rootsGroup25 j bj b source
  · exact rootsGroup26 j bj b source
  · exact rootsGroup27 j bj b source
  · exact rootsGroup28 j bj b source
  · exact rootsGroup29 j bj b source
  · exact rootsGroup30 j bj b source
  · exact rootsGroup31 j bj b source

theorem actualRootsRestricted (g j : Nat) (r : Row) (b : Box)
    (hg : Partition.partGroups[g]? = some r) (hj : r.cuts[j]? = some b)
    (_ : ¬ SemanticRoute.Known b) : SemanticRoute.Enters reachableHybrid b :=
  rootsAll g j r b hg hj

theorem actualRoots (g j : Nat) (r : Row) (b : Box)
    (hg : Partition.partGroups[g]? = some r) (hj : r.cuts[j]? = some b)
    (unknown : ¬ SemanticRoute.Known b) : SemanticRoute.Enters hybridView.lookup b := by
  intro p w h
  rcases actualRootsRestricted g j r b hg hj unknown p w h with high | ⟨k,c,hc,hp⟩
  · exact .inl high
  · exact .inr ⟨k,c,(reachableHybrid_lookup hc).2,hp⟩

#print axioms actualRootsRestricted
end FifthStrict.CloudEntry
