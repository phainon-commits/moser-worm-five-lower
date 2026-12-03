import Cloud.Entry.Mixed0992
import Cloud.Entry.Mixed0994
import Cloud.Entry.Mixed0996
import Cloud.Entry.Mixed1000
import Cloud.Entry.Mixed1004
import Cloud.Entry.Mixed1006
import Cloud.Entry.Mixed1008
import Cloud.Entry.Mixed1012
import Cloud.Entry.Mixed1014
import Cloud.Entry.Mixed1016
import Cloud.Entry.Mixed1020
import Cloud.Entry.Mixed1022
import Cloud.Entry.Mixed1023
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots002
import Dec03.OriginalPureRoots003
import Dec03.OriginalPureRoots007
import Dec03.OriginalPureRoots008
import Dec03.OriginalPureRoots047
import Dec03.OriginalPureRoots048
import Dec03.OriginalPureRoots068
import Dec03.OriginalPureRoots110
import Dec03.OriginalPureRoots125
import Dec03.OriginalPureRoots126
import Dec03.OriginalPureRoots181
import Dec03.OriginalPureRoots234
import Dec03.OriginalPureRoots275
import Dec03.OriginalPureRoots284
import Dec03.OriginalPureRoots349
import Dec03.OriginalPureRoots384
import Dec03.OriginalPureRoots497
import Dec03.OriginalPureRoots522
import Dec03.OriginalPureRoots563
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup31 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*31+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0992.located Mixed0992.enters
  · exact SemanticRoute.closed_root (OriginalPure993.strict b source)
  · exact castRoot source Mixed0994.located Mixed0994.enters
  · exact SemanticRoute.closed_root (OriginalPure995.strict b source)
  · exact castRoot source Mixed0996.located Mixed0996.enters
  · exact SemanticRoute.closed_root (OriginalPure997.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure998.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure999.strict b source)
  · exact castRoot source Mixed1000.located Mixed1000.enters
  · exact SemanticRoute.closed_root (OriginalPure1001.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure1002.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure1003.strict b source)
  · exact castRoot source Mixed1004.located Mixed1004.enters
  · exact SemanticRoute.closed_root (OriginalPure1005.strict b source)
  · exact castRoot source Mixed1006.located Mixed1006.enters
  · exact SemanticRoute.closed_root (OriginalPure1007.strict b source)
  · exact castRoot source Mixed1008.located Mixed1008.enters
  · exact SemanticRoute.closed_root (OriginalPure1009.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure1010.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure1011.strict b source)
  · exact castRoot source Mixed1012.located Mixed1012.enters
  · exact SemanticRoute.closed_root (OriginalPure1013.strict b source)
  · exact castRoot source Mixed1014.located Mixed1014.enters
  · exact SemanticRoute.closed_root (OriginalPure1015.strict b source)
  · exact castRoot source Mixed1016.located Mixed1016.enters
  · exact SemanticRoute.closed_root (OriginalPure1017.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure1018.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure1019.strict b source)
  · exact castRoot source Mixed1020.located Mixed1020.enters
  · exact SemanticRoute.closed_root (OriginalPure1021.strict b source)
  · exact castRoot source Mixed1022.located Mixed1022.enters
  · exact castRoot source Mixed1023.located Mixed1023.enters
end FifthStrict.CloudEntry
