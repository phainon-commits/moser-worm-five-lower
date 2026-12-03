import Cloud.Entry.Mixed0544
import Cloud.Entry.Mixed0545
import Cloud.Entry.Mixed0547
import Cloud.Entry.Mixed0550
import Cloud.Entry.Mixed0551
import Cloud.Entry.Mixed0554
import Cloud.Entry.Mixed0556
import Cloud.Entry.Mixed0557
import Cloud.Entry.Mixed0561
import Cloud.Entry.Mixed0562
import Cloud.Entry.Mixed0563
import Cloud.Entry.Mixed0564
import Cloud.Entry.Mixed0565
import Cloud.Entry.Mixed0571
import Cloud.Entry.Mixed0572
import Cloud.Entry.Mixed0573
import Cloud.Entry.Mixed0574
import Cloud.Entry.Mixed0575
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots065
import Dec03.OriginalPureRoots066
import Dec03.OriginalPureRoots162
import Dec03.OriginalPureRoots221
import Dec03.OriginalPureRoots222
import Dec03.OriginalPureRoots241
import Dec03.OriginalPureRoots271
import Dec03.OriginalPureRoots312
import Dec03.OriginalPureRoots336
import Dec03.OriginalPureRoots340
import Dec03.OriginalPureRoots352
import Dec03.OriginalPureRoots369
import Dec03.OriginalPureRoots477
import Dec03.OriginalPureRoots550
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup17 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*17+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0544.located Mixed0544.enters
  · exact castRoot source Mixed0545.located Mixed0545.enters
  · exact SemanticRoute.closed_root (OriginalPure546.strict b source)
  · exact castRoot source Mixed0547.located Mixed0547.enters
  · exact SemanticRoute.closed_root (OriginalPure548.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure549.strict b source)
  · exact castRoot source Mixed0550.located Mixed0550.enters
  · exact castRoot source Mixed0551.located Mixed0551.enters
  · exact SemanticRoute.closed_root (OriginalPure552.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure553.strict b source)
  · exact castRoot source Mixed0554.located Mixed0554.enters
  · exact SemanticRoute.closed_root (OriginalPure555.strict b source)
  · exact castRoot source Mixed0556.located Mixed0556.enters
  · exact castRoot source Mixed0557.located Mixed0557.enters
  · exact SemanticRoute.closed_root (OriginalPure558.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure559.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure560.strict b source)
  · exact castRoot source Mixed0561.located Mixed0561.enters
  · exact castRoot source Mixed0562.located Mixed0562.enters
  · exact castRoot source Mixed0563.located Mixed0563.enters
  · exact castRoot source Mixed0564.located Mixed0564.enters
  · exact castRoot source Mixed0565.located Mixed0565.enters
  · exact SemanticRoute.closed_root (OriginalPure566.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure567.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure568.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure569.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure570.strict b source)
  · exact castRoot source Mixed0571.located Mixed0571.enters
  · exact castRoot source Mixed0572.located Mixed0572.enters
  · exact castRoot source Mixed0573.located Mixed0573.enters
  · exact castRoot source Mixed0574.located Mixed0574.enters
  · exact castRoot source Mixed0575.located Mixed0575.enters
end FifthStrict.CloudEntry
