import Cloud.Entry.Mixed0480
import Cloud.Entry.Mixed0481
import Cloud.Entry.Mixed0484
import Cloud.Entry.Mixed0486
import Cloud.Entry.Mixed0487
import Cloud.Entry.Mixed0489
import Cloud.Entry.Mixed0492
import Cloud.Entry.Mixed0495
import Cloud.Entry.Mixed0496
import Cloud.Entry.Mixed0497
import Cloud.Entry.Mixed0498
import Cloud.Entry.Mixed0499
import Cloud.Entry.Mixed0502
import Cloud.Entry.Mixed0504
import Cloud.Entry.Mixed0508
import Cloud.Entry.Mixed0510
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots009
import Dec03.OriginalPureRoots011
import Dec03.OriginalPureRoots017
import Dec03.OriginalPureRoots018
import Dec03.OriginalPureRoots019
import Dec03.OriginalPureRoots038
import Dec03.OriginalPureRoots080
import Dec03.OriginalPureRoots081
import Dec03.OriginalPureRoots123
import Dec03.OriginalPureRoots157
import Dec03.OriginalPureRoots282
import Dec03.OriginalPureRoots362
import Dec03.OriginalPureRoots496
import Dec03.OriginalPureRoots499
import Dec03.OriginalPureRoots520
import Dec03.OriginalPureRoots521
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup15 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*15+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0480.located Mixed0480.enters
  · exact castRoot source Mixed0481.located Mixed0481.enters
  · exact SemanticRoute.closed_root (OriginalPure482.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure483.strict b source)
  · exact castRoot source Mixed0484.located Mixed0484.enters
  · exact SemanticRoute.closed_root (OriginalPure485.strict b source)
  · exact castRoot source Mixed0486.located Mixed0486.enters
  · exact castRoot source Mixed0487.located Mixed0487.enters
  · exact SemanticRoute.closed_root (OriginalPure488.strict b source)
  · exact castRoot source Mixed0489.located Mixed0489.enters
  · exact SemanticRoute.closed_root (OriginalPure490.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure491.strict b source)
  · exact castRoot source Mixed0492.located Mixed0492.enters
  · exact SemanticRoute.closed_root (OriginalPure493.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure494.strict b source)
  · exact castRoot source Mixed0495.located Mixed0495.enters
  · exact castRoot source Mixed0496.located Mixed0496.enters
  · exact castRoot source Mixed0497.located Mixed0497.enters
  · exact castRoot source Mixed0498.located Mixed0498.enters
  · exact castRoot source Mixed0499.located Mixed0499.enters
  · exact SemanticRoute.closed_root (OriginalPure500.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure501.strict b source)
  · exact castRoot source Mixed0502.located Mixed0502.enters
  · exact SemanticRoute.closed_root (OriginalPure503.strict b source)
  · exact castRoot source Mixed0504.located Mixed0504.enters
  · exact SemanticRoute.closed_root (OriginalPure505.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure506.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure507.strict b source)
  · exact castRoot source Mixed0508.located Mixed0508.enters
  · exact SemanticRoute.closed_root (OriginalPure509.strict b source)
  · exact castRoot source Mixed0510.located Mixed0510.enters
  · exact SemanticRoute.closed_root (OriginalPure511.strict b source)
end FifthStrict.CloudEntry
