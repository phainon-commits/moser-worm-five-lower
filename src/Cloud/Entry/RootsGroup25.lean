import Cloud.Entry.Mixed0800
import Cloud.Entry.Mixed0803
import Cloud.Entry.Mixed0805
import Cloud.Entry.Mixed0812
import Cloud.Entry.Mixed0815
import Cloud.Entry.Mixed0816
import Cloud.Entry.Mixed0818
import Cloud.Entry.Mixed0820
import Cloud.Entry.Mixed0829
import Cloud.Entry.Mixed0830
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots012
import Dec03.OriginalPureRoots018
import Dec03.OriginalPureRoots067
import Dec03.OriginalPureRoots101
import Dec03.OriginalPureRoots107
import Dec03.OriginalPureRoots118
import Dec03.OriginalPureRoots129
import Dec03.OriginalPureRoots178
import Dec03.OriginalPureRoots179
import Dec03.OriginalPureRoots190
import Dec03.OriginalPureRoots202
import Dec03.OriginalPureRoots217
import Dec03.OriginalPureRoots246
import Dec03.OriginalPureRoots305
import Dec03.OriginalPureRoots319
import Dec03.OriginalPureRoots330
import Dec03.OriginalPureRoots381
import Dec03.OriginalPureRoots391
import Dec03.OriginalPureRoots500
import Dec03.OriginalPureRoots511
import Dec03.OriginalPureRoots540
import Dec03.OriginalPureRoots542
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup25 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*25+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0800.located Mixed0800.enters
  · exact SemanticRoute.closed_root (OriginalPure801.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure802.strict b source)
  · exact castRoot source Mixed0803.located Mixed0803.enters
  · exact SemanticRoute.closed_root (OriginalPure804.strict b source)
  · exact castRoot source Mixed0805.located Mixed0805.enters
  · exact SemanticRoute.closed_root (OriginalPure806.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure807.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure808.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure809.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure810.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure811.strict b source)
  · exact castRoot source Mixed0812.located Mixed0812.enters
  · exact SemanticRoute.closed_root (OriginalPure813.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure814.strict b source)
  · exact castRoot source Mixed0815.located Mixed0815.enters
  · exact castRoot source Mixed0816.located Mixed0816.enters
  · exact SemanticRoute.closed_root (OriginalPure817.strict b source)
  · exact castRoot source Mixed0818.located Mixed0818.enters
  · exact SemanticRoute.closed_root (OriginalPure819.strict b source)
  · exact castRoot source Mixed0820.located Mixed0820.enters
  · exact SemanticRoute.closed_root (OriginalPure821.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure822.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure823.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure824.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure825.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure826.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure827.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure828.strict b source)
  · exact castRoot source Mixed0829.located Mixed0829.enters
  · exact castRoot source Mixed0830.located Mixed0830.enters
  · exact SemanticRoute.closed_root (OriginalPure831.strict b source)
end FifthStrict.CloudEntry
