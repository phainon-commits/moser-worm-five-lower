import Cloud.Entry.Mixed0290
import Cloud.Entry.Mixed0291
import Cloud.Entry.Mixed0300
import Cloud.Entry.Mixed0302
import Cloud.Entry.Mixed0304
import Cloud.Entry.Mixed0308
import Cloud.Entry.Mixed0313
import Cloud.Entry.Mixed0314
import Cloud.Entry.Mixed0316
import Cloud.Entry.Mixed0318
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots022
import Dec03.OriginalPureRoots042
import Dec03.OriginalPureRoots045
import Dec03.OriginalPureRoots051
import Dec03.OriginalPureRoots072
import Dec03.OriginalPureRoots078
import Dec03.OriginalPureRoots087
import Dec03.OriginalPureRoots092
import Dec03.OriginalPureRoots097
import Dec03.OriginalPureRoots103
import Dec03.OriginalPureRoots155
import Dec03.OriginalPureRoots169
import Dec03.OriginalPureRoots174
import Dec03.OriginalPureRoots200
import Dec03.OriginalPureRoots295
import Dec03.OriginalPureRoots346
import Dec03.OriginalPureRoots389
import Dec03.OriginalPureRoots396
import Dec03.OriginalPureRoots457
import Dec03.OriginalPureRoots525
import Dec03.OriginalPureRoots571
import Dec03.OriginalPureRoots586
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup09 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*9+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact SemanticRoute.closed_root (OriginalPure288.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure289.strict b source)
  · exact castRoot source Mixed0290.located Mixed0290.enters
  · exact castRoot source Mixed0291.located Mixed0291.enters
  · exact SemanticRoute.closed_root (OriginalPure292.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure293.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure294.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure295.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure296.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure297.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure298.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure299.strict b source)
  · exact castRoot source Mixed0300.located Mixed0300.enters
  · exact SemanticRoute.closed_root (OriginalPure301.strict b source)
  · exact castRoot source Mixed0302.located Mixed0302.enters
  · exact SemanticRoute.closed_root (OriginalPure303.strict b source)
  · exact castRoot source Mixed0304.located Mixed0304.enters
  · exact SemanticRoute.closed_root (OriginalPure305.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure306.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure307.strict b source)
  · exact castRoot source Mixed0308.located Mixed0308.enters
  · exact SemanticRoute.closed_root (OriginalPure309.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure310.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure311.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure312.strict b source)
  · exact castRoot source Mixed0313.located Mixed0313.enters
  · exact castRoot source Mixed0314.located Mixed0314.enters
  · exact SemanticRoute.closed_root (OriginalPure315.strict b source)
  · exact castRoot source Mixed0316.located Mixed0316.enters
  · exact SemanticRoute.closed_root (OriginalPure317.strict b source)
  · exact castRoot source Mixed0318.located Mixed0318.enters
  · exact SemanticRoute.closed_root (OriginalPure319.strict b source)
end FifthStrict.CloudEntry
