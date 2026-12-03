import Cloud.Entry.Mixed0097
import Cloud.Entry.Mixed0099
import Cloud.Entry.Mixed0100
import Cloud.Entry.Mixed0102
import Cloud.Entry.Mixed0109
import Cloud.Entry.Mixed0111
import Cloud.Entry.Mixed0112
import Cloud.Entry.Mixed0113
import Cloud.Entry.Mixed0114
import Cloud.Entry.Mixed0115
import Cloud.Entry.Mixed0116
import Cloud.Entry.Mixed0117
import Cloud.Entry.Mixed0122
import Cloud.Entry.Mixed0125
import Cloud.Entry.Mixed0127
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots004
import Dec03.OriginalPureRoots049
import Dec03.OriginalPureRoots056
import Dec03.OriginalPureRoots057
import Dec03.OriginalPureRoots069
import Dec03.OriginalPureRoots096
import Dec03.OriginalPureRoots140
import Dec03.OriginalPureRoots185
import Dec03.OriginalPureRoots192
import Dec03.OriginalPureRoots223
import Dec03.OriginalPureRoots250
import Dec03.OriginalPureRoots269
import Dec03.OriginalPureRoots280
import Dec03.OriginalPureRoots289
import Dec03.OriginalPureRoots323
import Dec03.OriginalPureRoots366
import Dec03.OriginalPureRoots514
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup03 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*3+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact SemanticRoute.closed_root (OriginalPure96.strict b source)
  · exact castRoot source Mixed0097.located Mixed0097.enters
  · exact SemanticRoute.closed_root (OriginalPure98.strict b source)
  · exact castRoot source Mixed0099.located Mixed0099.enters
  · exact castRoot source Mixed0100.located Mixed0100.enters
  · exact SemanticRoute.closed_root (OriginalPure101.strict b source)
  · exact castRoot source Mixed0102.located Mixed0102.enters
  · exact SemanticRoute.closed_root (OriginalPure103.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure104.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure105.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure106.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure107.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure108.strict b source)
  · exact castRoot source Mixed0109.located Mixed0109.enters
  · exact SemanticRoute.closed_root (OriginalPure110.strict b source)
  · exact castRoot source Mixed0111.located Mixed0111.enters
  · exact castRoot source Mixed0112.located Mixed0112.enters
  · exact castRoot source Mixed0113.located Mixed0113.enters
  · exact castRoot source Mixed0114.located Mixed0114.enters
  · exact castRoot source Mixed0115.located Mixed0115.enters
  · exact castRoot source Mixed0116.located Mixed0116.enters
  · exact castRoot source Mixed0117.located Mixed0117.enters
  · exact SemanticRoute.closed_root (OriginalPure118.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure119.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure120.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure121.strict b source)
  · exact castRoot source Mixed0122.located Mixed0122.enters
  · exact SemanticRoute.closed_root (OriginalPure123.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure124.strict b source)
  · exact castRoot source Mixed0125.located Mixed0125.enters
  · exact SemanticRoute.closed_root (OriginalPure126.strict b source)
  · exact castRoot source Mixed0127.located Mixed0127.enters
end FifthStrict.CloudEntry
