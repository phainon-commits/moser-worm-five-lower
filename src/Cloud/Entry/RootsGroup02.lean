import Cloud.Entry.Mixed0064
import Cloud.Entry.Mixed0065
import Cloud.Entry.Mixed0066
import Cloud.Entry.Mixed0067
import Cloud.Entry.Mixed0068
import Cloud.Entry.Mixed0075
import Cloud.Entry.Mixed0077
import Cloud.Entry.Mixed0078
import Cloud.Entry.Mixed0079
import Cloud.Entry.Mixed0080
import Cloud.Entry.Mixed0081
import Cloud.Entry.Mixed0082
import Cloud.Entry.Mixed0083
import Cloud.Entry.Mixed0085
import Cloud.Entry.Mixed0087
import Cloud.Entry.Mixed0089
import Cloud.Entry.Mixed0093
import Cloud.Entry.Mixed0094
import Cloud.Entry.Mixed0095
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots014
import Dec03.OriginalPureRoots015
import Dec03.OriginalPureRoots044
import Dec03.OriginalPureRoots086
import Dec03.OriginalPureRoots111
import Dec03.OriginalPureRoots121
import Dec03.OriginalPureRoots134
import Dec03.OriginalPureRoots153
import Dec03.OriginalPureRoots154
import Dec03.OriginalPureRoots159
import Dec03.OriginalPureRoots205
import Dec03.OriginalPureRoots334
import Dec03.OriginalPureRoots430
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup02 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*2+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0064.located Mixed0064.enters
  · exact castRoot source Mixed0065.located Mixed0065.enters
  · exact castRoot source Mixed0066.located Mixed0066.enters
  · exact castRoot source Mixed0067.located Mixed0067.enters
  · exact castRoot source Mixed0068.located Mixed0068.enters
  · exact SemanticRoute.closed_root (OriginalPure69.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure70.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure71.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure72.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure73.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure74.strict b source)
  · exact castRoot source Mixed0075.located Mixed0075.enters
  · exact SemanticRoute.closed_root (OriginalPure76.strict b source)
  · exact castRoot source Mixed0077.located Mixed0077.enters
  · exact castRoot source Mixed0078.located Mixed0078.enters
  · exact castRoot source Mixed0079.located Mixed0079.enters
  · exact castRoot source Mixed0080.located Mixed0080.enters
  · exact castRoot source Mixed0081.located Mixed0081.enters
  · exact castRoot source Mixed0082.located Mixed0082.enters
  · exact castRoot source Mixed0083.located Mixed0083.enters
  · exact SemanticRoute.closed_root (OriginalPure84.strict b source)
  · exact castRoot source Mixed0085.located Mixed0085.enters
  · exact SemanticRoute.closed_root (OriginalPure86.strict b source)
  · exact castRoot source Mixed0087.located Mixed0087.enters
  · exact SemanticRoute.closed_root (OriginalPure88.strict b source)
  · exact castRoot source Mixed0089.located Mixed0089.enters
  · exact SemanticRoute.closed_root (OriginalPure90.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure91.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure92.strict b source)
  · exact castRoot source Mixed0093.located Mixed0093.enters
  · exact castRoot source Mixed0094.located Mixed0094.enters
  · exact castRoot source Mixed0095.located Mixed0095.enters
end FifthStrict.CloudEntry
