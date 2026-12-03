import Cloud.Entry.Mixed0225
import Cloud.Entry.Mixed0227
import Cloud.Entry.Mixed0229
import Cloud.Entry.Mixed0231
import Cloud.Entry.Mixed0233
import Cloud.Entry.Mixed0235
import Cloud.Entry.Mixed0237
import Cloud.Entry.Mixed0239
import Cloud.Entry.Mixed0241
import Cloud.Entry.Mixed0243
import Cloud.Entry.Mixed0247
import Cloud.Entry.Mixed0249
import Cloud.Entry.Mixed0253
import Cloud.Entry.Mixed0255
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots193
import Dec03.OriginalPureRoots386
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup07 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*7+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact SemanticRoute.closed_root (AngleRoots.whole 224 (by decide +kernel) b source)
  · exact castRoot source Mixed0225.located Mixed0225.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 226 (by decide +kernel) b source)
  · exact castRoot source Mixed0227.located Mixed0227.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 228 (by decide +kernel) b source)
  · exact castRoot source Mixed0229.located Mixed0229.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 230 (by decide +kernel) b source)
  · exact castRoot source Mixed0231.located Mixed0231.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 232 (by decide +kernel) b source)
  · exact castRoot source Mixed0233.located Mixed0233.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 234 (by decide +kernel) b source)
  · exact castRoot source Mixed0235.located Mixed0235.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 236 (by decide +kernel) b source)
  · exact castRoot source Mixed0237.located Mixed0237.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 238 (by decide +kernel) b source)
  · exact castRoot source Mixed0239.located Mixed0239.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 240 (by decide +kernel) b source)
  · exact castRoot source Mixed0241.located Mixed0241.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 242 (by decide +kernel) b source)
  · exact castRoot source Mixed0243.located Mixed0243.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 244 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure245.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 246 (by decide +kernel) b source)
  · exact castRoot source Mixed0247.located Mixed0247.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 248 (by decide +kernel) b source)
  · exact castRoot source Mixed0249.located Mixed0249.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 250 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure251.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 252 (by decide +kernel) b source)
  · exact castRoot source Mixed0253.located Mixed0253.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 254 (by decide +kernel) b source)
  · exact castRoot source Mixed0255.located Mixed0255.enters
end FifthStrict.CloudEntry
