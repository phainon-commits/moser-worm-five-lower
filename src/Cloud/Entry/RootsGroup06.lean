import Cloud.Entry.Mixed0193
import Cloud.Entry.Mixed0195
import Cloud.Entry.Mixed0197
import Cloud.Entry.Mixed0201
import Cloud.Entry.Mixed0205
import Cloud.Entry.Mixed0207
import Cloud.Entry.Mixed0209
import Cloud.Entry.Mixed0211
import Cloud.Entry.Mixed0213
import Cloud.Entry.Mixed0217
import Cloud.Entry.Mixed0223
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots031
import Dec03.OriginalPureRoots285
import Dec03.OriginalPureRoots372
import Dec03.OriginalPureRoots408
import Dec03.OriginalPureRoots417
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup06 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*6+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact SemanticRoute.closed_root (AngleRoots.whole 192 (by decide +kernel) b source)
  · exact castRoot source Mixed0193.located Mixed0193.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 194 (by decide +kernel) b source)
  · exact castRoot source Mixed0195.located Mixed0195.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 196 (by decide +kernel) b source)
  · exact castRoot source Mixed0197.located Mixed0197.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 198 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure199.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 200 (by decide +kernel) b source)
  · exact castRoot source Mixed0201.located Mixed0201.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 202 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure203.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 204 (by decide +kernel) b source)
  · exact castRoot source Mixed0205.located Mixed0205.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 206 (by decide +kernel) b source)
  · exact castRoot source Mixed0207.located Mixed0207.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 208 (by decide +kernel) b source)
  · exact castRoot source Mixed0209.located Mixed0209.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 210 (by decide +kernel) b source)
  · exact castRoot source Mixed0211.located Mixed0211.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 212 (by decide +kernel) b source)
  · exact castRoot source Mixed0213.located Mixed0213.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 214 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure215.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 216 (by decide +kernel) b source)
  · exact castRoot source Mixed0217.located Mixed0217.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 218 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure219.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 220 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure221.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 222 (by decide +kernel) b source)
  · exact castRoot source Mixed0223.located Mixed0223.enters
end FifthStrict.CloudEntry
