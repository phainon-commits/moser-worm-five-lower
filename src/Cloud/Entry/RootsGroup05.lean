import Cloud.Entry.Mixed0161
import Cloud.Entry.Mixed0165
import Cloud.Entry.Mixed0167
import Cloud.Entry.Mixed0173
import Cloud.Entry.Mixed0179
import Cloud.Entry.Mixed0183
import Cloud.Entry.Mixed0191
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots220
import Dec03.OriginalPureRoots335
import Dec03.OriginalPureRoots344
import Dec03.OriginalPureRoots350
import Dec03.OriginalPureRoots434
import Dec03.OriginalPureRoots483
import Dec03.OriginalPureRoots498
import Dec03.OriginalPureRoots533
import Dec03.OriginalPureRoots564
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup05 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*5+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact SemanticRoute.closed_root (AngleRoots.whole 160 (by decide +kernel) b source)
  · exact castRoot source Mixed0161.located Mixed0161.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 162 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure163.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 164 (by decide +kernel) b source)
  · exact castRoot source Mixed0165.located Mixed0165.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 166 (by decide +kernel) b source)
  · exact castRoot source Mixed0167.located Mixed0167.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 168 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure169.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 170 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure171.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 172 (by decide +kernel) b source)
  · exact castRoot source Mixed0173.located Mixed0173.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 174 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure175.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 176 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure177.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 178 (by decide +kernel) b source)
  · exact castRoot source Mixed0179.located Mixed0179.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 180 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure181.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 182 (by decide +kernel) b source)
  · exact castRoot source Mixed0183.located Mixed0183.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 184 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure185.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 186 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure187.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 188 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure189.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 190 (by decide +kernel) b source)
  · exact castRoot source Mixed0191.located Mixed0191.enters
end FifthStrict.CloudEntry
