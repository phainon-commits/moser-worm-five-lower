import Cloud.Entry.Mixed0416
import Cloud.Entry.Mixed0418
import Cloud.Entry.Mixed0419
import Cloud.Entry.Mixed0422
import Cloud.Entry.Mixed0423
import Cloud.Entry.Mixed0428
import Cloud.Entry.Mixed0431
import Cloud.Entry.Mixed0440
import Cloud.Entry.Mixed0441
import Cloud.Entry.Mixed0444
import Cloud.Entry.Mixed0445
import Cloud.Entry.Mixed0446
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots010
import Dec03.OriginalPureRoots013
import Dec03.OriginalPureRoots036
import Dec03.OriginalPureRoots058
import Dec03.OriginalPureRoots070
import Dec03.OriginalPureRoots112
import Dec03.OriginalPureRoots141
import Dec03.OriginalPureRoots188
import Dec03.OriginalPureRoots258
import Dec03.OriginalPureRoots265
import Dec03.OriginalPureRoots286
import Dec03.OriginalPureRoots310
import Dec03.OriginalPureRoots328
import Dec03.OriginalPureRoots343
import Dec03.OriginalPureRoots361
import Dec03.OriginalPureRoots387
import Dec03.OriginalPureRoots459
import Dec03.OriginalPureRoots555
import Dec03.OriginalPureRoots567
import Dec03.OriginalPureRoots580
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup13 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*13+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0416.located Mixed0416.enters
  · exact SemanticRoute.closed_root (OriginalPure417.strict b source)
  · exact castRoot source Mixed0418.located Mixed0418.enters
  · exact castRoot source Mixed0419.located Mixed0419.enters
  · exact SemanticRoute.closed_root (OriginalPure420.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure421.strict b source)
  · exact castRoot source Mixed0422.located Mixed0422.enters
  · exact castRoot source Mixed0423.located Mixed0423.enters
  · exact SemanticRoute.closed_root (OriginalPure424.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure425.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure426.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure427.strict b source)
  · exact castRoot source Mixed0428.located Mixed0428.enters
  · exact SemanticRoute.closed_root (OriginalPure429.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure430.strict b source)
  · exact castRoot source Mixed0431.located Mixed0431.enters
  · exact SemanticRoute.closed_root (OriginalPure432.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure433.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure434.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure435.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure436.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure437.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure438.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure439.strict b source)
  · exact castRoot source Mixed0440.located Mixed0440.enters
  · exact castRoot source Mixed0441.located Mixed0441.enters
  · exact SemanticRoute.closed_root (OriginalPure442.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure443.strict b source)
  · exact castRoot source Mixed0444.located Mixed0444.enters
  · exact castRoot source Mixed0445.located Mixed0445.enters
  · exact castRoot source Mixed0446.located Mixed0446.enters
  · exact SemanticRoute.closed_root (OriginalPure447.strict b source)
end FifthStrict.CloudEntry
