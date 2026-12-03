import Cloud.Entry.Mixed0320
import Cloud.Entry.Mixed0321
import Cloud.Entry.Mixed0322
import Cloud.Entry.Mixed0324
import Cloud.Entry.Mixed0332
import Cloud.Entry.Mixed0334
import Cloud.Entry.Mixed0336
import Cloud.Entry.Mixed0337
import Cloud.Entry.Mixed0339
import Cloud.Entry.Mixed0345
import Cloud.Entry.Mixed0346
import Cloud.Entry.Mixed0348
import Cloud.Entry.Mixed0350
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots000
import Dec03.OriginalPureRoots004
import Dec03.OriginalPureRoots015
import Dec03.OriginalPureRoots025
import Dec03.OriginalPureRoots034
import Dec03.OriginalPureRoots035
import Dec03.OriginalPureRoots064
import Dec03.OriginalPureRoots073
import Dec03.OriginalPureRoots098
import Dec03.OriginalPureRoots135
import Dec03.OriginalPureRoots175
import Dec03.OriginalPureRoots183
import Dec03.OriginalPureRoots225
import Dec03.OriginalPureRoots235
import Dec03.OriginalPureRoots251
import Dec03.OriginalPureRoots290
import Dec03.OriginalPureRoots413
import Dec03.OriginalPureRoots478
import Dec03.OriginalPureRoots573
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup10 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*10+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0320.located Mixed0320.enters
  · exact castRoot source Mixed0321.located Mixed0321.enters
  · exact castRoot source Mixed0322.located Mixed0322.enters
  · exact SemanticRoute.closed_root (OriginalPure323.strict b source)
  · exact castRoot source Mixed0324.located Mixed0324.enters
  · exact SemanticRoute.closed_root (OriginalPure325.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure326.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure327.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure328.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure329.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure330.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure331.strict b source)
  · exact castRoot source Mixed0332.located Mixed0332.enters
  · exact SemanticRoute.closed_root (OriginalPure333.strict b source)
  · exact castRoot source Mixed0334.located Mixed0334.enters
  · exact SemanticRoute.closed_root (OriginalPure335.strict b source)
  · exact castRoot source Mixed0336.located Mixed0336.enters
  · exact castRoot source Mixed0337.located Mixed0337.enters
  · exact SemanticRoute.closed_root (OriginalPure338.strict b source)
  · exact castRoot source Mixed0339.located Mixed0339.enters
  · exact SemanticRoute.closed_root (OriginalPure340.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure341.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure342.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure343.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure344.strict b source)
  · exact castRoot source Mixed0345.located Mixed0345.enters
  · exact castRoot source Mixed0346.located Mixed0346.enters
  · exact SemanticRoute.closed_root (OriginalPure347.strict b source)
  · exact castRoot source Mixed0348.located Mixed0348.enters
  · exact SemanticRoute.closed_root (OriginalPure349.strict b source)
  · exact castRoot source Mixed0350.located Mixed0350.enters
  · exact SemanticRoute.closed_root (OriginalPure351.strict b source)
end FifthStrict.CloudEntry
