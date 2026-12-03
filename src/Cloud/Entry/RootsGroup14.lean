import Cloud.Entry.Mixed0448
import Cloud.Entry.Mixed0449
import Cloud.Entry.Mixed0451
import Cloud.Entry.Mixed0455
import Cloud.Entry.Mixed0458
import Cloud.Entry.Mixed0459
import Cloud.Entry.Mixed0460
import Cloud.Entry.Mixed0461
import Cloud.Entry.Mixed0462
import Cloud.Entry.Mixed0464
import Cloud.Entry.Mixed0465
import Cloud.Entry.Mixed0466
import Cloud.Entry.Mixed0467
import Cloud.Entry.Mixed0474
import Cloud.Entry.Mixed0476
import Cloud.Entry.Mixed0478
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots002
import Dec03.OriginalPureRoots005
import Dec03.OriginalPureRoots007
import Dec03.OriginalPureRoots009
import Dec03.OriginalPureRoots027
import Dec03.OriginalPureRoots037
import Dec03.OriginalPureRoots079
import Dec03.OriginalPureRoots142
import Dec03.OriginalPureRoots156
import Dec03.OriginalPureRoots177
import Dec03.OriginalPureRoots195
import Dec03.OriginalPureRoots226
import Dec03.OriginalPureRoots232
import Dec03.OriginalPureRoots239
import Dec03.OriginalPureRoots240
import Dec03.OriginalPureRoots419
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup14 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*14+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0448.located Mixed0448.enters
  · exact castRoot source Mixed0449.located Mixed0449.enters
  · exact SemanticRoute.closed_root (OriginalPure450.strict b source)
  · exact castRoot source Mixed0451.located Mixed0451.enters
  · exact SemanticRoute.closed_root (OriginalPure452.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure453.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure454.strict b source)
  · exact castRoot source Mixed0455.located Mixed0455.enters
  · exact SemanticRoute.closed_root (OriginalPure456.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure457.strict b source)
  · exact castRoot source Mixed0458.located Mixed0458.enters
  · exact castRoot source Mixed0459.located Mixed0459.enters
  · exact castRoot source Mixed0460.located Mixed0460.enters
  · exact castRoot source Mixed0461.located Mixed0461.enters
  · exact castRoot source Mixed0462.located Mixed0462.enters
  · exact SemanticRoute.closed_root (OriginalPure463.strict b source)
  · exact castRoot source Mixed0464.located Mixed0464.enters
  · exact castRoot source Mixed0465.located Mixed0465.enters
  · exact castRoot source Mixed0466.located Mixed0466.enters
  · exact castRoot source Mixed0467.located Mixed0467.enters
  · exact SemanticRoute.closed_root (OriginalPure468.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure469.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure470.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure471.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure472.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure473.strict b source)
  · exact castRoot source Mixed0474.located Mixed0474.enters
  · exact SemanticRoute.closed_root (OriginalPure475.strict b source)
  · exact castRoot source Mixed0476.located Mixed0476.enters
  · exact SemanticRoute.closed_root (OriginalPure477.strict b source)
  · exact castRoot source Mixed0478.located Mixed0478.enters
  · exact SemanticRoute.closed_root (OriginalPure479.strict b source)
end FifthStrict.CloudEntry
