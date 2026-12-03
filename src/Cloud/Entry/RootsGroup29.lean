import Cloud.Entry.Mixed0928
import Cloud.Entry.Mixed0929
import Cloud.Entry.Mixed0930
import Cloud.Entry.Mixed0937
import Cloud.Entry.Mixed0942
import Cloud.Entry.Mixed0944
import Cloud.Entry.Mixed0946
import Cloud.Entry.Mixed0948
import Cloud.Entry.Mixed0952
import Cloud.Entry.Mixed0957
import Cloud.Entry.Mixed0958
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots024
import Dec03.OriginalPureRoots033
import Dec03.OriginalPureRoots082
import Dec03.OriginalPureRoots108
import Dec03.OriginalPureRoots109
import Dec03.OriginalPureRoots137
import Dec03.OriginalPureRoots152
import Dec03.OriginalPureRoots165
import Dec03.OriginalPureRoots191
import Dec03.OriginalPureRoots199
import Dec03.OriginalPureRoots266
import Dec03.OriginalPureRoots273
import Dec03.OriginalPureRoots274
import Dec03.OriginalPureRoots287
import Dec03.OriginalPureRoots288
import Dec03.OriginalPureRoots294
import Dec03.OriginalPureRoots322
import Dec03.OriginalPureRoots356
import Dec03.OriginalPureRoots358
import Dec03.OriginalPureRoots432
import Dec03.OriginalPureRoots463
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup29 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*29+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0928.located Mixed0928.enters
  · exact castRoot source Mixed0929.located Mixed0929.enters
  · exact castRoot source Mixed0930.located Mixed0930.enters
  · exact SemanticRoute.closed_root (OriginalPure931.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure932.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure933.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure934.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure935.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure936.strict b source)
  · exact castRoot source Mixed0937.located Mixed0937.enters
  · exact SemanticRoute.closed_root (OriginalPure938.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure939.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure940.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure941.strict b source)
  · exact castRoot source Mixed0942.located Mixed0942.enters
  · exact SemanticRoute.closed_root (OriginalPure943.strict b source)
  · exact castRoot source Mixed0944.located Mixed0944.enters
  · exact SemanticRoute.closed_root (OriginalPure945.strict b source)
  · exact castRoot source Mixed0946.located Mixed0946.enters
  · exact SemanticRoute.closed_root (OriginalPure947.strict b source)
  · exact castRoot source Mixed0948.located Mixed0948.enters
  · exact SemanticRoute.closed_root (OriginalPure949.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure950.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure951.strict b source)
  · exact castRoot source Mixed0952.located Mixed0952.enters
  · exact SemanticRoute.closed_root (OriginalPure953.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure954.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure955.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure956.strict b source)
  · exact castRoot source Mixed0957.located Mixed0957.enters
  · exact castRoot source Mixed0958.located Mixed0958.enters
  · exact SemanticRoute.closed_root (OriginalPure959.strict b source)
end FifthStrict.CloudEntry
