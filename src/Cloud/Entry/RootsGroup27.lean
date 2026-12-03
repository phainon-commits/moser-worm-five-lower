import Cloud.Entry.Mixed0864
import Cloud.Entry.Mixed0866
import Cloud.Entry.Mixed0870
import Cloud.Entry.Mixed0874
import Cloud.Entry.Mixed0876
import Cloud.Entry.Mixed0878
import Cloud.Entry.Mixed0880
import Cloud.Entry.Mixed0882
import Cloud.Entry.Mixed0884
import Cloud.Entry.Mixed0886
import Cloud.Entry.Mixed0888
import Cloud.Entry.Mixed0890
import Cloud.Entry.Mixed0892
import Cloud.Entry.Mixed0894
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots003
import Dec03.OriginalPureRoots006
import Dec03.OriginalPureRoots011
import Dec03.OriginalPureRoots040
import Dec03.OriginalPureRoots046
import Dec03.OriginalPureRoots053
import Dec03.OriginalPureRoots054
import Dec03.OriginalPureRoots063
import Dec03.OriginalPureRoots076
import Dec03.OriginalPureRoots077
import Dec03.OriginalPureRoots095
import Dec03.OriginalPureRoots102
import Dec03.OriginalPureRoots119
import Dec03.OriginalPureRoots320
import Dec03.OriginalPureRoots375
import Dec03.OriginalPureRoots382
import Dec03.OriginalPureRoots427
import Dec03.OriginalPureRoots437
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup27 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*27+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0864.located Mixed0864.enters
  · exact SemanticRoute.closed_root (OriginalPure865.strict b source)
  · exact castRoot source Mixed0866.located Mixed0866.enters
  · exact SemanticRoute.closed_root (OriginalPure867.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure868.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure869.strict b source)
  · exact castRoot source Mixed0870.located Mixed0870.enters
  · exact SemanticRoute.closed_root (OriginalPure871.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure872.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure873.strict b source)
  · exact castRoot source Mixed0874.located Mixed0874.enters
  · exact SemanticRoute.closed_root (OriginalPure875.strict b source)
  · exact castRoot source Mixed0876.located Mixed0876.enters
  · exact SemanticRoute.closed_root (OriginalPure877.strict b source)
  · exact castRoot source Mixed0878.located Mixed0878.enters
  · exact SemanticRoute.closed_root (OriginalPure879.strict b source)
  · exact castRoot source Mixed0880.located Mixed0880.enters
  · exact SemanticRoute.closed_root (OriginalPure881.strict b source)
  · exact castRoot source Mixed0882.located Mixed0882.enters
  · exact SemanticRoute.closed_root (OriginalPure883.strict b source)
  · exact castRoot source Mixed0884.located Mixed0884.enters
  · exact SemanticRoute.closed_root (OriginalPure885.strict b source)
  · exact castRoot source Mixed0886.located Mixed0886.enters
  · exact SemanticRoute.closed_root (OriginalPure887.strict b source)
  · exact castRoot source Mixed0888.located Mixed0888.enters
  · exact SemanticRoute.closed_root (OriginalPure889.strict b source)
  · exact castRoot source Mixed0890.located Mixed0890.enters
  · exact SemanticRoute.closed_root (OriginalPure891.strict b source)
  · exact castRoot source Mixed0892.located Mixed0892.enters
  · exact SemanticRoute.closed_root (OriginalPure893.strict b source)
  · exact castRoot source Mixed0894.located Mixed0894.enters
  · exact SemanticRoute.closed_root (OriginalPure895.strict b source)
end FifthStrict.CloudEntry
