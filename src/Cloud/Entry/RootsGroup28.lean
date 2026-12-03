import Cloud.Entry.Mixed0896
import Cloud.Entry.Mixed0898
import Cloud.Entry.Mixed0901
import Cloud.Entry.Mixed0903
import Cloud.Entry.Mixed0904
import Cloud.Entry.Mixed0906
import Cloud.Entry.Mixed0908
import Cloud.Entry.Mixed0909
import Cloud.Entry.Mixed0910
import Cloud.Entry.Mixed0911
import Cloud.Entry.Mixed0912
import Cloud.Entry.Mixed0914
import Cloud.Entry.Mixed0915
import Cloud.Entry.Mixed0916
import Cloud.Entry.Mixed0918
import Cloud.Entry.Mixed0919
import Cloud.Entry.Mixed0920
import Cloud.Entry.Mixed0922
import Cloud.Entry.Mixed0923
import Cloud.Entry.Mixed0926
import Cloud.Entry.Mixed0927
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots050
import Dec03.OriginalPureRoots132
import Dec03.OriginalPureRoots213
import Dec03.OriginalPureRoots218
import Dec03.OriginalPureRoots308
import Dec03.OriginalPureRoots321
import Dec03.OriginalPureRoots357
import Dec03.OriginalPureRoots410
import Dec03.OriginalPureRoots414
import Dec03.OriginalPureRoots425
import Dec03.OriginalPureRoots494
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup28 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*28+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0896.located Mixed0896.enters
  · exact SemanticRoute.closed_root (OriginalPure897.strict b source)
  · exact castRoot source Mixed0898.located Mixed0898.enters
  · exact SemanticRoute.closed_root (OriginalPure899.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure900.strict b source)
  · exact castRoot source Mixed0901.located Mixed0901.enters
  · exact SemanticRoute.closed_root (OriginalPure902.strict b source)
  · exact castRoot source Mixed0903.located Mixed0903.enters
  · exact castRoot source Mixed0904.located Mixed0904.enters
  · exact SemanticRoute.closed_root (OriginalPure905.strict b source)
  · exact castRoot source Mixed0906.located Mixed0906.enters
  · exact SemanticRoute.closed_root (OriginalPure907.strict b source)
  · exact castRoot source Mixed0908.located Mixed0908.enters
  · exact castRoot source Mixed0909.located Mixed0909.enters
  · exact castRoot source Mixed0910.located Mixed0910.enters
  · exact castRoot source Mixed0911.located Mixed0911.enters
  · exact castRoot source Mixed0912.located Mixed0912.enters
  · exact SemanticRoute.closed_root (OriginalPure913.strict b source)
  · exact castRoot source Mixed0914.located Mixed0914.enters
  · exact castRoot source Mixed0915.located Mixed0915.enters
  · exact castRoot source Mixed0916.located Mixed0916.enters
  · exact SemanticRoute.closed_root (OriginalPure917.strict b source)
  · exact castRoot source Mixed0918.located Mixed0918.enters
  · exact castRoot source Mixed0919.located Mixed0919.enters
  · exact castRoot source Mixed0920.located Mixed0920.enters
  · exact SemanticRoute.closed_root (OriginalPure921.strict b source)
  · exact castRoot source Mixed0922.located Mixed0922.enters
  · exact castRoot source Mixed0923.located Mixed0923.enters
  · exact SemanticRoute.closed_root (OriginalPure924.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure925.strict b source)
  · exact castRoot source Mixed0926.located Mixed0926.enters
  · exact castRoot source Mixed0927.located Mixed0927.enters
end FifthStrict.CloudEntry
