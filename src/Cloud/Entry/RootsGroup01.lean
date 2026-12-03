import Cloud.Entry.Mixed0035
import Cloud.Entry.Mixed0036
import Cloud.Entry.Mixed0044
import Cloud.Entry.Mixed0045
import Cloud.Entry.Mixed0047
import Cloud.Entry.Mixed0048
import Cloud.Entry.Mixed0051
import Cloud.Entry.Mixed0053
import Cloud.Entry.Mixed0061
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots041
import Dec03.OriginalPureRoots060
import Dec03.OriginalPureRoots084
import Dec03.OriginalPureRoots085
import Dec03.OriginalPureRoots139
import Dec03.OriginalPureRoots167
import Dec03.OriginalPureRoots168
import Dec03.OriginalPureRoots186
import Dec03.OriginalPureRoots187
import Dec03.OriginalPureRoots209
import Dec03.OriginalPureRoots262
import Dec03.OriginalPureRoots263
import Dec03.OriginalPureRoots276
import Dec03.OriginalPureRoots317
import Dec03.OriginalPureRoots379
import Dec03.OriginalPureRoots383
import Dec03.OriginalPureRoots393
import Dec03.OriginalPureRoots444
import Dec03.OriginalPureRoots467
import Dec03.OriginalPureRoots474
import Dec03.OriginalPureRoots481
import Dec03.OriginalPureRoots506
import Dec03.OriginalPureRoots541
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup01 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*1+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact SemanticRoute.closed_root (OriginalPure32.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure33.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure34.strict b source)
  · exact castRoot source Mixed0035.located Mixed0035.enters
  · exact castRoot source Mixed0036.located Mixed0036.enters
  · exact SemanticRoute.closed_root (OriginalPure37.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure38.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure39.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure40.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure41.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure42.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure43.strict b source)
  · exact castRoot source Mixed0044.located Mixed0044.enters
  · exact castRoot source Mixed0045.located Mixed0045.enters
  · exact SemanticRoute.closed_root (OriginalPure46.strict b source)
  · exact castRoot source Mixed0047.located Mixed0047.enters
  · exact castRoot source Mixed0048.located Mixed0048.enters
  · exact SemanticRoute.closed_root (OriginalPure49.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure50.strict b source)
  · exact castRoot source Mixed0051.located Mixed0051.enters
  · exact SemanticRoute.closed_root (OriginalPure52.strict b source)
  · exact castRoot source Mixed0053.located Mixed0053.enters
  · exact SemanticRoute.closed_root (OriginalPure54.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure55.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure56.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure57.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure58.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure59.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure60.strict b source)
  · exact castRoot source Mixed0061.located Mixed0061.enters
  · exact SemanticRoute.closed_root (OriginalPure62.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure63.strict b source)
end FifthStrict.CloudEntry
