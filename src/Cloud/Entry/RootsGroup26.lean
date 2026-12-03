import Cloud.Entry.Mixed0832
import Cloud.Entry.Mixed0834
import Cloud.Entry.Mixed0835
import Cloud.Entry.Mixed0836
import Cloud.Entry.Mixed0842
import Cloud.Entry.Mixed0846
import Cloud.Entry.Mixed0848
import Cloud.Entry.Mixed0850
import Cloud.Entry.Mixed0851
import Cloud.Entry.Mixed0852
import Cloud.Entry.Mixed0856
import Cloud.Entry.Mixed0860
import Cloud.Entry.Mixed0861
import Cloud.Entry.Mixed0862
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots000
import Dec03.OriginalPureRoots003
import Dec03.OriginalPureRoots005
import Dec03.OriginalPureRoots006
import Dec03.OriginalPureRoots014
import Dec03.OriginalPureRoots021
import Dec03.OriginalPureRoots028
import Dec03.OriginalPureRoots029
import Dec03.OriginalPureRoots071
import Dec03.OriginalPureRoots075
import Dec03.OriginalPureRoots198
import Dec03.OriginalPureRoots203
import Dec03.OriginalPureRoots229
import Dec03.OriginalPureRoots254
import Dec03.OriginalPureRoots388
import Dec03.OriginalPureRoots401
import Dec03.OriginalPureRoots480
import Dec03.OriginalPureRoots547
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup26 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*26+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0832.located Mixed0832.enters
  · exact SemanticRoute.closed_root (OriginalPure833.strict b source)
  · exact castRoot source Mixed0834.located Mixed0834.enters
  · exact castRoot source Mixed0835.located Mixed0835.enters
  · exact castRoot source Mixed0836.located Mixed0836.enters
  · exact SemanticRoute.closed_root (OriginalPure837.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure838.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure839.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure840.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure841.strict b source)
  · exact castRoot source Mixed0842.located Mixed0842.enters
  · exact SemanticRoute.closed_root (OriginalPure843.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure844.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure845.strict b source)
  · exact castRoot source Mixed0846.located Mixed0846.enters
  · exact SemanticRoute.closed_root (OriginalPure847.strict b source)
  · exact castRoot source Mixed0848.located Mixed0848.enters
  · exact SemanticRoute.closed_root (OriginalPure849.strict b source)
  · exact castRoot source Mixed0850.located Mixed0850.enters
  · exact castRoot source Mixed0851.located Mixed0851.enters
  · exact castRoot source Mixed0852.located Mixed0852.enters
  · exact SemanticRoute.closed_root (OriginalPure853.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure854.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure855.strict b source)
  · exact castRoot source Mixed0856.located Mixed0856.enters
  · exact SemanticRoute.closed_root (OriginalPure857.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure858.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure859.strict b source)
  · exact castRoot source Mixed0860.located Mixed0860.enters
  · exact castRoot source Mixed0861.located Mixed0861.enters
  · exact castRoot source Mixed0862.located Mixed0862.enters
  · exact SemanticRoute.closed_root (OriginalPure863.strict b source)
end FifthStrict.CloudEntry
