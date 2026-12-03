import Cloud.Entry.Mixed0608
import Cloud.Entry.Mixed0609
import Cloud.Entry.Mixed0610
import Cloud.Entry.Mixed0611
import Cloud.Entry.Mixed0612
import Cloud.Entry.Mixed0614
import Cloud.Entry.Mixed0618
import Cloud.Entry.Mixed0620
import Cloud.Entry.Mixed0621
import Cloud.Entry.Mixed0622
import Cloud.Entry.Mixed0624
import Cloud.Entry.Mixed0625
import Cloud.Entry.Mixed0626
import Cloud.Entry.Mixed0627
import Cloud.Entry.Mixed0628
import Cloud.Entry.Mixed0634
import Cloud.Entry.Mixed0636
import Cloud.Entry.Mixed0637
import Cloud.Entry.Mixed0638
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots013
import Dec03.OriginalPureRoots062
import Dec03.OriginalPureRoots113
import Dec03.OriginalPureRoots117
import Dec03.OriginalPureRoots124
import Dec03.OriginalPureRoots151
import Dec03.OriginalPureRoots158
import Dec03.OriginalPureRoots171
import Dec03.OriginalPureRoots196
import Dec03.OriginalPureRoots243
import Dec03.OriginalPureRoots244
import Dec03.OriginalPureRoots426
import Dec03.OriginalPureRoots501
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup19 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*19+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0608.located Mixed0608.enters
  · exact castRoot source Mixed0609.located Mixed0609.enters
  · exact castRoot source Mixed0610.located Mixed0610.enters
  · exact castRoot source Mixed0611.located Mixed0611.enters
  · exact castRoot source Mixed0612.located Mixed0612.enters
  · exact SemanticRoute.closed_root (OriginalPure613.strict b source)
  · exact castRoot source Mixed0614.located Mixed0614.enters
  · exact SemanticRoute.closed_root (OriginalPure615.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure616.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure617.strict b source)
  · exact castRoot source Mixed0618.located Mixed0618.enters
  · exact SemanticRoute.closed_root (OriginalPure619.strict b source)
  · exact castRoot source Mixed0620.located Mixed0620.enters
  · exact castRoot source Mixed0621.located Mixed0621.enters
  · exact castRoot source Mixed0622.located Mixed0622.enters
  · exact SemanticRoute.closed_root (OriginalPure623.strict b source)
  · exact castRoot source Mixed0624.located Mixed0624.enters
  · exact castRoot source Mixed0625.located Mixed0625.enters
  · exact castRoot source Mixed0626.located Mixed0626.enters
  · exact castRoot source Mixed0627.located Mixed0627.enters
  · exact castRoot source Mixed0628.located Mixed0628.enters
  · exact SemanticRoute.closed_root (OriginalPure629.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure630.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure631.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure632.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure633.strict b source)
  · exact castRoot source Mixed0634.located Mixed0634.enters
  · exact SemanticRoute.closed_root (OriginalPure635.strict b source)
  · exact castRoot source Mixed0636.located Mixed0636.enters
  · exact castRoot source Mixed0637.located Mixed0637.enters
  · exact castRoot source Mixed0638.located Mixed0638.enters
  · exact SemanticRoute.closed_root (OriginalPure639.strict b source)
end FifthStrict.CloudEntry
