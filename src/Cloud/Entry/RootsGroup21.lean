import Cloud.Entry.Mixed0673
import Cloud.Entry.Mixed0675
import Cloud.Entry.Mixed0677
import Cloud.Entry.Mixed0679
import Cloud.Entry.Mixed0681
import Cloud.Entry.Mixed0683
import Cloud.Entry.Mixed0685
import Cloud.Entry.Mixed0691
import Cloud.Entry.Mixed0693
import Cloud.Entry.Mixed0695
import Cloud.Entry.Mixed0699
import Cloud.Entry.Mixed0701
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots197
import Dec03.OriginalPureRoots490
import Dec03.OriginalPureRoots529
import Dec03.OriginalPureRoots578
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup21 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*21+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact SemanticRoute.closed_root (AngleRoots.whole 672 (by decide +kernel) b source)
  · exact castRoot source Mixed0673.located Mixed0673.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 674 (by decide +kernel) b source)
  · exact castRoot source Mixed0675.located Mixed0675.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 676 (by decide +kernel) b source)
  · exact castRoot source Mixed0677.located Mixed0677.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 678 (by decide +kernel) b source)
  · exact castRoot source Mixed0679.located Mixed0679.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 680 (by decide +kernel) b source)
  · exact castRoot source Mixed0681.located Mixed0681.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 682 (by decide +kernel) b source)
  · exact castRoot source Mixed0683.located Mixed0683.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 684 (by decide +kernel) b source)
  · exact castRoot source Mixed0685.located Mixed0685.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 686 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure687.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 688 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure689.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 690 (by decide +kernel) b source)
  · exact castRoot source Mixed0691.located Mixed0691.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 692 (by decide +kernel) b source)
  · exact castRoot source Mixed0693.located Mixed0693.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 694 (by decide +kernel) b source)
  · exact castRoot source Mixed0695.located Mixed0695.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 696 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure697.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 698 (by decide +kernel) b source)
  · exact castRoot source Mixed0699.located Mixed0699.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 700 (by decide +kernel) b source)
  · exact castRoot source Mixed0701.located Mixed0701.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 702 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure703.strict b source)
end FifthStrict.CloudEntry
