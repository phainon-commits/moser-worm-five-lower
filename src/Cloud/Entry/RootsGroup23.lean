import Cloud.Entry.Mixed0737
import Cloud.Entry.Mixed0739
import Cloud.Entry.Mixed0741
import Cloud.Entry.Mixed0745
import Cloud.Entry.Mixed0747
import Cloud.Entry.Mixed0749
import Cloud.Entry.Mixed0751
import Cloud.Entry.Mixed0753
import Cloud.Entry.Mixed0755
import Cloud.Entry.Mixed0759
import Cloud.Entry.Mixed0761
import Cloud.Entry.Mixed0763
import Cloud.Entry.Mixed0765
import Cloud.Entry.Mixed0767
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots378
import Dec03.OriginalPureRoots415
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup23 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*23+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact SemanticRoute.closed_root (AngleRoots.whole 736 (by decide +kernel) b source)
  · exact castRoot source Mixed0737.located Mixed0737.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 738 (by decide +kernel) b source)
  · exact castRoot source Mixed0739.located Mixed0739.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 740 (by decide +kernel) b source)
  · exact castRoot source Mixed0741.located Mixed0741.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 742 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure743.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 744 (by decide +kernel) b source)
  · exact castRoot source Mixed0745.located Mixed0745.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 746 (by decide +kernel) b source)
  · exact castRoot source Mixed0747.located Mixed0747.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 748 (by decide +kernel) b source)
  · exact castRoot source Mixed0749.located Mixed0749.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 750 (by decide +kernel) b source)
  · exact castRoot source Mixed0751.located Mixed0751.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 752 (by decide +kernel) b source)
  · exact castRoot source Mixed0753.located Mixed0753.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 754 (by decide +kernel) b source)
  · exact castRoot source Mixed0755.located Mixed0755.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 756 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure757.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 758 (by decide +kernel) b source)
  · exact castRoot source Mixed0759.located Mixed0759.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 760 (by decide +kernel) b source)
  · exact castRoot source Mixed0761.located Mixed0761.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 762 (by decide +kernel) b source)
  · exact castRoot source Mixed0763.located Mixed0763.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 764 (by decide +kernel) b source)
  · exact castRoot source Mixed0765.located Mixed0765.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 766 (by decide +kernel) b source)
  · exact castRoot source Mixed0767.located Mixed0767.enters
end FifthStrict.CloudEntry
