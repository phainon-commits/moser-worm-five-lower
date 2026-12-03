import Cloud.Entry.Mixed0705
import Cloud.Entry.Mixed0707
import Cloud.Entry.Mixed0709
import Cloud.Entry.Mixed0713
import Cloud.Entry.Mixed0715
import Cloud.Entry.Mixed0721
import Cloud.Entry.Mixed0723
import Cloud.Entry.Mixed0729
import Cloud.Entry.Mixed0731
import Cloud.Entry.Mixed0735
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots030
import Dec03.OriginalPureRoots043
import Dec03.OriginalPureRoots147
import Dec03.OriginalPureRoots450
import Dec03.OriginalPureRoots510
import Dec03.OriginalPureRoots526
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup22 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*22+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact SemanticRoute.closed_root (AngleRoots.whole 704 (by decide +kernel) b source)
  · exact castRoot source Mixed0705.located Mixed0705.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 706 (by decide +kernel) b source)
  · exact castRoot source Mixed0707.located Mixed0707.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 708 (by decide +kernel) b source)
  · exact castRoot source Mixed0709.located Mixed0709.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 710 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure711.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 712 (by decide +kernel) b source)
  · exact castRoot source Mixed0713.located Mixed0713.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 714 (by decide +kernel) b source)
  · exact castRoot source Mixed0715.located Mixed0715.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 716 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure717.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 718 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure719.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 720 (by decide +kernel) b source)
  · exact castRoot source Mixed0721.located Mixed0721.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 722 (by decide +kernel) b source)
  · exact castRoot source Mixed0723.located Mixed0723.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 724 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure725.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 726 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure727.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 728 (by decide +kernel) b source)
  · exact castRoot source Mixed0729.located Mixed0729.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 730 (by decide +kernel) b source)
  · exact castRoot source Mixed0731.located Mixed0731.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 732 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure733.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 734 (by decide +kernel) b source)
  · exact castRoot source Mixed0735.located Mixed0735.enters
end FifthStrict.CloudEntry
