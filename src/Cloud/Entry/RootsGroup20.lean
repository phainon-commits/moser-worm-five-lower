import Cloud.Entry.Mixed0641
import Cloud.Entry.Mixed0643
import Cloud.Entry.Mixed0645
import Cloud.Entry.Mixed0647
import Cloud.Entry.Mixed0649
import Cloud.Entry.Mixed0651
import Cloud.Entry.Mixed0653
import Cloud.Entry.Mixed0655
import Cloud.Entry.Mixed0657
import Cloud.Entry.Mixed0659
import Cloud.Entry.Mixed0661
import Cloud.Entry.Mixed0663
import Cloud.Entry.Mixed0665
import Cloud.Entry.Mixed0667
import Cloud.Entry.Mixed0671
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots458
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup20 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*20+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact SemanticRoute.closed_root (AngleRoots.whole 640 (by decide +kernel) b source)
  · exact castRoot source Mixed0641.located Mixed0641.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 642 (by decide +kernel) b source)
  · exact castRoot source Mixed0643.located Mixed0643.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 644 (by decide +kernel) b source)
  · exact castRoot source Mixed0645.located Mixed0645.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 646 (by decide +kernel) b source)
  · exact castRoot source Mixed0647.located Mixed0647.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 648 (by decide +kernel) b source)
  · exact castRoot source Mixed0649.located Mixed0649.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 650 (by decide +kernel) b source)
  · exact castRoot source Mixed0651.located Mixed0651.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 652 (by decide +kernel) b source)
  · exact castRoot source Mixed0653.located Mixed0653.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 654 (by decide +kernel) b source)
  · exact castRoot source Mixed0655.located Mixed0655.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 656 (by decide +kernel) b source)
  · exact castRoot source Mixed0657.located Mixed0657.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 658 (by decide +kernel) b source)
  · exact castRoot source Mixed0659.located Mixed0659.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 660 (by decide +kernel) b source)
  · exact castRoot source Mixed0661.located Mixed0661.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 662 (by decide +kernel) b source)
  · exact castRoot source Mixed0663.located Mixed0663.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 664 (by decide +kernel) b source)
  · exact castRoot source Mixed0665.located Mixed0665.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 666 (by decide +kernel) b source)
  · exact castRoot source Mixed0667.located Mixed0667.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 668 (by decide +kernel) b source)
  · exact SemanticRoute.closed_root (OriginalPure669.strict b source)
  · exact SemanticRoute.closed_root (AngleRoots.whole 670 (by decide +kernel) b source)
  · exact castRoot source Mixed0671.located Mixed0671.enters
end FifthStrict.CloudEntry
