import Cloud.Entry.Mixed0129
import Cloud.Entry.Mixed0131
import Cloud.Entry.Mixed0133
import Cloud.Entry.Mixed0135
import Cloud.Entry.Mixed0137
import Cloud.Entry.Mixed0139
import Cloud.Entry.Mixed0141
import Cloud.Entry.Mixed0143
import Cloud.Entry.Mixed0145
import Cloud.Entry.Mixed0147
import Cloud.Entry.Mixed0149
import Cloud.Entry.Mixed0151
import Cloud.Entry.Mixed0153
import Cloud.Entry.Mixed0155
import Cloud.Entry.Mixed0157
import Cloud.Entry.Mixed0159
import Cloud.Entry.RootsCore
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup04 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*4+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact SemanticRoute.closed_root (AngleRoots.whole 128 (by decide +kernel) b source)
  · exact castRoot source Mixed0129.located Mixed0129.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 130 (by decide +kernel) b source)
  · exact castRoot source Mixed0131.located Mixed0131.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 132 (by decide +kernel) b source)
  · exact castRoot source Mixed0133.located Mixed0133.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 134 (by decide +kernel) b source)
  · exact castRoot source Mixed0135.located Mixed0135.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 136 (by decide +kernel) b source)
  · exact castRoot source Mixed0137.located Mixed0137.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 138 (by decide +kernel) b source)
  · exact castRoot source Mixed0139.located Mixed0139.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 140 (by decide +kernel) b source)
  · exact castRoot source Mixed0141.located Mixed0141.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 142 (by decide +kernel) b source)
  · exact castRoot source Mixed0143.located Mixed0143.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 144 (by decide +kernel) b source)
  · exact castRoot source Mixed0145.located Mixed0145.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 146 (by decide +kernel) b source)
  · exact castRoot source Mixed0147.located Mixed0147.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 148 (by decide +kernel) b source)
  · exact castRoot source Mixed0149.located Mixed0149.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 150 (by decide +kernel) b source)
  · exact castRoot source Mixed0151.located Mixed0151.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 152 (by decide +kernel) b source)
  · exact castRoot source Mixed0153.located Mixed0153.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 154 (by decide +kernel) b source)
  · exact castRoot source Mixed0155.located Mixed0155.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 156 (by decide +kernel) b source)
  · exact castRoot source Mixed0157.located Mixed0157.enters
  · exact SemanticRoute.closed_root (AngleRoots.whole 158 (by decide +kernel) b source)
  · exact castRoot source Mixed0159.located Mixed0159.enters
end FifthStrict.CloudEntry
