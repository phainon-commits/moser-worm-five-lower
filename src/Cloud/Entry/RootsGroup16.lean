import Cloud.Entry.Mixed0512
import Cloud.Entry.Mixed0513
import Cloud.Entry.Mixed0514
import Cloud.Entry.Mixed0515
import Cloud.Entry.Mixed0516
import Cloud.Entry.Mixed0517
import Cloud.Entry.Mixed0519
import Cloud.Entry.Mixed0520
import Cloud.Entry.Mixed0521
import Cloud.Entry.Mixed0522
import Cloud.Entry.Mixed0523
import Cloud.Entry.Mixed0525
import Cloud.Entry.Mixed0526
import Cloud.Entry.Mixed0527
import Cloud.Entry.Mixed0528
import Cloud.Entry.Mixed0529
import Cloud.Entry.Mixed0531
import Cloud.Entry.Mixed0533
import Cloud.Entry.Mixed0535
import Cloud.Entry.Mixed0536
import Cloud.Entry.Mixed0537
import Cloud.Entry.Mixed0538
import Cloud.Entry.Mixed0539
import Cloud.Entry.Mixed0540
import Cloud.Entry.Mixed0541
import Cloud.Entry.Mixed0542
import Cloud.Entry.Mixed0543
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots210
import Dec03.OriginalPureRoots233
import Dec03.OriginalPureRoots355
import Dec03.OriginalPureRoots398
import Dec03.OriginalPureRoots471
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup16 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*16+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0512.located Mixed0512.enters
  · exact castRoot source Mixed0513.located Mixed0513.enters
  · exact castRoot source Mixed0514.located Mixed0514.enters
  · exact castRoot source Mixed0515.located Mixed0515.enters
  · exact castRoot source Mixed0516.located Mixed0516.enters
  · exact castRoot source Mixed0517.located Mixed0517.enters
  · exact SemanticRoute.closed_root (OriginalPure518.strict b source)
  · exact castRoot source Mixed0519.located Mixed0519.enters
  · exact castRoot source Mixed0520.located Mixed0520.enters
  · exact castRoot source Mixed0521.located Mixed0521.enters
  · exact castRoot source Mixed0522.located Mixed0522.enters
  · exact castRoot source Mixed0523.located Mixed0523.enters
  · exact SemanticRoute.closed_root (OriginalPure524.strict b source)
  · exact castRoot source Mixed0525.located Mixed0525.enters
  · exact castRoot source Mixed0526.located Mixed0526.enters
  · exact castRoot source Mixed0527.located Mixed0527.enters
  · exact castRoot source Mixed0528.located Mixed0528.enters
  · exact castRoot source Mixed0529.located Mixed0529.enters
  · exact SemanticRoute.closed_root (OriginalPure530.strict b source)
  · exact castRoot source Mixed0531.located Mixed0531.enters
  · exact SemanticRoute.closed_root (OriginalPure532.strict b source)
  · exact castRoot source Mixed0533.located Mixed0533.enters
  · exact SemanticRoute.closed_root (OriginalPure534.strict b source)
  · exact castRoot source Mixed0535.located Mixed0535.enters
  · exact castRoot source Mixed0536.located Mixed0536.enters
  · exact castRoot source Mixed0537.located Mixed0537.enters
  · exact castRoot source Mixed0538.located Mixed0538.enters
  · exact castRoot source Mixed0539.located Mixed0539.enters
  · exact castRoot source Mixed0540.located Mixed0540.enters
  · exact castRoot source Mixed0541.located Mixed0541.enters
  · exact castRoot source Mixed0542.located Mixed0542.enters
  · exact castRoot source Mixed0543.located Mixed0543.enters
end FifthStrict.CloudEntry
