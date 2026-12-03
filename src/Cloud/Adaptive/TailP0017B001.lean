import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0017B001
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389)],⟨#[.corner [1,72057594037927936,5,9,2,10,11,4,0] [0],.corner [1,72057594037927936,5,0,9,1,11,4,0] [0]],[9,9,10,9,0,2,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 17) 17
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 17) checked
end FifthStrict.CloudAdaptive.TailP0017B001
