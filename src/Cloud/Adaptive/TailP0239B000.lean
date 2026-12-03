import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0239B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(56593902016227522,84890853024341283),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)],⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,1,3,10,11,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,5,1,7,10,0] [0]],[9,10,2,9,11,2,5]⟩⟩,
⟨[(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)],⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,1,3,10,11,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,5,1,6,7,10,11,2,0,3,1,1,5,1,0,0] [10,8,0,0,0]],[9,10,2,9,9,11,2,2,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 239) 239
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 239) checked
end FifthStrict.CloudAdaptive.TailP0239B000
