import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0800B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744)],⟨#[.corner [2,59325683544398592,6,9,2,10,1,4,0,0,12731910493529344,5,0,9,2,10,1,0] [0],.corner [1,72057594037927936,8,0,9,6,2,7,10,1,4,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,2,7,1,4,1,1,0] [0]],[9,10,9,2,0,11,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 800) 800
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 800) checked
end FifthStrict.CloudAdaptive.TailP0800B000
