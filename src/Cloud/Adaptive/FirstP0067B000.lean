import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0067B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(0,5439393586742556),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,0,2,1,11,3,7,12,2,1,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,7,0] [0],.corner [1,72057594037927936,5,0,2,1,3,7,0] [0]],[9,10,0,9,11,12,4,0,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 67) 67
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 67) checked
end FifthStrict.CloudAdaptive.FirstP0067B000
