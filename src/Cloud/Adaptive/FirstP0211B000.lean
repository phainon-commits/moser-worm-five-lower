import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0211B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,7,0,8,2,12,1,7,10,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,8,2,12,3,7,10,2,0,3,1,1,8,1,0,0] [0]],[9,10,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 211) 211
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 211) checked
end FifthStrict.CloudAdaptive.FirstP0211B000
