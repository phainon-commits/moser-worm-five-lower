import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0498B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,4,0,2,1,10,0] [0],.land 498 25 1 0,.land 498 25 0 0],[9,9,10,2,9,8,4,9,9,11,2,9,8,4,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 498) 498
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 498) checked
end FifthStrict.CloudAdaptive.FirstP0498B000
