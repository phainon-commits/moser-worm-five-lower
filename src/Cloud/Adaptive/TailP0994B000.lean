import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0994B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,4,0,2,1,10,0] [0],.land 994 70 0 0],[9,10,10,11,2,10,8,4,7]⟩⟩,
⟨[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,3229080932824645)],⟨#[.corner [1,72057594037927936,7,0,2,7,1,8,10,11,2,0,3,1,1,2,1,0,0] [5,6,0,0,0],.corner [1,72057594037927936,4,0,2,1,10,0] [0],.corner [1,72057594037927936,8,0,2,7,1,8,4,10,11,2,0,4,1,1,2,1,0,0] [0]],[9,10,0,11,10,0,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 994) 994
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 994) checked
end FifthStrict.CloudAdaptive.TailP0994B000
