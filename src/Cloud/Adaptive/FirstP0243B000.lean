import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0243B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)],⟨#[.corner [1,72057594037927936,8,0,8,2,5,1,9,7,10,2,2,6,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,8,2,5,1,9,10,2,0,3,1,1,8,1,0,0] [0]],[9,10,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 243) 243
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 243) checked
end FifthStrict.CloudAdaptive.FirstP0243B000
