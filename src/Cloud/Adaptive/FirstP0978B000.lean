import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0978B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,8,0,6,2,12,9,1,8,10,2,2,6,1,1,12,1,0,0] [0],.corner [1,72057594037927936,4,2,1,10,0,0] [0],.land 978 43 0 0],[9,10,10,11,2,10,8,4,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 978) 978
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 978) checked
end FifthStrict.CloudAdaptive.FirstP0978B000
