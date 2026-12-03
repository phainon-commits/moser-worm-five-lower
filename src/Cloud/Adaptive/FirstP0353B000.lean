import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0353B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(0,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,3,6,1,5,0] [10,0,8,0,12,4,0,0,0],.corner [1,72057594037927936,5,0,2,1,3,4,0] [0],.corner [1,72057594037927936,10,0,9,7,8,2,1,3,6,4,12,2,1,6,1,1,7,1,2,1,4,1,1,8,1,0,0,2,3,5,1,1,0,1,0,0] [6,0,5,0,2,4,9,0,1,0,0,0,0]],[9,10,4,10,4,11,8]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 353) 353
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 353) checked
end FifthStrict.CloudAdaptive.FirstP0353B000
