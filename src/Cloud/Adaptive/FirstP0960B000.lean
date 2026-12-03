import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0960B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)],⟨#[.corner [3,38127536301004288,8,6,2,7,12,1,5,10,0,2,3,7,1,1,1,1,0,0,32051997553745664,8,0,11,6,2,7,1,8,10,2,2,6,1,1,2,1,0,0,1878060183177984,6,2,1,4,10,0,6,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,0,11,6,2,1,5,10,2,0,4,1,1,11,1,0,0] [0]],[9,9,10,2,4,9,8]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 960) 960
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 960) checked
end FifthStrict.CloudAdaptive.FirstP0960B000
