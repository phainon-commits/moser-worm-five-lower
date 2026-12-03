import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0944B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(224607048626902978,226375608064910089),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)],⟨#[.corner [1,72057594037927936,6,2,12,1,4,10,0,0] [0],.land 944 257 0 0,.corner [1,72057594037927936,8,0,2,7,12,1,8,5,10,2,1,5,1,1,7,1,0,0] [0]],[9,9,10,2,9,7,0,11,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 944) 944
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 944) checked
end FifthStrict.CloudAdaptive.FirstP0944B000
