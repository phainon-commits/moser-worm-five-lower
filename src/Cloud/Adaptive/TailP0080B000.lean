import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0080B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(0,14148475504056880),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)],⟨#[.land 80 165 0 0,.corner [2,49389478805551616,5,0,2,1,3,4,0,22668115232376320,4,0,2,1,4,0] [2,1,0,0,0],.corner [2,49389478805551616,5,0,2,1,3,4,0,22668115232376320,4,0,2,1,4,0] [0],.corner [1,72057594037927936,8,0,9,5,2,10,11,4,8,2,0,4,1,1,9,1,0,0] [9,5,0,0,0]],[9,10,0,11,3,11,4,12,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 80) 80
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 80) checked
end FifthStrict.CloudAdaptive.TailP0080B000
