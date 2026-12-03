import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0370B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,5,0,2,1,3,4,0] [0],.corner [1,72057594037927936,5,0,2,5,3,4,0] [0]],[9,10,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 370) 370
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 370) checked
end FifthStrict.CloudAdaptive.FirstP0370B000
