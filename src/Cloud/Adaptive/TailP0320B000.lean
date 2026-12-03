import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0320B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,8,0,9,8,2,5,1,3,4,2,2,6,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,8,2,1,3,6,4,7,2,0,4,1,1,8,1,0,0] [0]],[9,10,6]⟩⟩,
⟨[(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,8,0,9,8,2,5,1,3,4,2,2,6,1,1,2,1,0,0] [0],.corner [1,72057594037927936,9,0,9,8,2,5,1,3,6,4,2,2,6,1,1,2,1,0,2,2,5,1,1,0,1,0,0] [6,0,12,8,2,10,0,0,0,0,0]],[9,10,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 320) 320
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 320) checked
end FifthStrict.CloudAdaptive.TailP0320B000
