import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0316B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)],⟨#[.corner [1,72057594037927936,8,0,9,8,5,10,1,11,4,2,0,4,1,1,9,1,0,0] [0],.land 316 162 0 0,.corner [3,52960053662441728,6,0,2,10,1,11,4,0,8498964346178304,6,4,0,2,3,10,11,0,10598576029307904,6,4,0,9,3,10,11,0] [0]],[9,10,11,7,11,0,11,7,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 316) 316
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 316) checked
end FifthStrict.CloudAdaptive.TailP0316B000
