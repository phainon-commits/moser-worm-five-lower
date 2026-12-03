import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0044B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,2152720621883097),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,7,9,5,6,1,7,4,0,1,6,0] [0],.corner [1,72057594037927936,8,9,2,3,1,7,8,4,0,2,3,7,1,1,7,1,0,0] [0]],[9,10,6]⟩⟩,
⟨[(0,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,2152720621883097),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,8,0,9,5,6,1,11,7,4,2,0,4,1,1,9,1,0,0] [0],.corner [3,60628908627077376,5,2,3,1,4,0,0,7002484066303488,6,3,1,7,4,0,2,0,4426201344547072,4,5,1,4,0,0] [0],.corner [1,72057594037927936,6,3,1,7,4,0,2,0] [0]],[9,10,10,11,0,4,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 44) 44
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 44) checked
end FifthStrict.CloudAdaptive.TailP0044B000
