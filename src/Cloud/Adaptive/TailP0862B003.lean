import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0862B003
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,4305441243766194)],⟨#[.corner [3,48777402491760640,6,11,4,0,2,10,1,0,20085126230187520,5,0,2,1,11,4,0,3195065315979776,5,0,2,3,11,4,0] [0],.corner [3,50510138479040768,6,11,4,0,2,10,1,0,17748072792900352,5,0,2,1,11,4,0,3799382765986816,5,0,2,3,11,4,0] [0],.corner [1,72057594037927936,7,0,9,2,1,11,8,5,2,1,5,1,1,2,1,0,0] [0]],[9,10,7,10,0,11,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 862) 862
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 862) checked
end FifthStrict.CloudAdaptive.TailP0862B003
