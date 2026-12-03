import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0606B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,18864634005409174),(254672559073023850,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,6,0,7,8,1,11,4,0] [0],.corner [1,72057594037927936,8,0,7,3,1,11,4,5,6,2,0,4,1,1,7,1,0,0] [5,0,10,8,0,0,0],.corner [3,50510138479040768,6,11,4,0,2,10,1,0,17748072792900352,5,0,2,1,11,4,0,3799382765986816,5,0,2,3,11,4,0] [0]],[9,10,11,0,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 606) 606
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 606) checked
end FifthStrict.CloudAdaptive.FirstP0606B000
