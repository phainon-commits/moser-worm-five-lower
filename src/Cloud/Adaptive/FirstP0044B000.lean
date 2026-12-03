import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0044B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(28296951008113761,56593902016227522),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)],⟨#[.corner [3,51571814026418688,5,9,10,1,4,0,0,8630528520595712,5,9,1,4,0,12,0,11855251490913536,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,9,5,10,1,7,4,12,2,1,4,1,1,10,1,0,0] [0]],[9,10,8,10,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 44) 44
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 44) checked
end FifthStrict.CloudAdaptive.FirstP0044B000
