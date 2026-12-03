import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0815B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,8,9,2,6,1,11,8,4,12,2,2,6,1,1,1,1,0,0] [0],.corner [2,67765438436218880,6,1,7,8,0,5,6,2,0,3,1,1,7,1,0,0,4292155601709056,5,0,6,1,7,8,0] [0]],[9,10,1,10,5]⟩⟩,
⟨[(0,18864634005409174),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)],⟨#[.land 815 28 0 0,.corner [2,67765438436218880,6,1,7,8,0,5,6,2,0,3,1,1,7,1,0,0,4292155601709056,5,0,6,1,7,8,0] [0]],[9,10,5,10,1,10,1,10,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 815) 815
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 815) checked
end FifthStrict.CloudAdaptive.TailP0815B000
