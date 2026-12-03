import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0006B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,6,2,5,1,7,4,8,2,1,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,2,5,1,11,7,4,8,2,0,4,1,1,5,1,0,0] [0]],[9,10,0,11,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 6) 6
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 6) checked
end FifthStrict.CloudAdaptive.FirstP0006B000
