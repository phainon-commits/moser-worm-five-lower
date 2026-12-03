import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0003B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,8,0,2,5,1,11,7,4,12,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,9,0,8,2,5,1,11,7,4,12,2,1,5,1,1,2,1,0,2,0,4,1,1,7,1,0,0] [0],.land 3 172 1 0,.land 3 172 0 0],[9,10,11,12,13,6,6,1,0]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 3) 3
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 3) checked
end FifthStrict.CloudAdaptive.FirstP0003B000
