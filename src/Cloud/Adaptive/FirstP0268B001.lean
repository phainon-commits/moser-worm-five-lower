import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0268B001
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,6,9,8,3,1,4,12,0] [9,0,0],.corner [1,72057594037927936,5,9,8,1,4,12,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,9,8,1,6,4,12,1,1,0] [0]],[9,10,4,11,0,12,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 268) 268
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 268) checked
end FifthStrict.CloudAdaptive.FirstP0268B001
