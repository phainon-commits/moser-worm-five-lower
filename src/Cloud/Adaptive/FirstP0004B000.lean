import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0004B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,0),(-8610882487532389,0)],⟨#[.corner [5,16681675960997120,6,0,2,6,1,7,4,2,0,3,1,1,2,1,0,0,18075115857687808,5,2,1,4,8,0,0,20492061588398080,5,2,3,1,4,0,0,11376534189976064,5,2,6,1,4,8,0,5432206440868864,6,2,1,7,4,8,0,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,2,3,1,4,0,0] [0]],[9,10,9,0,4,9,10,9,0,4,7]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 4) 4
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 4) checked
end FifthStrict.CloudAdaptive.FirstP0004B000
