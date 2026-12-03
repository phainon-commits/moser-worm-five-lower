import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0876B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)],⟨#[.corner [1,72057594037927936,7,0,9,6,10,1,8,4,2,2,5,1,1,10,1,0,0] [0],.corner [3,8126238459859712,6,2,3,1,8,4,0,2,2,5,1,1,8,1,0,0,6720350966441984,5,6,1,8,4,0,0,57211004611626240,5,2,3,1,4,0,0] [2,0,0]],[9,10,6]⟩⟩,
⟨[(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)],⟨#[.corner [1,72057594037927936,5,2,3,1,4,0,0] [0],.land 876 149 0 0,.corner [1,72057594037927936,5,0,6,3,1,8,0] [0]],[9,9,10,9,0,4,4,11,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 876) 876
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 876) checked
end FifthStrict.CloudAdaptive.FirstP0876B000
