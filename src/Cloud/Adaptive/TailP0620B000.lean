import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0620B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)],⟨#[.corner [1,72057594037927936,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,7,0,9,2,10,1,4,12,2,2,5,1,1,10,1,0,0] [0],.land 620 105 0 0],[9,10,4,9,9,11,9,3,4,4,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 620) 620
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 620) checked
end FifthStrict.CloudAdaptive.TailP0620B000
