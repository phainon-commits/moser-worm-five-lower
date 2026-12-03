import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0109B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,5,0,5,1,4,7,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,6,0,9,5,10,1,4,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,0,5,1,6,7,0] [0]],[9,10,11,12,6,1,0]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 109) 109
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 109) checked
end FifthStrict.CloudAdaptive.FirstP0109B000
