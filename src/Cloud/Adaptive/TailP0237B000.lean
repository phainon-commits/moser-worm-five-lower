import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0237B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-8610882487532389,0)],⟨#[.corner [2,48692718300163072,5,0,12,1,6,7,0,23364875737764864,4,0,5,1,7,0] [0],.land 237 130 1 0,.land 237 130 0 0],[9,9,9,10,8,2,8,9,9,9,11,8,2,8,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 237) 237
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 237) checked
end FifthStrict.CloudAdaptive.TailP0237B000
