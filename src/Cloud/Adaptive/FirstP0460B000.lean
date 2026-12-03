import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0460B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)],⟨#[.corner [1,72057594037927936,8,11,0,8,12,1,4,7,10,2,2,6,1,1,12,1,0,0] [0],.corner [1,72057594037927936,4,0,12,1,4,0] [0],.land 460 42 0 0],[9,10,10,11,2,8,10,4,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 460) 460
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 460) checked
end FifthStrict.CloudAdaptive.FirstP0460B000
