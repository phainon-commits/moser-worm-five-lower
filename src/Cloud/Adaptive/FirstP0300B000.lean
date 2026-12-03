import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0300B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)],⟨#[.corner [1,72057594037927936,8,0,9,2,8,10,1,6,4,2,3,7,1,1,10,1,0,0] [8,0,0],.corner [1,72057594037927936,7,0,9,2,10,1,6,4,2,2,5,1,1,10,1,0,0] [6,0,0]],[9,10,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 300) 300
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 300) checked
end FifthStrict.CloudAdaptive.FirstP0300B000
