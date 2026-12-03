import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0480B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)],⟨#[.corner [1,72057594037927936,6,1,10,11,0,12,9,2,1,4,1,1,11,1,0,0] [0],.land 480 301 0 0,.corner [1,72057594037927936,5,0,2,9,3,6,0] [0]],[9,9,9,10,2,2,2,11,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 480) 480
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 480) checked
end FifthStrict.CloudAdaptive.FirstP0480B000
