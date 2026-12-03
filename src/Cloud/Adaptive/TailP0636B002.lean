import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0636B002
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,2358079250676146),(254672559073023850,261746796825052290),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6119317785085375),(-2152720621883098,0)],⟨#[.corner [2,65214731760660736,5,0,2,10,11,4,0,6842862277267200,5,0,2,3,11,4,0] [0],.land 636 677 0 0,.corner [1,72057594037927936,7,0,9,2,10,11,5,4,2,3,6,1,1,11,1,0,0] [0]],[9,10,9,7,9,0,8,11,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 636) 636
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 636) checked
end FifthStrict.CloudAdaptive.TailP0636B002
