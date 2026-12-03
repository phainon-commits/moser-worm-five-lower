import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0510B002
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,7,0,2,3,9,5,6,10,2,0,3,1,1,2,1,0,0] [0],.corner [3,28877992359680768,6,9,4,10,0,2,12,0,1870775367344128,4,0,12,9,4,0,41308826310903040,5,0,2,12,9,4,0] [0],.corner [1,72057594037927936,6,9,4,10,0,2,12,0] [0]],[9,10,11,2,10,0,4]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 510) 510
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 510) checked
end FifthStrict.CloudAdaptive.TailP0510B002
