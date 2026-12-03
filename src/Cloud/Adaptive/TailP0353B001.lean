import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0353B001
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,3,4,1,5,0] [0],.corner [1,72057594037927936,5,0,2,1,3,4,0] [0],.land 353 116 0 0],[9,10,4,11,10,3,10,4,10,4,8]⟩⟩,
⟨[(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(0,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,3,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,2,1,3,4,0] [0],.land 353 117 0 0],[9,10,0,10,4,10,4,11,10,0,10,4,10,4,8]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 353) 353
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 353) checked
end FifthStrict.CloudAdaptive.TailP0353B001
