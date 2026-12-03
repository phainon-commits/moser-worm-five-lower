import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0896B007
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-2152720621883098,0)],⟨#[.corner [3,47374647068436992,5,0,2,1,3,4,0,16379710254307584,6,11,2,12,1,3,4,0,8303236715183360,6,0,2,12,1,3,4,0] [0],.corner [3,43783765229148160,5,0,2,1,3,4,0,19458326343726336,6,11,2,12,1,3,4,0,8815502465053440,6,0,2,12,1,3,4,0] [0]],[9,10,9,4,9,4,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 896) 896
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 896) checked
end FifthStrict.CloudAdaptive.TailP0896B007
