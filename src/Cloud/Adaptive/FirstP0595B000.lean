import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0595B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)],⟨#[.corner [1,72057594037927936,6,0,2,1,11,5,12,1,1,0] [0],.corner [2,23967752734124544,6,2,1,11,5,12,0,0,48089841303803392,5,0,2,1,3,4,0] [0],.corner [3,10849690652902400,5,0,2,1,3,4,0,30603951692512512,5,0,2,1,11,4,0,30603951692513024,5,0,2,1,3,12,0] [0]],[9,10,11,8,11,8,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 595) 595
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 595) checked
end FifthStrict.CloudAdaptive.FirstP0595B000
