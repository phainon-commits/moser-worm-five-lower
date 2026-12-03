import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0258B004
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(66026219018932111,70742377520284405),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,7,0,2,8,5,1,11,4,1,5,0] [0],.corner [1,72057594037927936,8,0,2,8,5,1,11,6,4,2,0,4,1,1,2,1,0,0] [0]],[9,10,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 258) 258
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 258) checked
end FifthStrict.CloudAdaptive.TailP0258B004
