import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0786B001
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)],⟨#[.corner [1,72057594037927936,5,0,2,1,11,4,0] [0],.corner [3,14271032320834560,7,1,11,8,5,0,6,2,0,54479129033247744,5,0,2,1,11,4,0,3307432683845632,6,1,11,5,0,6,2,0] [10,0,0],.corner [1,72057594037927936,8,0,6,2,1,11,8,5,4,2,0,4,1,1,6,1,0,0] [0]],[9,10,0,9,2,11,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 786) 786
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 786) checked
end FifthStrict.CloudAdaptive.FirstP0786B001
