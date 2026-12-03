import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0776B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,14148475504056880),(-19037877553598949,-16318180760227671),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,8,9,6,2,7,10,1,3,4,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,9,0,9,6,2,7,1,11,3,4,2,1,7,1,1,6,1,2,0,3,1,1,6,1,0,0,0] [0]],[9,10,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 776) 776
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 776) checked
end FifthStrict.CloudAdaptive.FirstP0776B000
