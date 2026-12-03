import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0563B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,8,0,2,7,1,11,5,4,12,2,1,5,1,1,7,1,0,0] [0],.corner [3,45185062267866880,6,0,2,10,1,11,4,2,1,5,1,1,10,1,0,0,3586549338708992,5,0,2,1,11,12,0,23285982431352064,5,0,2,10,1,4,0] [0],.land 563 266 0 0],[9,10,11,10,7,0,10,7,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 563) 563
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 563) checked
end FifthStrict.CloudAdaptive.TailP0563B000
