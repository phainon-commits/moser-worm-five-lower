import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0080B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,6,6,1,7,8,0,5,0] [0],.corner [1,72057594037927936,5,0,5,2,1,7,0] [0]],[9,9,10,9,5,1,1]⟩⟩,
⟨[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)],⟨#[.corner [1,72057594037927936,5,0,5,2,1,7,0] [0],.corner [1,72057594037927936,5,0,2,1,3,4,0] [0]],[9,10,4,9,10,4,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 80) 80
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 80) checked
end FifthStrict.CloudAdaptive.FirstP0080B000
