import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0414B001
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,5439393586742556),(4305441243766194,8610882487532388)],⟨#[.corner [1,72057594037927936,8,0,2,12,1,9,6,4,7,2,1,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,6,6,4,7,0,2,1,0] [0],.land 414 1667 0 0],[9,10,11,10,0,4,10,6,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 414) 414
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 414) checked
end FifthStrict.CloudAdaptive.FirstP0414B001
