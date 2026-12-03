import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0782B001
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(2690900777353871,3229080932824645),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,6,9,6,2,1,8,4,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,8,4,0] [0]],[9,10,6,10,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 782) 782
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 782) checked
end FifthStrict.CloudAdaptive.TailP0782B001
