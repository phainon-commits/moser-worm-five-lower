import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0906B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)],⟨#[.corner [3,31423940941164800,5,0,6,7,1,4,0,21935867897407744,4,0,6,1,4,0,18697785199355392,4,0,2,1,4,0] [0],.land 906 86 1 0,.land 906 86 0 0],[9,9,10,6,9,4,6,9,9,11,6,9,4,6,8]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 906) 906
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 906) checked
end FifthStrict.CloudAdaptive.FirstP0906B000
