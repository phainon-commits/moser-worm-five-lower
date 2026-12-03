import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0278B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,5,0,2,3,1,4,0] [0],.land 278 104 1 0,.land 278 104 0 0],[9,9,10,9,3,0,4,9,9,11,9,3,0,4,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 278) 278
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 278) checked
end FifthStrict.CloudAdaptive.FirstP0278B000
