import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0796B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(-17221764975064777,0)],⟨#[.corner [1,72057594037927936,5,5,2,10,11,4,0] [0],.corner [1,72057594037927936,4,5,6,1,8,0] [0]],[9,10,8]⟩⟩,
⟨[(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(-17221764975064777,0)],⟨#[.corner [1,72057594037927936,5,5,9,10,11,8,0] [0],.corner [1,72057594037927936,5,5,0,6,1,8,0] [0]],[9,10,8]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 796) 796
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 796) checked
end FifthStrict.CloudAdaptive.TailP0796B000
