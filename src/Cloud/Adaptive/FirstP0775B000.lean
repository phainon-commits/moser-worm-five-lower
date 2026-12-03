import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0775B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,4716158501352293),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,5,2,6,1,7,4,0] [0],.corner [1,72057594037927936,4,2,6,1,8,0] [0],.corner [2,47543263983691264,4,2,6,1,8,0,24514330054236672,5,2,6,1,4,0,0] [0]],[9,10,10,11,1,3,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 775) 775
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 775) checked
end FifthStrict.CloudAdaptive.FirstP0775B000
