import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0004B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)],⟨#[.corner [2,64303548797150976,5,2,3,1,4,0,0,7754045240776960,4,2,3,1,4,0] [0],.corner [2,65807009066557440,5,2,3,1,4,0,0,6250584971370496,4,2,10,1,4,0] [0],.corner [1,72057594037927936,7,2,5,10,1,7,4,8,2,0,4,1,1,5,1,0,0] [0]],[9,9,10,0,4,9,9,9,11,4,0,4,1]⟩⟩,
⟨[(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)],⟨#[.corner [2,64303548797150976,5,2,3,1,4,0,0,7754045240776960,4,2,3,1,4,0] [0],.land 4 90 1 0,.land 4 90 0 0],[9,9,9,10,4,0,4,9,9,9,11,4,0,4,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 4) 4
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 4) checked
end FifthStrict.CloudAdaptive.TailP0004B000
