import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0263B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,18864634005409174),(198078657056796327,205152894808824767),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,5,0,2,8,1,6,0] [0],.corner [2,28445599950975232,4,0,8,1,6,0,43611994086952704,5,0,8,1,5,6,0] [0],.corner [1,72057594037927936,7,0,2,8,3,1,11,6,0] [0]],[9,10,6,11,10,6,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 263) 263
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 263) checked
end FifthStrict.CloudAdaptive.FirstP0263B000
