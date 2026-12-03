import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0860B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(353711887601422013,367860363105478894),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(-6458161865649292,-4305441243766195)],⟨#[.corner [1,72057594037927936,8,0,9,3,10,1,11,4,5,2,2,6,1,1,10,1,0,0] [0],.corner [3,58909844503310848,5,0,9,10,1,4,0,4320304382025472,5,0,9,2,1,4,0,8827445152591616,5,0,2,10,1,4,0] [10,0,0]],[9,10,0]⟩⟩,
⟨[(0,18864634005409174),(353711887601422013,367860363105478894),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(-6458161865649292,-4305441243766195)],⟨#[.corner [1,72057594037927936,5,0,9,3,1,4,0] [0],.corner [3,58909844503310848,5,0,9,10,1,4,0,4320304382025472,5,0,9,2,1,4,0,8827445152591616,5,0,2,10,1,4,0] [10,0,0]],[9,10,0]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 860) 860
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 860) checked
end FifthStrict.CloudAdaptive.TailP0860B000
