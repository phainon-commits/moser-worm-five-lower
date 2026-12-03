import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0009B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,5,0,2,5,1,4,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.land 9 116 0 0],[9,10,11,9,4,9,4,0,1]⟩⟩,
⟨[(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)],⟨#[.corner [1,72057594037927936,8,9,2,5,1,3,4,0,12,2,1,5,1,1,5,1,0,0] [6,0,10,0,2,9,0,12,5,8,0,4,0,0,0,0,0],.corner [4,36848531847737600,5,0,2,1,3,4,0,11495642308709376,4,0,2,1,4,0,12665806615675392,5,0,2,5,1,4,0,11047613265805568,7,4,0,8,2,5,1,3,2,1,5,1,1,8,1,0,0] [0],.land 9 157 0 0],[9,10,10,11,6,10,4,6,7]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 9) 9
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 9) checked
end FifthStrict.CloudAdaptive.FirstP0009B000
