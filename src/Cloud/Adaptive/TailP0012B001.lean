import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0012B001
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(0,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)],⟨#[.corner [3,2989288887077120,5,9,3,1,4,12,0,18659397379941120,5,0,9,1,11,4,0,50408907770909696,5,9,1,11,4,12,0] [0],.corner [4,24691461337349632,5,9,3,1,4,12,0,24494003244358400,6,0,9,2,1,11,4,2,0,3,1,1,9,1,0,0,18022236174641408,5,0,9,1,11,4,0,4849893281578496,5,9,1,11,4,12,0] [0],.corner [1,72057594037927936,8,0,9,5,6,1,11,7,4,2,0,4,1,1,9,1,0,0] [0]],[9,10,2,10,2,11,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 12) 12
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 12) checked
end FifthStrict.CloudAdaptive.TailP0012B001
