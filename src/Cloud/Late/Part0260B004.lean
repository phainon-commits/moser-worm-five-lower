import Cloud.Late.Part0260Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0260
def b64 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def b65 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(21222713256085320,28296951008113761),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
private def batchRows_Part0260B004 : List (LatePlan × Box) := [((.land b64 (260,494,3,0)),b64),((.land b65 (260,494,4,0)),b65)]
private theorem batchOK_Part0260B004 : checkLateBatch batchRows_Part0260B004 = true := by native_decide
theorem row64 : Reaches b64 := reaches_of_batch batchOK_Part0260B004 0 rfl
theorem row65 : Reaches b65 := reaches_of_batch batchOK_Part0260B004 1 rfl
def batch004 : List (WormCoverage.Historical.Later.SourceId × Box) := [((260,494,3,0),b64),((260,494,4,0),b65)]
theorem batchGood004 : Good batch004 :=
  goodCons _ _ (row64) (goodCons _ _ (row65) (goodNil))
end Part0260
end FifthStrict.CloudLate
